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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 445120127705)) (leaf 4309253)) (.fork (leaf 1178595087991454503741959667804) (leaf 57730333745223))) (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 792339655980340863884071403552)) (.fork (leaf 458543538941) (leaf 56695539)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 120406926254107)) (leaf 58383297)) (.fork (leaf 66526426865689) (leaf 54628696190))) (.fork (.fork (leaf 1148880899717676649354309533776) (leaf 4227441)) (.fork (leaf 54532587) (leaf 4440477))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 117110136348821)) (leaf 4325661)) (.fork (leaf 575) (leaf 139104127590573))) (.fork (.fork (leaf 822053845287203943693542834244) (leaf 61027123585039)) (.fork (leaf 121506572230797) (leaf 441898509007)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 136904835899561)) (leaf 4210991)) (.fork (leaf 4342091) (leaf 123709890863261))) (.fork (.fork (leaf 31339772813353) (leaf 4391243)) (.fork (leaf 53778831) (leaf 4243741))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 44, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 120, 72, 40] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 99509359386645)) (leaf 693292364427837485998026178568)) (.fork (leaf 100617059377319) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 141304358510783) (leaf 4391281)) (.fork (leaf 55073325) (leaf 1025081454921766890906921844766)))) (.fork (.fork (.fork (.fork (leaf 4473225) (leaf 66528305913909)) (leaf 1109271653573455062324326301760)) (.fork (leaf 693292364427837485998026178580) (leaf 1134023806189564056888371396682))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 57731139051561)) (.fork (leaf 1010224360840251973481320841240) (leaf 69827243663455))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 4268551)) (leaf 454248047345)) (.fork (leaf 140204578660475) (leaf 53188935))) (.fork (.fork (leaf 128108608430249) (leaf 1109271653573446052925511303232)) (.fork (leaf 52883652708) (leaf 51133264076869)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 4456849)) (leaf 25839664226311)) (.fork (leaf 437334549187) (leaf 4465183))) (.fork (.fork (leaf 7194383321030331514884) (leaf 4456863)) (.fork (leaf 1247920940039705215139034103928) (leaf 454113813233))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 4538775)) (leaf 69823350956063)) (.fork (leaf 4210971) (leaf 442032743119))) (.fork (.fork (leaf 53598585) (leaf 4268551)) (.fork (leaf 583) (leaf 4555259)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 836910939368709853920291733522)) (leaf 53942691)) (.fork (leaf 443643552467) (leaf 66528440148023))) (.fork (.fork (leaf 55531042021381) (leaf 4342113)) (.fork (leaf 139103053652125) (leaf 35738356146207))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 4473303)) (leaf 114912724066449)) (.fork (leaf 48051224604) (leaf 4227453))) (.fork (.fork (leaf 2832537685053138941085243776625896084418019386) (leaf 440690401997)) (.fork (leaf 665) (leaf 4506059)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 53975463)) (leaf 140204444672231)) (.fork (leaf 123709085556881) (leaf 85218258280459))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 141304224768245)) (.fork (leaf 4497955) (leaf 79724190736521))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 4 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (leavePort h 60 (sub (by decide)) [62, 63, 57, 53, 45, 29, 126, 127, 121, 117, 109, 93] (by decide +kernel)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 55040553)) (leaf 140202833862815)) (.fork (leaf 647) (leaf 437737251523))) (.fork (.fork (leaf 51809779796) (leaf 673482905652448238364382052360)) (.fork (leaf 4243835) (leaf 478275953455)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 1188490447982663666200514658400)) (leaf 4596271)) (.fork (leaf 123709890896077) (leaf 226))) (.fork (.fork (leaf 139105067245789) (leaf 4424141)) (.fork (leaf 4325759) (leaf 140202833862863))))) (.fork (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 53762445)) (leaf 141304224555201)) (.fork (leaf 53332689936415) (leaf 56335047))) (.fork (.fork (leaf 4571523) (leaf 125907840344261)) (.fork (leaf 80823433846787) (leaf 50064736314)))) (.fork (.fork (.fork (leaf 54139323) (leaf 1267728283084220674327277207680)) (.fork (leaf 4538777) (leaf 66524816023605))) (.fork (.fork (leaf 4292909) (leaf 140200551833775)) (.fork (leaf 134702322458677) (leaf 21442020302851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 96211495673871)) (leaf 128106595147973)) (.fork (leaf 822053845287203943693542834188) (leaf 871577492225609515379708264480))) (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 4301323)) (.fork (leaf 53959077) (leaf 127008962797667)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 47380054034)) (leaf 55958169)) (.fork (leaf 68727060930605) (leaf 43354087511))) (.fork (.fork (leaf 4571561) (leaf 698225385127853240133640929290)) (.fork (leaf 940910596906454227163330347068) (leaf 66526963769429))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 53025075)) (leaf 4407743)) (.fork (leaf 4440475) (leaf 1044890913106860332580175134758))) (.fork (.fork (leaf 4456857) (leaf 4522391)) (.fork (leaf 85214231748619) (leaf 39058595863)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 657)) (leaf 871577492225609516479488393296)) (.fork (leaf 29138736029701) (leaf 467671458581))) (.fork (.fork (leaf 67626206978075) (leaf 4276579)) (.fork (leaf 57645927) (leaf 87421577420827))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 56875785)) (leaf 1005271996146377638875499642902)) (.fork (leaf 4276505) (leaf 139105066262651))) (.fork (.fork (leaf 58384681) (leaf 1064700371882249584611865968782)) (.fork (leaf 58384761) (leaf 673482904471784551806394269704)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 1129071441495734758279226654792)) (leaf 4456953)) (.fork (leaf 25840603750407) (leaf 54893079))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 106115691389111)) (.fork (leaf 99517413531813) (leaf 127008828350631))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 119311441272983)) (leaf 53330676293649)) (.fork (leaf 50601672770) (leaf 57252663))) (.fork (.fork (leaf 94018647187587) (leaf 1247920940039705221737177612408)) (.fork (leaf 437603017411) (leaf 26)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 4555257)) (leaf 53582199)) (.fork (leaf 4506031) (leaf 66527500738633))) (.fork (.fork (leaf 136905775554777) (leaf 4276553)) (.fork (leaf 124808194449539) (leaf 53328528744465))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 67, 91, 107, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 19 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 85221748859011)) (leaf 58006419)) (.fork (leaf 673482905652448238364382035976) (leaf 134702322065461))) (.fork (.fork (leaf 67626072629275) (leaf 1178595087991454503742496538716)) (.fork (leaf 30238247673863) (leaf 100615985504407)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 135805726941411)) (leaf 131407143362735)) (.fork (leaf 4235779) (leaf 51132995575837))) (.fork (.fork (leaf 40132468775) (leaf 475322802985)) (.fork (leaf 822053845287203943693542785036) (leaf 76424849481731))))) (.fork (.fork (.fork (.fork (.fork (leaf 4588023) (leaf 4366867)) (leaf 1158785629363639204299945443412)) (.fork (leaf 1247920940039705221736103870584) (leaf 55417431))) (.fork (.fork (leaf 476933612333) (leaf 4538755)) (.fork (leaf 473846227747) (leaf 1109252612881106658073752371264)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 138003542139035)) (leaf 34637770743823)) (.fork (leaf 52212482138) (leaf 34638307647519))) (.fork (.fork (leaf 56548065) (leaf 4522461)) (.fork (leaf 464718308107) (leaf 4440571))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 4342101)) (leaf 4530727)) (.fork (leaf 136905641205941) (leaf 136904298930389))) (.fork (.fork (leaf 767577832769376733023948816406) (leaf 4506063)) (.fork (leaf 101716973494325) (leaf 55974555)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 105015105872015)) (leaf 18144022437905)) (.fork (leaf 136904298930329) (leaf 116008879808643))) (.fork (.fork (leaf 53017886822) (leaf 136903761928345)) (.fork (leaf 4407703) (leaf 1267728283084220674327277469824))))) (.fork (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 99509896421429)) (leaf 140200686117039)) (.fork (leaf 4571549) (leaf 125906229502117))) (.fork (.fork (leaf 59930162520133) (leaf 69825498701855)) (.fork (leaf 56531679) (leaf 4374837)))) (.fork (.fork (.fork (leaf 4538837) (leaf 139104127393965)) (.fork (leaf 58399683) (leaf 68725987057749))) (.fork (.fork (leaf 47834058006599) (leaf 931005867666333557036501631032)) (.fork (leaf 35736342749201) (leaf 4424089))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 58219437)) (leaf 4588031)) (.fork (leaf 53330676293661) (leaf 55990941))) (.fork (.fork (leaf 455724622579) (leaf 54680061)) (.fork (leaf 655) (leaf 4211043)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 29139004465157)) (leaf 96214716899343)) (.fork (leaf 4407767) (leaf 4473271))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 66526963769417)) (.fork (leaf 72019286728707) (leaf 4243717))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 5021876)) (leaf 120407194820635)) (.fork (leaf 1168683104938148213610415063128) (leaf 4342033))) (.fork (.fork (leaf 4407727) (leaf 15976151900248694787)) (.fork (leaf 48934106505241) (leaf 1238016210762704572061983604852)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 106115288703129)) (leaf 56138415)) (.fork (leaf 120406926319643) (leaf 53328528793617))) (.fork (.fork (leaf 53565813) (leaf 56711925)) (.fork (leaf 4506061) (leaf 4211019))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨(incC true 16 32 7 (by decide +kernel)),(monoC true 11 4 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(monoC true 22 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 4563499)) (leaf 62129454227497)) (.fork (leaf 141304358985951) (leaf 451160662759))) (.fork (.fork (leaf 4563499) (leaf 122606218076311)) (.fork (leaf 4497955) (leaf 136904298930391)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 119311441666201)) (leaf 990414901474535384244131266576)) (.fork (leaf 53823291506) (leaf 59930430972003))) (.fork (.fork (leaf 119307280507017) (leaf 1005262323854377006304043515926)) (.fork (leaf 5014110) (leaf 66528037642341))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 693292363247137775041065943048)) (leaf 4210999)) (.fork (leaf 4522451) (leaf 4334095))) (.fork (.fork (leaf 43756789853) (leaf 48185458718)) (.fork (leaf 35737953558581) (leaf 1049828770395719859609753681960)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 140204577906811)) (leaf 31339772813337)) (.fork (leaf 4407711) (leaf 945862961526514563876414799934))) (.fork (.fork (leaf 4489697) (leaf 757673105447744466510940487698)) (.fork (leaf 98) (leaf 625))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 4571575)) (leaf 1143928535060736335292688089166)) (.fork (leaf 1010214688548219814063071363096) (leaf 134702322573365))) (.fork (.fork (leaf 52232104534087) (leaf 24740957888517)) (.fork (leaf 4210975) (leaf 4391293)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 141304224768237)) (leaf 99513654485013)) (.fork (leaf 136905775308983) (leaf 139104933028021))) (.fork (.fork (leaf 4538769) (leaf 123709890961617)) (.fork (leaf 35736342732817) (leaf 443375084243))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 1010224360840251973481320742936)) (leaf 58384685)) (.fork (leaf 990414902064898750246514917392) (leaf 4440549))) (.fork (.fork (leaf 4587983) (leaf 68725718491165)) (.fork (leaf 123710025212113) (leaf 466060649233)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 473711993635)) (leaf 4440493)) (.fork (leaf 130303739076653) (leaf 460154348287))) (.fork (.fork (leaf 130307497500845) (leaf 42414448713)) (.fork (leaf 4587977) (leaf 123709085556937))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 58384737)) (leaf 439079592649)) (.fork (leaf 55528894341157) (leaf 64328208916533))) (.fork (.fork (leaf 42334217805837) (leaf 113811198828687)) (.fork (leaf 55530505150469) (leaf 85214097530899)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 123709085573321)) (leaf 599)) (.fork (leaf 4522497) (leaf 50467438656))) (.fork (.fork (leaf 4440533) (leaf 68725987057741)) (.fork (leaf 62129453998121) (leaf 438945358537))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 57629541)) (leaf 4473241)) (.fork (leaf 53008689) (leaf 54319569))) (.fork (.fork (leaf 4538779) (leaf 452771472107)) (.fork (leaf 69826572574767) (leaf 85222151577731)))) (.fork (.fork (.fork (leaf 4506029) (leaf 4227357)) (.fork (leaf 1188499817268455153417153937504) (leaf 53614971))) (.fork (.fork (leaf 1119166711812874212685653246020) (leaf 1188499817268455153417690808416)) (.fork (leaf 139103322218701) (leaf 4292891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 15971647750865510403)) (leaf 4260193)) (.fork (leaf 141304224751841) (leaf 35738221977645))) (.fork (.fork (leaf 35737953542185) (leaf 72018749874179)) (.fork (leaf 99517816021045) (leaf 137997233135739)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 125909316690019)) (leaf 653)) (.fork (leaf 4325729) (leaf 29140078338053))) (.fork (.fork (leaf 4571585) (leaf 1010224360840251973481186525208)) (.fork (leaf 24740152582149) (leaf 136904835670185))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 4260209)) (leaf 4260161)) (.fork (leaf 99515801968661) (leaf 95119232573485))) (.fork (.fork (leaf 673482905652448230117843501064) (leaf 43488321625)) (.fork (leaf 101716973658265) (leaf 4473305)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 4587999)) (leaf 4505997)) (.fork (leaf 114908697059465) (leaf 48933972287513))) (.fork (.fork (leaf 107211712913411) (leaf 4358465)) (.fork (leaf 68725718556749) (leaf 46574649350))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 46734412161093)) (leaf 639)) (.fork (leaf 457201197817) (leaf 4456873))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 4243739)) (.fork (leaf 4555177) (leaf 123709085573325)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 56515293)) (leaf 250)) (.fork (leaf 128106594902153) (leaf 1247918824308831417896466317432))) (.fork (.fork (leaf 141302345490653) (leaf 4424073)) (.fork (leaf 105015105904807) (leaf 43431850270727))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 66524279119897)) (leaf 469282267927)) (.fork (leaf 14844279480323) (leaf 120406925860891))) (.fork (.fork (leaf 25841275035655) (leaf 742796666782183246296282071052)) (.fork (leaf 4342093) (leaf 688339999733990172990103502854)))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 470758843163)) (.fork (leaf 18143888236565) (leaf 43433863553039))) (.fork (.fork (leaf 130303739125805) (leaf 56498907)) (.fork (leaf 98416693764227) (leaf 822053844696854088489839919116))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 139104664461493)) (leaf 4440573)) (.fork (leaf 444985893593) (leaf 4456897))) (.fork (.fork (leaf 136903762026649) (leaf 35736342700049)) (.fork (leaf 48856629288) (leaf 92919001391241)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 110512261243017)) (leaf 56892171)) (.fork (leaf 4489725) (leaf 99513654517813))) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 4235779)) (.fork (leaf 141304358772929) (leaf 61027123585067))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 443777786579)) (leaf 51944013910)) (.fork (leaf 58384725) (leaf 41743278143))) (.fork (.fork (leaf 96214717030447) (leaf 114912858317003)) (.fork (leaf 139105067245805) (leaf 451026428647)))) (.fork (.fork (.fork (.fork (leaf 4506095) (leaf 4489665)) (leaf 118211393167559)) (.fork (leaf 95117218521101) (leaf 1143923699357457876775989264462))) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 53401953)) (.fork (leaf 54876693) (leaf 114912724066501))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 118] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩,⟨(monoC true 12 5 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 4243781)) (leaf 136904298930377)) (.fork (leaf 4473267) (leaf 62129856700463))) (.fork (.fork (leaf 435992208065) (leaf 96218744414255)) (.fork (leaf 138003407855771) (leaf 43891023967)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 1262776220732490710621275799678)) (leaf 96218475782191)) (.fork (leaf 4374813) (leaf 134702322327605))) (.fork (.fork (leaf 17043571204103) (leaf 18144022454295)) (.fork (leaf 645) (leaf 119311307448473))))) (.fork (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 18144022454287)) (leaf 445254361817)) (.fork (leaf 4374789) (leaf 96210421866511))) (.fork (.fork (leaf 55530505183301) (leaf 139103053717709)) (.fork (leaf 80814775779332) (leaf 52642485)))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 125909315919971)) (.fork (leaf 85214097530891) (leaf 4407683))) (.fork (.fork (leaf 4571573) (leaf 478410187567)) (.fork (leaf 4522397) (leaf 673482905652448238364382052364))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 127005338443943)) (leaf 105015105675311)) (.fork (leaf 53205321) (leaf 136904835899593))) (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 4522465)) (.fork (leaf 136901614297269) (leaf 29139004497941)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 464584073995)) (leaf 105015105904687)) (.fork (leaf 141304358969569) (leaf 55810695))) (.fork (.fork (leaf 4424185) (leaf 467805692693)) (.fork (leaf 114912858284177) (leaf 57072417))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 4440501)) (leaf 4440557)) (.fork (leaf 99509896388629) (leaf 463107498759))) (.fork (.fork (leaf 57285435) (leaf 4325657)) (.fork (leaf 105015105871919) (leaf 926053502751125314043747418166)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 458677773053)) (leaf 85218258313243)) (.fork (leaf 4506093) (leaf 432904823479))) (.fork (.fork (leaf 970605443289473469417939566600) (leaf 4588013)) (.fork (leaf 29140078370853) (leaf 123709622460617))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(monoC true 25 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 51, 43, 27, 123] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 3 (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 108, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 141303956119769)) (leaf 127008023060679)) (.fork (leaf 58203051) (leaf 4424081))) (.fork (.fork (leaf 4227393) (leaf 822053845287149898848545570828)) (.fork (leaf 935920755438411884356153589818) (leaf 648721082183211673325238550535)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 99517815234611)) (leaf 42336097181701)) (.fork (leaf 66527500738601) (leaf 4407707))) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 4506087)) (.fork (leaf 139100905971885) (leaf 127007486189767))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 4555261)) (leaf 629)) (.fork (leaf 95115071037453) (leaf 53328528777233))) (.fork (.fork (leaf 106115288719541) (leaf 57731139264581)) (.fork (leaf 635) (leaf 4473337)))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 4506065)) (leaf 1084509830362490931463398277174)) (.fork (leaf 68727597867061) (leaf 96210421899279))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 141303956119745)) (.fork (leaf 58384717) (leaf 42334217674757))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(endC h 37 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 457335431929)) (leaf 443509318355)) (.fork (leaf 812149115309177476872504115208) (leaf 4440565))) (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 55433817)) (.fork (leaf 101716972740661) (leaf 1158785629216065251710269030484)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 58384705)) (leaf 134705544077493)) (.fork (leaf 1143928535577249675705230868558) (leaf 827006209981051255601953849358))) (.fork (.fork (leaf 4506083) (leaf 681)) (.fork (leaf 434515632827) (leaf 123710025179345))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 86322064891931)) (leaf 4407719)) (.fork (leaf 127008828317795) (leaf 51272843340))) (.fork (.fork (leaf 54352341) (leaf 136905641074869)) (.fork (leaf 35738356211759) (leaf 140203773255855)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 30239724199943)) (leaf 473980461859)) (.fork (leaf 58384693) (leaf 62129722662957))) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 1158778375661147563935220793428)) (.fork (leaf 52229017165851) (leaf 4227369))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(monoC true 15 6 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 1247920940039705221737177874552)) (leaf 114912455172233)) (.fork (leaf 53795217) (leaf 1138976170883411369896294056012))) (.fork (.fork (leaf 55450203) (leaf 5218911)) (.fork (leaf 4555201) (leaf 48934106603545)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 54499815)) (leaf 4571537)) (.fork (leaf 53332555767837) (leaf 124808731320451))) (.fork (.fork (leaf 96210421899303) (leaf 69827109511255)) (.fork (leaf 4227353) (leaf 970595771292620742025836265480))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 4440525)) (leaf 123709622509769)) (.fork (leaf 139103322218653) (leaf 5014111))) (.fork (.fork (leaf 140203773452463) (leaf 117110136316053)) (.fork (leaf 1129071441495703231432567619656) (leaf 4588003)))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 136903762026697)) (.fork (leaf 105015642808479) (leaf 119310501748873))) (.fork (.fork (leaf 4243837) (leaf 133)) (.fork (leaf 40669405231) (leaf 136903762043093))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 15 7 (by decide)),(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(monoC true 10 4 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 22 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4342041)) (leaf 56171187)) (.fork (leaf 469013799703) (leaf 44025258081))) (.fork (.fork (leaf 42817151055) (leaf 58384669)) (.fork (leaf 4211023) (leaf 54712833)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 4374849)) (leaf 101717107974313)) (.fork (leaf 56187573) (leaf 440556167885))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 62129722466349)) (.fork (leaf 4210967) (leaf 1163730740281207899548793618518))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 35736342732825)) (leaf 46843117578)) (.fork (leaf 464852542219) (leaf 58384657))) (.fork (.fork (leaf 56367819) (leaf 55827081)) (.fork (leaf 458812007165) (leaf 762606125262424593148619816980)))) (.fork (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 33538661785629)) (leaf 671)) (.fork (leaf 4325697) (leaf 4342021))) (.fork (.fork (leaf 123709622493337) (leaf 47245819920)) (.fork (leaf 4407731) (leaf 14844950634499))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(incC true 25 50 7 (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(endC h 13 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(incC true 6 13 4 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(monoC true 20 8 (by decide)),(monoC true 17 8 (by decide))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025212121) (leaf 1109271653573455062323789299776)) (leaf 1084509830362490931464203714614)) (.fork (leaf 4473239) (leaf 4522489))) (.fork (.fork (leaf 4489723) (leaf 141304224751809)) (.fork (leaf 130) (leaf 1188499817268455151218130681952)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 87421711769627)) (leaf 1049843277800734667185996464168)) (.fork (leaf 31339638497305) (leaf 4211027))) (.fork (.fork (leaf 44964896879) (leaf 43085619283)) (.fork (leaf 58186665) (leaf 55630449))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 643)) (leaf 822024830477183337389646970892)) (.fork (leaf 99516339658901) (leaf 12645390409731))) (.fork (.fork (leaf 53926305) (leaf 172)) (.fork (leaf 68727329169461) (leaf 139105067032699)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 4473257)) (leaf 1138976170883411369896696709196)) (.fork (leaf 123709622509721) (leaf 455858856691))) (.fork (.fork (leaf 58384665) (leaf 4571545)) (.fork (leaf 134705812644067) (leaf 130306155323469))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(monoC true 16 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩,⟨⟨(endC h 11 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 30239724216359)) (leaf 4555181)) (.fork (leaf 106115691372719) (leaf 466194883345))) (.fork (.fork (leaf 4424193) (leaf 435857973953)) (.fork (leaf 4424129) (leaf 4440541)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 633)) (leaf 4571547)) (.fork (leaf 53332690018391) (leaf 38521659407))) (.fork (.fork (leaf 138003407790235) (leaf 4522493)) (.fork (leaf 66526426767385) (leaf 1257824460501553204927940493436))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 69823216607263)) (leaf 4358525)) (.fork (leaf 1049843277800734667185862017064) (leaf 24740957921293))) (.fork (.fork (leaf 140204578889951) (leaf 52228882915351)) (.fork (leaf 1059748007188411278803332268172) (leaf 990405230067978467210733617168)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 56924943)) (leaf 4473301)) (.fork (leaf 118208171548823) (leaf 54155709))) (.fork (.fork (leaf 4374801) (leaf 110512261177481)) (.fork (leaf 46732801122309) (leaf 4358445))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)) (by decide +kernel)),(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 48934106112023)) (leaf 53332555767885)) (.fork (leaf 57662313) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 1178595087991454503742496931932) (leaf 476799378221)) (.fork (leaf 4325725) (leaf 101717107974297)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 53332287348761)) (leaf 4424093)) (.fork (leaf 4432411) (leaf 452637237995))) (.fork (.fork (leaf 55614063) (leaf 4440451)) (.fork (leaf 457066963705) (leaf 4374835))))) (.fork (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 4465183)) (leaf 1188499817268446144018875940960)) (.fork (leaf 57105189) (leaf 141304358985967))) (.fork (.fork (leaf 48453926946) (leaf 5021748)) (.fork (leaf 4309265) (leaf 139103322218709)))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 87421577486363)) (.fork (leaf 96218744217647) (leaf 123709622395033))) (.fork (.fork (leaf 42334217707533) (leaf 127005875364007)) (.fork (leaf 51132458639373) (leaf 461630923525))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 126, 46] (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 6] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 53332287348821)) (leaf 123710025179351)) (.fork (leaf 4358513) (leaf 106115288703145))) (.fork (.fork (leaf 25840603766799) (leaf 732911280207620468745741565960)) (.fork (leaf 112711552868493) (leaf 4292929)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 4309347)) (leaf 85214231765019)) (.fork (leaf 128107132035271) (leaf 53332555800609))) (.fork (.fork (leaf 122) (leaf 141304358969537)) (.fork (leaf 134705007239381) (leaf 131403384938543))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 121510330736797)) (leaf 45631544647683)) (.fork (leaf 4530727) (leaf 4456929))) (.fork (.fork (leaf 16079800114231795843) (leaf 136904835915977)) (.fork (leaf 4432411) (leaf 99517816152117)))) (.fork (.fork (.fork (.fork (leaf 53332555800661) (leaf 871577492225609516479219892256)) (leaf 136901614280857)) (.fork (leaf 464449839883) (leaf 4538781))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 46732801155093)) (.fork (leaf 827006209981051255601953816590) (leaf 1218209169838954549289179250796))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 4522395)) (leaf 4407783)) (.fork (leaf 96214716899367) (leaf 95110776053773))) (.fork (.fork (leaf 54696447) (leaf 57269049)) (.fork (leaf 4424105) (leaf 4522393)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 51129505521691)) (leaf 55056939)) (.fork (leaf 1005271995260933923337441165334) (leaf 47782756376))) (.fork (.fork (leaf 136901614280873) (leaf 55777923)) (.fork (leaf 4407759) (leaf 53286355050))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 66528037642313)) (leaf 436126442177)) (.fork (leaf 117111747322053) (leaf 87421577519247))) (.fork (.fork (leaf 4407775) (leaf 990414902064898750246649135120)) (.fork (leaf 970605443289509498214958530568) (leaf 58384753)))) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 841863304062557166928214392852)) (leaf 970605442699177659059233914888)) (.fork (leaf 4210951) (leaf 693292364427837482149534138376))) (.fork (.fork (leaf 123709085573265) (leaf 18143888236557)) (.fork (leaf 95111849811981) (leaf 53221707))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 5 (by decide)),(monoC true 25 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 649)) (leaf 136905775440087)) (.fork (leaf 461496689413) (leaf 39192829977))) (.fork (.fork (leaf 470893077275) (leaf 41877512257)) (.fork (leaf 56908557) (leaf 135805324288227)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 1158785629363652716749034913876)) (leaf 4596271)) (.fork (leaf 58022805) (leaf 4440499))) (.fork (.fork (leaf 134702591025205) (leaf 96217938927759)) (.fork (leaf 4309361) (leaf 140204444672215))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 106115557138605)) (leaf 4522491)) (.fork (leaf 137997233119323) (leaf 4440469))) (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 38655893521)) (.fork (leaf 4440461) (leaf 47830836387863)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 585)) (leaf 139105067180253)) (.fork (leaf 4588027) (leaf 679))) (.fork (.fork (leaf 120407060602907) (leaf 4325687)) (.fork (leaf 1015176725534081272640691126410) (leaf 72019286745091))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 72018481422339)) (leaf 1138976170883411369896697167948)) (.fork (leaf 4587981) (leaf 470624609051))) (.fork (.fork (leaf 42145980485) (leaf 54335955)) (.fork (leaf 4506001) (leaf 16084238292916330507)))) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 7129)) (leaf 123709890928845)) (.fork (leaf 99509359501333) (leaf 128108474425541))) (.fork (.fork (leaf 4587973) (leaf 4555265)) (.fork (leaf 54494462076) (leaf 1138976170440675999679115264076))))) (.fork (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 53332555702301)) (leaf 461765157637)) (.fork (leaf 53330676293663) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 17044108140551) (leaf 14844413698051)) (.fork (leaf 86322065793051) (leaf 40266702889)))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 1129071441495734758279361364040)) (.fork (leaf 4473335) (leaf 1138976170883411369896697168012))) (.fork (.fork (leaf 51407077454) (leaf 114912858316945)) (.fork (leaf 52822711) (leaf 16084304263614980227))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩,⟨(incC true 1 2 1 (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 136904835915945)) (leaf 45501833335)) (.fork (leaf 123709622509781) (leaf 112711552966797))) (.fork (.fork (leaf 123710025097375) (leaf 4407803)) (.fork (leaf 861672762837928402911926845516) (leaf 72019286777859)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 137997098901595)) (leaf 111610833232003)) (.fork (leaf 45636067449) (leaf 4538829))) (.fork (.fork (leaf 49796268086) (leaf 460288582399)) (.fork (leaf 615) (leaf 56154801))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 53332287234073)) (leaf 4588001)) (.fork (leaf 64328477483107) (leaf 4243757))) (.fork (.fork (leaf 106115691307167) (leaf 85221614641283)) (.fork (leaf 871577492225609516479488393248) (leaf 708149458509379421723259224078)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 980510172086854270676569718796)) (leaf 1143928535577245169356555534414)) (.fork (leaf 4358441) (leaf 136905775325399))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 58384695)) (.fork (leaf 99509627953173) (leaf 4538849))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211063) (leaf 990414902064898750246649167888)) (leaf 35737953542169)) (.fork (leaf 4522423) (leaf 58384765))) (.fork (.fork (leaf 4325757) (leaf 56351433)) (.fork (leaf 140204713140347) (leaf 4456951)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 4260113)) (leaf 4325755)) (.fork (leaf 439213826761) (leaf 58384719))) (.fork (.fork (leaf 4588021) (leaf 53746059)) (.fork (leaf 141304358985975) (leaf 66524279136309))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 140202699514015)) (leaf 39035280089091)) (.fork (leaf 1079557465668652625655670014100) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 139104664330421) (leaf 18144022437911)) (.fork (leaf 123709622493385) (leaf 124807791796355)))) (.fork (.fork (.fork (leaf 4571533) (leaf 67626341195803)) (.fork (leaf 128107132035209) (leaf 1084492905179650891422031331382))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 4227345)) (.fork (leaf 55253571) (leaf 469148033815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(endC h 38 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [104, 116, 68] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 6 (by decide)),(incC true 25 50 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 577)) (leaf 4587989)) (.fork (leaf 1242966761957119472988094644342) (leaf 55530236715013))) (.fork (.fork (leaf 4243787) (leaf 121510062301261)) (.fork (leaf 46734143692805) (leaf 53385567)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 437468783299)) (leaf 30238650343447)) (.fork (leaf 96214716899371) (leaf 4505987))) (.fork (.fork (leaf 57056031) (leaf 693292364427729395758477246472)) (.fork (leaf 68726792233005) (leaf 4522453))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 58039191)) (leaf 47833655336967)) (.fork (leaf 44) (leaf 1178595087880760525202285363292))) (.fork (.fork (leaf 4374809) (leaf 4489627)) (.fork (leaf 4424149) (leaf 1148880900271092483464258715728)))) (.fork (.fork (.fork (.fork (leaf 4489629) (leaf 55531042086981)) (leaf 455590388467)) (.fork (leaf 110511187435657) (leaf 136905775440055))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4243789)) (.fork (leaf 48934106603603) (leaf 43435608825863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 120, 40] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4587997) (leaf 134705544192197)) (leaf 955748349207967563039883952259)) (.fork (leaf 68725718556701) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 53330676293657) (leaf 141304358985919)) (.fork (leaf 1223161534459014884902752075886) (leaf 95118293082253)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 85218258296859)) (leaf 53332287332425)) (.fork (leaf 4456905) (leaf 69825498701903))) (.fork (.fork (leaf 42682916941) (leaf 4473289)) (.fork (leaf 4505993) (leaf 107212249784323))))) (.fork (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 4506057)) (leaf 114912858317001)) (.fork (leaf 131403384741935) (leaf 4260121))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 18143888220177)) (.fork (leaf 792339658304644129070137081888) (leaf 35736342749209)))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 46440415236)) (.fork (leaf 16079734143533146123) (leaf 4342045))) (.fork (.fork (leaf 623) (leaf 131403384971311)) (.fork (leaf 57088803) (leaf 2163392811492445440261135065858036871672676356))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x34450e4abf9436065c50e4abd94360ce450e4abb9436185450e4ab994360c3450e4ab794361d1c50e4ab5943619e42b54ab394360ea42b54ab18be601a2557c84114352ab62b98a1a955709ac50d4aa98be6233a553c5f30f652a962f984e6954717cc1b34aa18be610fc1954a9f8c6a287254ec36b14392a6e0218a1c9533228450e4a9785c6287254aca1d0052097a4a7c94f14392a4e50e860d04bd2a464368a1c951f0aac50e4a8d8de22872545c42f14392a260868a1c950f1ebc50e4a8589ca2872541c1c114392a061b28a1c94ff286c30c8a1c94fb286c1898a1c94f71d2c50e4a79943a125450d4a77943a208450d4a75943a090c50d4a73943a1a7450d4a7194360f3c50e4a6f943a02ac50d4a6d943a21e450d4a6b943a0adc50d4a69943a228c50d4a67943a08d412f4a65943a1a3412f494192822872531ca1d049a286a530c3db1439297e05a8a1c94bb221450e4a5b8b8e287252cc2c91439295e3818a1c94ab17cc0d04a538b4e12242628671042e1e3c09887390f7a0eec0324a518dd609a2527ca1b0e3a0d343ad858d0022293619284749427284c26982a4949328744a78a1e94770c244c1898114721a2c44484e911ee28bc2ee8a3b0895292e3d385c5093a291427683c91496284c4eb8a4105b20f64152831709a60ffc11d81171491292e14b83590549292623681b8948b1e0c4eb8a44948f08c434489c513921e2a522c7ef0371290650788b712e225bc11181590bfa2852521ca2d124a248c48e8a431246247451c82511336267c5208564948722244ce89a304a2159430880a2948323cc3088203147f21c451ec4e9113d28ee3f38392947328b418480a30d1618442748565113e2694510c20311e523be40f855704a923ce42488f311da23bc3e6844b00de0fda479ca0d0efa035c361806f0f9a23cc2254a37946628b451b849110e213a43a080a31432227c101806f1442112c48b899f04a128862d7849110e213a40518741144128de5168a330e821244051891b124228d6128899b0ac928ce2d78a2d838a28c638f8203109228bc51888ef11e628b2518ca3104ea198438f82e104062224037897f089528c606b83f70efa283447687cc945f23c447a8a2d941a1f34515c6c30ef928a614b83590791289e1e089a71342289a511c7830a4e1fbc3648a22944f234401685510aca245c1284a258726112a511c36113a606e2510c5651432269444f844b040601ba50fc20500a5286e4228a1a943b15ec50dc6730749286650c8917123e09444ce8888943315944cd89a304a224644444a17876e25b43404a15876e27bc3404a1390be28464028a0f916e0be2506c5f309fd282e0ad84ac941314fc2564a07844a12b2502c67b0959280e1d784ac9403135c25649ff836212b24fec35d095927ee01984ac93f3225425649f78ba212b24fac1ef095927ce2568261030d27c6256876b030d27be256832f030d27b627c856a93d707542b549e98c8215aa4f3c7a90d61279601b86b093c7226435849e18e2e1ac24efc83f0d61277635b86b093b70fac35849d98c421ac24ebc6b104a60f924eac6b1111a0f924e9c6b10e120f924e8c4ad033603124e7c4ad067a03124e6c4ad002a03124e5c4ad11b203124e4c6b10d660caa4e3c6b107d20caa4e2c6b101920caa4e1c6b10ede0caa4e0c8570ad526fe1ad856a937b15ac018825e937715ac16a825e937315ac0f6825e936f15ac326825e936b149406249b38cce03124d8c341018926be00b80c4935b0f5c06249ab818a22043b449a9818a0b143b449a7818a11143b449a5818a1f243b449a3818a13ec3b449a1818a075c3b4499f818a0ddc3b4499d818a012c3b4499b818a22ac3b44999818a1ae41954997818a0fb41954995818a03341954993818a1dd419549918c1e15aa4c7c3070ad5263639f856a93170cac24780c493130cac0b480c4930f0cac40c80c4930b0cac2a780c493070cac3df800093030cac0e6800092ff0cac1b8800092fb03ec0c3497b8f42061a4bcc061030d25de0c388e5095925d60c38629095925ce191818692e3061c12b84ac92df061c44784ac92db061c38684ac92d70e7c12f496980f2097a4b3c58b04bd2596144825e92c71b4c12f496182f20f924afc56307c9257612783e492b71a941f2495987ca13f4358495783be0f924aac18702321da24a9c18709de1da24a8c18703921da24a7c8cb04bd253612f805f0ad5252e2b6825e9293097c131856a928f097c1f3856a928b097c313856a9287097c05e856a92830f0c12f493f8ab61da249ec3d30ed124ee0578768927321f43b449378b7a1da249ac8a70ed124ce2f3876892630bb43b4492f8ed219b4062492d8ed201dc062492b8ed2214c06249298b121da2493c7690da20312492c76901d20312491c76909860312490c7690692031248fc769003a031248ec769117e031248dc76905fa031248cc7690e6a031248bc769090e031248ac769088e0002489c7690f960002488c25f05ba15aa487c13504bd24363f1825e9217145412f490983f6097a483c65b04bd24161c6825e920700042bb876892030004136876891ff11bc00048fd8fe2000247dc66b000123e60008799065523de000870f065523d600087d7065523ce000850d065523c60008385065523be000805d065523b600088370655) (q (ReplayFast.packedGroup 6 0x166261fc9c10ac204843ac4c3d83722e243644c3b938627140e84c038faa300a61ccadd07ea27b43cd4c3782a6217261acafb13821d625d5c3250ec5294616c8bb303b2052c14580210a961eac528868314962eaa514c9ef076e28a41524c3397861c9a609c14f18252c762098b1d0ac930c652688dc97d705845f54c0395f6270423883f51805273e3d384ed139e0f225dbc3dd176e0c72617c683020930b61a3809a939f27cc4e74c2b955a1ef42c649cf939e25b434082a5163e30a61ac8223052d309e54e88e6984712046114c2588320eac611c53b0e62285a60fc7a713ae307c0cf4c219602074a591c4811645307e15288d5037221d460ec6370415306e33880ea9447288c24e4c19853200244b94c178f06127260acafb0eb1304e4e08afb0eb130464e189c50c75303e58388e6981b125c0c64c0b88c21ad2604ca450939301e58b8676980b14bc36a81f6977f2efc3d34c0388f62d8c2b04c018ee21aec2534bff81220edc507859897fb1064340873107552fee2408223052e0d641524be987fe2fa42934be3979a149c1ff83170b8a0f6424e82d90f062f8c3344bf9886e26f40894bb197620062519c21d14652ece5d9824a9427284c2c14b89971211b250ac48114292e6643a88d505492da60dd851307de0c84354870b070211f45b48b990522196427484df04d22d7c5968a3a97ef09a45fac4df0cb12fce19284da97e32b542c687650e4e2fbe21c8002974f181421e8ba697db2c443044beb8f4601225f4c2a50f4e2f9e1ac8bbe97cb0dd406d4be393e20edc15287a70a7618dc20c88d510e92f8639c83ba9647291459182a497bf11dc36a4bdd81622f6e092832c93332c144cc4b6996d228ca5ecc3f30a6606fa5ebc3250b7d2f5620c8a15875614ec3988a1497a7091c2cd4bd1960218fa5e7c32510a12aa64c28aa8979b2c8c1524bcb852218424e7c9cf05492f2623b840a978f1b843234bc58c0a2e9a5e1c24710fd2f0631b8668977f0f242764b6796ce20c25decadd0f352d865598b6097770d1c1424bb98522049c02b8536976f049c02b8800976b220c4564bb391b62ec613d8a1382862e265c48a1304752e8e04b873917461e3a5d7c6050d052eb61e0830905222e5e5cb8536975718141bc8ba98a5e102a5d3c22d00c92e961ac8a1101212e8e29787fb081604c43028b9d045a099c0324ba1959e096a5cfc4970bd52e7644b8a1d0ba52e6e354870a973321c4248841310022e5e02b8771024e1aec25383dc972b0f74093805697270d1c0a249cf93e20edc514c7a7141e28a42764b6996d208724ccc9991392273c0c54b9181c220a25c7c831171b19d405d850511652e2e364849c9713045c3d34b8781c20d825c2cb1d082619d44598505017620c406786590376137c28983ef0d760c8425386a907ba1c2c093838100ae054c29b885d052200b430883c110e204442748a190fce2894444889f04062d7c1344b838f1e1ce25c0c49703112dfe559818496fb086c5bdc771031e1aec3ae4b7196e223b43e683f7146e104c33a88b30a0a02ec41880cf0ee12de64ba838896ef2ad44ea831b0c3a0aec43d86fd09aa2a844c28989137d28e65168a390c2222244d1856496eb24145768b73829a24e410c4b71941a1df406b8a37082619d44598505017620c4067877096df2cb44444b6d8cea1dc445980cf0a0a20c405d4b4b95f62704470833710f6091c26a800b16952dae274868b04a12da64598505017620c45b3c0cf0ee12ce659c88ea96cb0cb45ae817e96c70ccc09287ce96c32b543b24a2591ee28945174a19861217741b484e910e21a2c3088a1896a32bec5a84b5f930223ca5aec82503292d6e4c782d116b22d1c4174b59931e27b41fa82d10ded2d5e19288ea96ab263c4e389c3105e2d1c3db4b538dc221ca5a8c14f0eb12d3e0ce878110f6191c23d4b4d868e0e9a5a5c759090626fa5a4c82506652d1e43986e111c12d1611b88ef1687125c2594b418dc206d259fc0c1036a1b842544b3d8c8e1f3c43d88250f020ccc0ce8abd0ac12cee2df8b39864a004259bc3370872002a59ac8eb16670c9446e4a3b9306260444488f7123e28bc2258a3b072628643f38611165e1772598c89f111128fe48b89190aca22243088a3e965f21c42744b2d913e080a519c17b0f2a05ac5194b2b86c206e43f780e096530edc1528a0f164f0a5c1ac4b25963e1a02591c223052e0d641e484ed0f4d2c8620c853b076d2c7e45b85fc941f283c0ac4a119422021a58ec741146528b60518a2c94631ed45184b1b8be61ffa58cc593051d2c5e36b840e962b132c0d54b1386a2009a588c8c90c152c3e182873c961b12340b24b0b902e1532584c2310d112c1e1de809c960b21ac2d54b03885a042a580c36300792bfe44d85d495fb118c09b4afb8fca145a57cc1ff0cb92bde1c7806c95eb034c3bb4af3896a0662578c8d70c2d2bbe188874895db207c2ab4aeb84821a6a50dc49314352ba60b78a1a95cf207450d4ae58aa6286a571c23914352b8634a8a1a95bf17cc0fa4add94360e8c2b54adb943601fc2b549c19382286a56cc4c714352b5e0d38a1a95ab0d3450d4ad38046286a568c8c514352b3e3038a1a959b0c0c50d4acb8e76286a564c48b14352b1e0b18a1a958b09bc50d4a1d94361af450e4ac394360fc450e4ac19436) (ReplayFast.packedGroup 6 0x1cb406d863d03ed31de34087710d76129c1ee812702f6015c2098bad170a14dc0888565052231dc2088a3b113e10d46478a7d19122a2c54686a701222aac15c858d0e3a0dfc1fc85ca982b31d451b841302f52f9656d8a7d17ca178c0488a87031e086c60a4be594fa2b6c64f4ca1961a03545bc8a9d0261308e61183aa99532b6c4d089f50a1e0aec18d87a718be196401d85a70912131403e85ed193a0b641638829183e10645078599052e2f9c24e8883115a19c43c78739012e06ec3f08755006a32a46508b0d0a260eac4cd8c75146e2d7c101898313022f9404b81bb0a262d7c10189831302120458f8893106a1a043b886bb094e0f74093817b00ae2eb45c285370aca0a4451d889f086a329a5f2c53b076e25b434087710e621aec0f58893094e0f74093817b00ae104c5d68b850a6e19d42b28291116628ec282889f017610d43ae8be515f6327c4158ad10b522b4c353818f0122036424f807518f52f9654a86b504ee1e441bf4ca78af2329c64f8ad115a61a9c04880d900ea0d3a653cc5f012e06ec3f086b5152609dc208837e993f2bec2b04ca198be196401d85a70912131403e85ed1342327416c82c70f4e283c14b8be70eaa00d424e8883115a19c43c78739012e085c4148c1f083227d428782bb06be12ec6508c5f0cb200ec2d38489098a01f42f689a1193a0b6416387a7141e0a5c5f38755006a127444188ad0ce21e3c18082171052307c2cc841913ae27544fa850f05760d7c2d889c71386327c3298991038e2534653853b076e1be41528ca506b202441e487a509da2caa650cca319421a02651cb1f194614ec4b283b69953317c32c803b0b4e1224262807d0bda268464e82d9058e1e9c507829717ce1d5401a849d110622b4338878f0602085c4148c1f083227d428782bb02360d7c2d889c713861ee46548b0d193e194c4c881c7129a329437c83b7194e14ea654cc5f0cb200ec2d38489098a01f42f689a1193a0b6416387a7141e0a5c4148c1f08320eac4eb89d51952268462f86590076169c24484c500fa17b464e82d9058e1e9c50782971052307c20c89d713aa25b41db82a50a760d6424083c90ece13b40dc87ef01c20d844b18be499531a0458f87310a7618bc1db8a95054a0d641e484ed12ca2de454d836101c21fbc0dc4ca789022c7c3b38be50d0132964e489c302622abc572845899470eac4e489c3163e1cc429d862f076e2a545bc8a7f153a04c45578458994306ec2898c1f08322b6c4cd892b16be080c4c1898112da0edc3b8853b0d761204253883507ba049c0bd8057175a2e1429b81110aca0a4463b8579147632842648025113e172c0468435131a067455586a699431b140124c9f98be196401d85a70912131403e85ed1342327416c82c70f4e283c14b8be70eaa00d424e8883115a19c43c78739012e06ec28982171052307c20c89f50a1e0aec1af84bb15b6266c4958b5f1392270c4c189810b6a10ec1db81310a762e745578481163e2c2c41a86810ee205ec5d68b850222159463b8579118e1b140ce898d0b9532764cd896f076e317c32c803b0b4e1224262807d0bda25c43b88681193a2c7c414853b0832307a64ec9a1133e267438082c7115a0b64338892302f61e3c2b28739012e2e1264dc9c7138a2c0c2674c99960e27244e1811d15ca1c4a64bc98d13422acc5768c97075a22e43ad862311c20aec43d850f09aa26fc4fc89f4992f100c62ccaf515662bb462c875a992b15d41904c7392e225bc6394a2d945a0942649c987131214a261ec9d513ae30f41b04c9195e20852647ca9301da078a510c0f106120f0408889ab147e2882646c92b039d322e3378abd10a928661848a390782112c088839314321f9a644c6751166141405d8831019e144c3f086bb0d6a129c643ca89176d2cc644f851a947323dc47c891b124228d44798a3909d2080c4ce8b309473246c4908a3904a13216430864f1295320e38c83a099031c044564c7f8ce21e3a508ca1106b20a925d2cba5054931f62f981c29707025c3388b82942b25bc4b88a1498f71084538859e98af2bd462b4c799236248451a80f10cea22cc28280bb1062033c3b84c778082119c09e8a2506d22222522c52707fe0c5c05981d902960a2c010854b0f561bac34182690c0a2914205849d0a5e17141bc4c7581ae0fdc3be87cd11da2832639cbcd14522c92638c66506f531be1488c6d894e2e565ca8536946b0c24438868b0c2228d25f3c2a517ce2912635c96501b531a64d285970b9604f44794c6793822bec3ac4c65938e270c4f6857d0ded2c9e5c489a70d92038424e87ef09da0f243b886bb0a2606ec04b87390f1e19c4456888305b229065208b270549318e38088ad0ce21e3c3b887390d76025c630c1bb0a25317e5b8817a947b270457d882a947f26ac4d489a713420c2450c8a3f0fce0944512868b147a222250bc9f313e2283e1118a0f163e285a5c7c0cf171d317621c833698b7241c2bf872898b32ce43b24c578e3a2d8250fc94f15f62a3450f4c5587c22afc4194c5395ea1c746264c4f95f62a4c6274c518dce15bc07e4c4f8efe2a2c2804c4d95661d9459c88ee989730ec59d88ee96bb0ccc5ae88ee98932a3c2834c4795da176c228898f0b2e2bfc61d8b3b02fd2f1e5e381b4988b2bb4270814c98871f8435a4c418446))) (q (q (ReplayFast.packedGroup 6 0x335e58885f499ab2c443954cd395e20e82668caf100f5333e588847a999b2c444584b099612039a665caff06e5332657f88a8998f2bfc0e84cc595fe0122661caf10b19330657f84f6997f2bdc09c4cbd963215a265dcb19018132e658888c6996f2bc407e4c4995e20a825c2cb11035128e658884c8945f2c642fc4cb595fe084a659ca7f0e8932be58183c696572c443044c69962200925c3caed043128d657687fc964724b43a74bcd95da14c2593caed029928564bb86e498c72c0c3494a11956a019a60fcaff0c752da6576817e98df25dc45e4c6d952631b264fc9c1193d323e57d8c8e991b253c6464c1195fe304261dcaff187530fe57d8c3e96c32bd45b04a4995f629225cecb071739315658c8c5499172bc46454ab193262ac252aca6514a92de654a8b7898f72bc463d4b5193822d42609cad11825327664e837c947727045688c9e987b30f451d849d18de07da521c17b134e292c1bc852f08161e9c4eb89d5148630f424e89d501fe0d845f28883115a19c43c78739012e0b1c41480e10f4e275c589886703722da43f78c1f09da28441e44c1f841a219c0484a4385b21dc44a8895514860a4429b8057024e0f742538c1f18c61aec20c88290a2628540dd83e3012e230c3298967028205f41b08b2703712f4e57689c71386165c5ad4b3f82621fec3c74c3d81fe30f251dc63d0ece259c06d4b6997ca31dc0bd87a71392270c1638883105222b40708b27042e1fbc25384ed07ba2da41e48127063a284402b80910a6e2b8456b8291187228ec098877b0c722cfc5ce4c3992ea271c4e18b5918722f4c1e24c6f9952269c52583790a5e05ec07586d50ce21ce44568097110606ec3b882d90a261aec6378a42947729445068a3b134e290c16c8a4b06f214bc2058bcd141a269c52182d914762c8c1f18a2509d224b451a890f0d3232b403283bb0e721e3c33888ad110612744b3839911be30f25e6c6530602230c3c783bb0ce2019445680ff110630f424e4a3f8d9e28fa591cbe5141a0b1c41489d713aa12045918bcd093a220c45686710f1e1ce41dd806503721fbc07f8b8694772f945768a3b06120f04088836918d2269c52182d9058e20a44e289c315fe02fc5958a51144a0c241e0843515da28ec088836918d232bc35389a714860b646598a2509d224b451a80bf15fe297c5768a3b06120f04088836918d232d4094805b145e28e42ed8b85063a07844a0816d189132d62b38011064a16fc5898c109967194c180878f0ce222b4441849d1966176c18e8425187932ce05f8aff15da159c00883250b7e2c4c6084b2b89022f345898b2b063a176c2b38b3b0c7532c621c8538995f02fc57f8aed138a270c16f86fb0ace2cec0e84cad92ce20b41cc4cab95e2159c0088337064a10e423a850310aa26d43954c6d95f6014a5a3cb4717f132665568c98977328942748a35052205ea51fc9d7180d289e57b86ee97eb2bdc2154c1f983e20a438088ad0ce21e3c39c80970376144c35d87709443288432c87710376137c2898bf5144e1aec1018111094e28fc1ee8bb902f52cce5998762944f1dc451386bb18da1b6a653c3250d0932961a5822c989f1e446274c898d822fe2651c20d0506283a650c45d0f1e190c3384b8594ca24340068a54963f26744cf88ef1896188c5d0caa1068e1bf263ac27518e930de354870b070230da47cc021142f0a2c5f4c14b176707645d980b3062e2fa414b8a1707fe23e42934b8f862e0f62510c771171e28825f2c5ed175b01f463bc4c519531224528c5a7141929160998b2d965a29146398a5091f331cc16c4b2d939e2912506c03b0cb2317a5b8cb710cb2137c4c18268946f28dc0bd4b7196e205ea5facb5f04d1286650c8bf5141928664c08268946f31d42098a36941b2dc40bd4a2b94562832517ca2f143223c447a805098f3308c63c84e89847308c59688f911e5308e47b8889193b327461180c50fee0caa611cc230ed21cdc0624c23800220341954c9d993a308c00085450655308e3b482ff01893276062814706552a0e57a894110362a0c2834be796320962595c9d713aa10945954a2596be080c4c189810bba227c3f38a251111283e3d38a0f052e2f9c24e8c5f0cb200ec2d38489098a01f42f68b5f040626844fa850f0576327416c82c71052307c20c8599110622b433882170f1e1ce404b81bb0a26308c6548c770ee21aec25383dd024e015c29b817b052228ec44f8bad086a04a40f58771182a0c6c56d8be515a6178c64f4be589760c6c0dd85130d76129c1ee812700ae200433a88b30a0a02ec3ae8be506be0c9c2d6809117420c6c5688c6704360d0c0c78b1f064e2acc57a8b1309552c7e18e89411036141a5d0c6a7011e0c745598ba11336260c4c08b1f0502296c37380fd126e15945c2817a963f2b6c49589c9138604c406a8b9d155e0dbc0ce898d15492e865898ba098ef32a462f86590076169c24484c500fa17b44d08c9d05b20b1c4148c1f0832308c317876711261e9c507829717ce127444188ad0ce21e3c39c809703761f8428983bb060203ac10b859913ea143c15d835f0b621fe44cd8c75146e2d7c101898313021ad45498c7718be06ec3f086b5183e106458f853b076e2a4c4e489c312ca32846518c89079a04c46528b9d01220dbc43380649913271c4e1865317f2) (ReplayFast.packedGroup 6 0x23cc5b58b6e9c6f249448e8b2f145a38d64cf899d16de23ca719c98f0bee23ba655cb1119552d3e4958adb169d28ae028844b0f9a22242e582330dea18c45154bf195ea2acc5f84b3d95f6270459e4b1b80a22c6a527caf1149d313657a8c4c9a07014422587cd11120da46814e3180a2112c3e685cb008228aa641caf11596320a629cad518a538be5498afb06a614025dec975024a218c5de4ced88720b0c6764e2d94d202e43dd85e499bf24ac258827919bd38ae1a383cb014d38a6534859d008e1792713c9750dc210745de4cb38dc2184c6594e258dc2110c6764e238dc21a5c0534e2192561b843c08cde9c3f25d414e8bbc9c3b25d40448bbc9c3725d42cd8bbc9c3306bc6594e178b8633b270ac92b0d8e337a709c92b01be337a708c92b07fa337a5b2caf515ae263c5598aed0bb611443c68b6504b5383e4ca8aef054d38364ca8aef0205382e4ca8aef0b49382658b821e9c0f2c5c0ab4e05961e273404f4e0395fa032a5e8c95517a130864aa8c209c032544586830e9bff2c344e585189bfb2bbc489876c9bf72a4c57d80529bf32a4c57d837e9bef250457a85069beb2a4c57d81e29be72a4c57d85009be3265457784289bdf2bcc3244ded95f627042504deb95f627044154de995f207726f3cb15067d37965598af50ec92dfe57a8b7e9bc72bd4559825a9bc32bd455984aa9bbf2c344e582009bbb2c344e5813a922b272c586865e9603271c58089d10d412c16582891511212aa64888439099a2aa26edc911096203bc5544dd980a2112c3e685dd1a052ac653186e10cae2ac26ebc9110dc20d5c5544adf95fa270c56f4a1192b21b8432a8a10948b1dc40c78a450aea189264ac771148a32525cdc31d17360e0423e4a33863a28cc05d8504979705ec5e58564963b2c740bd4c37986e05ea6eac17b05220c226e9c17b082612426e8c2510d4e154421a4a3184a21a9c3458a309b9f09442a88110985330a41524a1386c200d43648754971f0d8416c8a13171d30be1b080351426186a5c5cb8b06c12e465c88360975b0b6422e8bad110601325d8c2d9006a2ec41ec4bb385b20ffc5c74bb5976a0b625f2cbe5058e0b625efc13103ee2ecc5ef4ca9826207dc65487fb01d531de63b821702612f260988bb317912fa65f4858f03ed306e0fb8c1b1951285e1348653142e0d2c61748f984d2019447c881302092ebe1348baf020937360168564988331040484dcb8c861172652c65300ca285c6524dc98ca6019450688c30775371e32988c3012d294652883010ca52f860328be1141930763d38c1d03712f065e087a69b8b1fbc0dc4b89971206e26e1c03507fe186a605c0350f061d52596cb2d1815255e332888712ad2956332840114a9370633283969b7f19940224dbd8a1217244ab4dbb8a12038c52a4db98a1217a26dbc509045127d6092871113e926fe092841b137d36d609285b69b6704944744db18872168c08049d98872064c4ec4daf887203d44df4aa188721a7c5504dad887203726d5c43911c536a621c87509b4f10e41744da588720efa6d1c43907892b16192806b1589368619280ad1541367e19282f69b3b0c943a64d9b864a08aa6ccc325014129ee05c877914f5323605c82bd1919365e05c827d14a9365605c888a9b2702e40af4d918172076a6c7c859016e255a4a5c8590fb6252a5bcc85908b62de26c6c859040d362e42c85cc9b1321641674d87896207f456249ad8962126c4d64d85896205c45504d8389622052637c347003631ba6c0c3470a1e27d26bfc347084e04026bec34705ca33a26bdc3470d4626b26bcc34702cd35de1a384489aeb0d1c2294d73868e0ee26b8c59d0e0a255a591c59d062a2c8a494c59d042224a26b7c59d05ce1c8a6b6c59d005d35ae2ce830a9ad316743e24d678b3a0e2a6b2c59d0d55358e2ce84649ac3167426049738a220cc44b94d5f8a22004c53d4d5d8a2214b44944d5b8a2207cc5bc4d598a221f046464d578a221e1452a4d558a22177a6a9c511023d3546288883c9a9f1a9c11982ae9a9b1a9c1e084349a971a9c4388a30966322242e58369027931d644485cb166231d26a4c6e10fb227d26a3c6e1001e27626a2c6e110862b126a1c6e109aa26fa6a0c6e1049226b269fc6e10b762a8269ec6e10e3528561d88a149a771c545bc4d39825e2de269bc65116f134d63178b789a6712bc4b94d3185a629ea697c1f1129534b622a894a9a5711046464d298dfe3232693c4f5191934962858c8c9a471fd44944d218d96295268fc05b14a934762028c6e9a3704ac4fa4d1985ae27d268bc45713e9345604981009a271dcc4ec4d1182ea26b2687c55f1359343641389ac9a1715645504d09833e20a2683c739012d34161e08110946722cc5194a2b88ce28aa681c7e714570e4c5154b0795da16fc1e880110949312e57f8c4a98072c446014b5b95da2d6a5f5caff17d52d565768b5498a32bc46284c5b95da316a5b9caed16e530ae5788c2a984f2c1c6134d01960e001267fcb1100a933f658882f496072c0c1494cfb9606105267ccb030db933de578886499eb2c2c1224cf395da20ba678caed0acd33be576875a99db25343e34ceb95ee0422674c92d0e41339e576872899cb2bdc2714ce395e21b9a670cb0708b1337e56d819c99bb2c643564cdb960e1c4a66ccb070259)) (q (ReplayFast.packedGroup 6 0x269c7aacbb518023d4e63f85131a0e06ea773cd0518023b9a7a8cbc503753c6644989071e3237ea7a7cb0d096e34947a6ca5f167d3d2e2d88b4d19f13d265a98646940f268452583791392270c63f8b3f140e372a7a3c9bf0d1d3d164e389c317f22942795c9c713863caa7a1c78d1e83227479b4f3f98e6273c5da4f3d992a30da79dcbb518fd3ce603a8ba49e6f27144e18eed19953cd631e80da9e673b146848bfb17aa2efc6008c090a2606ec6838c7f176a27c44f98c249e63241c5c34f2f81da37e2796c5551e493cae5fc8dc69e530f34793ca9d1a693c9652b890f1a493c8e4b58d349e4327244e1800b0c3a36bc5a08ac11586336a78fca8f02523b144eb89d51bee05b46e281e117223c7652c890d066a347a78dca5903c13c665388d249e2f27cc4f88f1598523c4e7868b289cbf28947878b2e9e233c444d38e5f17693c465128b2f18022e54787cbcb122e3a425ffcbff18823c364b68b249e1723446e88d4d1e13245c6e64f07938e270c528845117f13c1648788771a493c0e0548d251e03252469a4eff8f2237e277ecb2516413bee62f8a251c7a37545dc8d4d1df638f458580e5109e27244e18efd18be2efc5fd88931dfe292c1bc8ba9138a27244e18d07178a2cfc5ce879f17863c042198b1319813c064e289c31626332a77fc1bb189e310a77ecc091d963a7c5ce879f17862c4c77b4efb98163b4c5df8bb517f631fc4498d070376313c6214ef998162efc5fd88931bf53bde4e289c3199610cc6604ef5938a270c2ed878d19953bce0838bcc9de3300428981bb1a0e31fc5da8eef92a625446344eed97ba378a775c92b1772041c3c88df9059631c45e64ee9977e2fec449864b1bf220245e64ee39336313c6e68c95186d39664d08bfb177e30046048b838a262ed45c181ba9c9f3b146848a251246393c4bf8e5917aa3734545864b112634147708df310122f32772cee31dc93b9e5ca8dd49dcb266c5128b2f179630045ca4ee3944a30045ca8dd51a9a2a2c4dd86451b1637ea5bac921123e260c5ba8d03037a2f32770c98316be38c659888f111ea23dc7184edf801a39da76eca591c553b6e3ea8ecc9db337546008b949daf2e245094a07940e2e7276acb8917153b4e4eb8c269da328946a68b5f192a30dc4688d4f1306266c6e6891f16622efc5fd864b020e2f32767c2710c7a32ba766cbc31b4a27144e18c3b19820ab45534c619342292c1bc8ba9133628946048c0b18c23b146848b991342292c1bc8ba913362c2c62f89c913862e747668e611cb2341c45d807518fe394c5038dca9d9b2c2c4e189c9173a24ac4d08a25176a31fc68381bb0a2630045ca8dd5177234146a688bb00ea2eb45038b5f123e260c5988ec51a122e6462084810c9626ea630cecb01ca39646a68bb51baa31fc5ca8d0718c23002765ca4b06f2317c63b8b3f1ce339c45da4a0795ca281a4ddc1071799361e0838a34940f0d7c5dd80f91b662fcc20f8adb13062b4c50382950f2e283c2958e1f1376361a503cad316122f9c5038ec98a56283a605cec513ae37146054ec7982a0ed45db4ec598be32045f28c7f1ce133864e489c315d23382715c4a31a3d361e6c38a691c55307671088e119dd342668489d718393b0e5d480ff17893b061108de0961327244e28b089d7f26944d18d3e9d7b274c5c54ebb9c9e23444928923123a38d46e689a51346266c4798dd116dd3ae663985269d1f2b842be87f31c4e3a3a75bc5b51a693ad656b8de09d67192c69686e3164d3ac64698cbe9d5f11e46f64ead933e26745504e359a9a38d45184eab90063782754c91d12462f2c5164acb94fa2b445658ea5148a3a9e1a98df49d4b2cb46004ea394d20c9411e80a69d4327c46864e9f97c231fc2e28bb506f228845d48bc4941b2f2c5164a5394a6283274ecb991781340654e8d009d371bec0e58e99967e2f8274bca8b196d3a565448df69d2705b46fb4e919baa2daa747c4a917cd3a361fc83951d0d3a265d48d071b8e3a2473b8b3e9d17224c0948a891bea022c6fb4e899752341c6e3800d167d3a1e6e68b6a9d0737547414e85963a374c48b8a2c9d0728c473e8d4a9d0334144688dcd122e373a73fc8f111ea376273ec91717952f966408be518fe39ee6838a209cf315545bc4e77921a298468f4e75810633ca612c48118492c166e28b90984f2e246e14d019a02309c1ef8b049ce72d9c5c64e719a0e3982737c893090236545908c41152e34ea736c011149a188c6b98e6b9556266c734cc911c8639725eacbd51731399e50d8063096e3362732c95512a239046e34e6392462c7448e899b1ba628b2730c1bb17ee144c72fcb971c7939765558cc29cb724745168e4f124637345b58a25175e2f2c2898b969cb3393c4918dcd1a9635345e58a251caf2e545d78e4c9cab264c4ca8c909ca725c44b78e5198822ffc4f78b2492ff2cb46008b95124624745978e3b9c762f2a63acc7512fe172c2ee813c92ff25fc4794e4f992a30da726c5131801392e6e68d4c9c932aac4c88b6118a618b428f8e209c8f2b3c6f24e45933637346a68aab1922330c721c8691c1939060a089490fd938fe56782210436379459a8c669c7b248c48e8bb89c7737544cd8b6a9c73249c4928c9d03c22c6a5eac97112de12045ea4e379c6e2494491891d1baa2f2c4d289a31336) (ReplayFast.packedGroup 6 0x28ec30e88dd1c4229342ca8e5d0e3a3ec45db4f699812273c52583791752275c4ea8bc5171203fc5c54c49967a333a7d1c99b144a2cbc5ca8bcb1242247c4c68ed31812273c525837917522efc5fd81eb1a0e31fc7d18bc51e3a312c624898d15fe11cc05f8b1e98932c2c1b78c489e3b30245df8bfb025230544eb89d50bb62edc5478df702da2e240f08f1d17153e8e4e78a4b06f22efc5fd8f9116161b3459f8b75955e03545a74fdd810605545a18cf2949f293c25e8c529f433b4c6048bbf17f6224c79e88d1144a3e847ee8ed31e7a23445ba8fa318123e845df8bfb0c963da44848b869f47373c770890918122efc5fd864b170d2dd679e88d116ea3b4c7d08c09177e2fec4498fa319462e947d58f591d493e8e7d18c09177e3b4c7d08bfb0c963f4c4b3899118122efc4e78a4b06f2300428981bb1a0e3ee44cd8bfb112630a479e88d11a0a353c6e68aab1c42337c30e841f14763a947ac8dfb1bf22e94539841119322c947de8b3e9fa73b844848b869f4730247698fa1177e2fec4498fa31fa6328c5d28f591f563a927e9cc09177e2fec3b3864b1fa624244b38fbb14693f4e6048bbf1802144c0dd899b17f6224c79e88d11dc234146a78dcd1dfe3ecc7524b759b9e3b844848c09177e2fec3258b869fbb3f7460489cf14960de45d48c010a2606ec6e38bbf17f6224c32589c7138626443608b751fa63f2460489cf14960de45d48c010a2606ec6e386c113222efc5fd8893138e270c7718ea51f563f3411b8fd09fa73b847e98bf9046e303466f8abd1fb23eac7ea4fd998122efc5fd88931f2a327c7524b759e7a23447e48d4f1dc2266c5128d4d1b9a30245df8bfb0c962dd27eece911b9e3b847ee8f5f1d4a3e546e88c091802144c0dd89cf14960de45d48bbf17f6224c7ac8fc3174a2f1415c8f429fbb3cf44688a251d2230244e78a4b06f22ea460085130376371c6838bbf17f6224c32589c713863f7460489cf14960de45d48c010a2606ec6e3898313023f647e18bc50df63d0c7528ad1193e300c30e831b181a36047e28d409fbb37447e98f951d4a3f6c11b8bf9161a12dc1fa8b3f16522a744b28d349ebf3d7c6144fdb9812273c4c18981181a26b40a78dea9e8730245df8bfb112632547ac8acb1bf62e945448f4317353f6660489cf14960de45d489d713aa1f545e280ff1faf2e245c54fd59f0e3a927e9cd070e5a30143768bcc9fa332243ea8fcf9f962f127e6cc0d19be2af464f4fcb93ae275407f8b8917153f2660489cf14960de45d48c010a2606ec6e386c11322271c4e18aab1c22368c64487d51f862f127afc39d08e23c4a7cfca91196d3b3676685031f3d3da660489671e7a266c7708d051b9a2bc460085130376341c63f89cf14960de45d48bbf17f6224c0f58c4f1d4a3da45e28a071ebe3eba7e3cedb0a06333a7afcb0b1ebd281e6048bbf17f6300428981bb1a0e1d9c4e78a4b06f222d4602863d01b53ebe7668fae9ed33cf44cd8ee11a0a373460489cf14960de45df8bfb1ed22c2c366834507362cfc5d28aaf01aa281a7e2c44f086233527e1c9d713aa3f0607f8ed49d8730244e78a4b06f2275c4ea8ec31da93efe29a810f19f13ef651483cd1a693eee24280da9f732fec586827301aa2ca459f896b1e4d3ede5fd894912223884586827301aa2ca47938b3e9f6b0ae472e4e899be629bc6964fb3947623745268ad11e7a266c7708d051b9a248448f8d0718fe30244e78a4b06f22ea47d98b0b0df60bac0e58bc51b963a2459f4fb39812273c5258379175232544eb89d51cba3ecc4eb89d5171203fc5c54fb3978a22747d88b9a9d1320b47444fb1884a3b52515cda31c213a265df8bfb0186273c52583791e7a23444c18e89196a117c5154fa39baa34147708909144a266c5978bcb177e2fec3258fa29f432e546ea8d051dc230245128b2f1d22266c7d08bca9f5f002c2818fab199e3eb66f5827308f2283a7d5c39d08e2283a7a4cf49199d3ea65678c9e9f4f327c6f58acf16fa3e965418bb69f47041c6734fa1977e2fec3258ef29f3f335466787b104e6283a7cecc010a2606ec6838c7f176a27c44f98efc9f3717dc65c86bf18093e0656b8f809f3302a44b28d349f2f11445b44f95951637ea73dcc1b180a39ea7c9c55514513d8e490891f1ee631ec52c8f629f23248448f81eb1eca3d9c0f04f179e2e3d527c7c921123e3d940f08a591d2d39c66ea8d4c983717141bc8c5f183630147384f8d93da283a7c5c1231b16164465c8b2b0af23e262da8c189f0f2a2c6fd4f8584e232e27c1c64b120e339c44988091bf13e063c68c10927f28946ea8bb9137635340278d911b6e020463d893f19713dfe52f86991a493df62708c5a9ef72b9407c8db319753dd64d08f749e23289471e8e9113422ed24bfcc5f144a2cb4621897f0376341c63f8bb513423c427bccf3f1ea630027bbcf3d11a234146e78dd51342266c5ca8dcd1eeb248c7aa4f73951e32da7b8ca571e093dbe1b78b3e9edb37b459a8ec098233bb46084f6b844229127b4c921123e07ac79e88d113063d945158f6794b224347154f6582ee31ea4ddc9bb17713d8e0bb81e09ec33a945ca4f5f86de11cc624c43d167e372c5d28a5b0eae2a446244f5d815228a47978b249eb710f45d24f59951a37ea771cf3d11a234147718d4e9eaf)))) (q (q (ReplayFast.packedGroup 6 0x35346fd8ad919561c746434f4d98863f6c7f6844f122233546678431161a3464692877b1e99320e60489cf14960de45d489d713aa02fc6e480ff17122e2a7f5cfe31f4224ac48d89191da630245df8bfb139e292c1bc8c29144a3dfc7f58c831c2e3c744b38c09177e3b4c4e78a4b06f2079c05f8e9b17f61d9c602863d01b53a6e7e18be09e3b3c746048bbf0c723f7c5d24f1d967e341c0dd851318022e546ea8e5f0b2e053c6f5800b18ba33c478e8c09139e292c1bc8fc31d353c766a68fa31e5a3c745948a4317c1320e6048bbf17f630a47d08feb12ce3dfc4878fe315da24ac76989cf14960de45128c831fc63b4c0f380bf1e4a259c6048bbf17f61d9c4e78a4b06f2301431e80da9e4b3f0c5f04c8399063f6c2278cd5199e2c347928d2514f230f45868c09177e2fec3bd8d35165130f659f8d070376144c6008b951baa397c6a68597021e2b446558c3d05be2f827f5c8931fd629de5148df901da2c9270bcb0b1f423b4c60489cf14960de45df8bfb03d6317c5128ea518862e540dd8dd51a0e2cfc31c81cb174a35345488a57196d320e6048bbf17f63e847bf8fe312563b4c4e78a4b06f2317c51289c913863a945968c43172a06ec6ea8e5f1a0e165c59f8c831a9a3c945868bc7999e2f1c5ce4c8398122efc5fd8129139e30544e489c3155a320c20f844f19b6335457484311a31320e5c68b43173e33c4641871d1f4b3e945bd4fe39f4230244e78a4b06f22ea45df8bfb0c963cc477385130376371c7d0892b1fc630245df8bfb0c963cc47738b2d1e7a245c6828dcd029e37ac0058aa91fb6107c28981bb1a0e27044a78ed3139e292c1bc8ba91392270c4ea890f1efe2cfc7e18967178a0dbc5ce8b0d0ef6349470b8a771e42250c6964f7f921e3dfa7f1cfa11812273c525837917522efc5fd864b1e623b9c28981bb1b8e30245df8bfb112630a47d08feb14522c940768df89fd7243c4a788930aaa25ac6928a7714e234b407b8df29e633cc47704fa19da630245df8a251f423fac7d08ed31812273c525837917522efc5fd889303d6317c51289c713863f8c7698fd318122efc6518fdf17493f4e7d08ed31fa6302460085130376341c4cd89cf14960de45d48bbf13ae27547e18bc5017e3eec7258ea51fc210f47ea8ba49fc330244c689cf14960de45df8fb918913f8e7f18ca31f562e947ac8ea518862e540dd8dd51a0e371c16886c119123f8411b4fe3931a266c60489cf14960de45d489c713863f8c6008fc90a26392c0dd8ea51b8e0b447f34fe3981226344cd8bbf17f6224c0f58a25165e30545c689c713862e546ea8bcb1dfe3f8c16886c1191208dc2d88b531686360c66f8fcd1af2191c6798abd14c62ae45558b2d199e33f40418403097a353458584071c0a282c6288bf5150a2dea7f1cc09177e2fec449899b144a2cbc5ca8bcb1dfe26344e78a4b06f22ea462f8c151b8e06ec6218fe31812273c52583791752275c4ea80bf1b9203fc5c48b8a9fc73e8c5db8acf193e002c62e8bef19e612f47f14feb9d222e547f58f5f1d4a3f666048bbf17f6224c6148f591bf22e94076828316492d8e5b18cd49fd730245128e91172a300428981bb139e292c1bc8ba9177e3f0c5e28feb181228947488b951802144c0dd8bbf17f6224c79e88d11f2a3f647a18dd09fd73a947ed83d51fd610f47ef8ba49fd72c4c77b4fed9fda165c0a78feb19e53fb660489cf130626046868d1118ba2d2467984031bd53fae59b8dea9fd31c745cd8a891d2a022c6f94fe78d8232247f2cfcd046d3f8e5898de09fc3263466f8a63155e2aac59f8d4d05023e7a7efc9d713aa2e243d28b8a9fb330244e78a4b06f22ea45df8bfb11263d645d2843d1f862f127eac7a51da93f1654c8967079a34d2725cc09177e2fec4498f3d144a3e5477f8e4a9ed32d3c6678a1d03ca2eac5f34fd397b23f4a7d1c9d713aa3ec27e9cc09177e2fec4498a25172a37547d08fd31a9a3e544cd8b2f1796263476981eb18be30547d18c09177e2fec4498a25172a37546a68f9513362cbc5e5898d03d630545c68c5f03ce02fc7b481bb0a26310c7e28b0b0b2a3d8c5db8acf193e002c30e8b1317de38847608a6316f62a146284fc592ce30245df8bfb0ece273c52583791f8a28945ca8dd51a9a266c5978bcb18122efc5fd89cf14963b1c7c88acf0d9a0d141cd8c9f174a187446e8bcf17563f5413980d506aa283c63b8fd91b953f567108a1d162632ea7e2cbe1180a18f406d4fa39f4606ec6218fc513de09cc7e68c49167a33f44668b0b080e3d8c7028bb701062b3c7ea8cf29f8b28945ca8dd51a9a266c5978bcb1242247c4c68adb13aa283c23c8deb001631746d28ced11de33cc78e8aa305f62acc6d74fd5966e327a7ecc79716113f4e604898d1da62efc60a8aab1fa63f643608b4f1c420ae44708ba511de1c740478bb69fb330247e98aab133628945978b951796263456d8bbf17f6224c0948c15171a317c4ea8eff1f7606ec2898c4315a228ec005861d11ba303462e8e21194e113c4778cf304e61c7420182fb097a283c6768bb71b5e2a0c55b8b7b144e2fd40d28ee3941633527ddc98d1812273c525837917523f0c5e286fb1f7b0b7c58f4fd39556266c5128b2f172a2f2c4c68c09177e2fec4498c5f182a275c4ea80bf1ed206ec77f8c4315a2) (q (ReplayFast.packedGroup 6 0x2efc5fd864b1d4a2e546ea8d0513763b82792cc090a2630045ca8dd514862efc5fd8893185230545c68c5f144a310c7928f4f1f0e29dc1a98a7d14e22a247488e5f16f62edc6a68f5d0b2e088438e8d25122231624a1cc09177e2fec3258a251dce30047988b951d213c064958f1d1812273c525837917522efc5fd864b1b8e06ec2898c01172a375468289bb1dc13c865218c09177e2fec449864b18523c846048bbf17f6192c5128b2f13363ba47528b951baa2f2c6828ef31dc13c867908f311dce2cb47a78f5d14ee03b45398a71164a34947808a289e4330245df8bfb0c963cf44688a251d22373c5ca8ee11d4a3d3c4048bcc9dd3266c6048bbf17f6224c79e8eff1b9a34147748ee0987b2c346344f25925630245df8bfb1126317c2898c4318023bfc5ca8bb89e3b3d345214c6595d231942be8da31c35282e2798cc096c72b847134d7d9afa0c6a5decc7f18022e546ea8379182a2e345128b0b1fc62cfc40380e51b9635345558e5d0e3a334c5db803915062dea643caaf108e3f8c66f841e9f7b263451284bf01ca2f147de8d4c97a7290c6048bbf18522fec7a78a7701da29cc5928a290b6a3c8a5f6ca4318122efc5fd88351392270c64c8ba51f422ca45748cdb16162fb253bcc09177e2fec4498dfa9e9b30245df8bfb0ece30a44eb89d512ce036c1ba8b89164a2e2c514895d0b6a34d27f5cb491c293e563768a349f2709c45c24f4f98122efc5fd88931bf13f666e68d049f4316d44b58e169fc727244e18aaf15ca336a521cc09177e3b4c5218f5f1fc63e844958bfb139e271c4e18fd91d4a2e5472f8f4f1f26263c168859716aa2d6c679894d1652188c4708d8116a60a0c5fc8ba5161a385a7c9cc09177e3b4c5218f5f1fb23e847528b951f253a6e74d8c289c2f2a5c69a4f4f98122efc7698a431ebe317c7ec8c430376341c7f18fa1139e292c1bc8bfb1392270c4878f7f1fbe3d3c70b8b3f174a2e74141820d13ea03e27f6c9670aaa2f1e54b8d349487290c6048fe31f4224ac7698bbf17f6224c62f8a25178e263c1688fed1f2a2f1c7d0892b1da63f8c168898f1fda30245df8bfb112630a47f58b951d4a3d3453b4feb978e3e844958ed31fc60b447f5898f1fda30245218bbf17f6397c2cb8bd316aa2ca44a68f4d1c2e2a7411f8d349f2b341c0dd8513188630047ca8f59172a2e946ea82b91a992f1e6048fa1177e2fec3258bc718123b4c7d08fe31fd6321c7c98b9512562efc5fd8893138e270c5de8c091da63e847f18feb190e3e4c5ca892b139e292c1bc8bbf17f6271c4e189651e9a3a947ed823717f22c3425b8b3f153a34d25decb2907ea27b45fc82370d1e3f6c5de8ea515c23d645d24bc79a0e06ec2898ee71e613d36604896514863e847698bbf17f6224c4e78a4b06f23d645d28dfb0c7229cc59f823f1a693e4e5df8bfb0c9637546828f309fd7290c6048fe31f423b4c4e78a4b06f22efc6148bfb144a271c4e18f7f1fd63e4c70b8fdf174a2b4c31c82b9193e2cfc0058d071b4606ec5ac8513165230047968b951ce1290e7698fe314860b444c78c091f4224ac5df8bfb112630a44e7898313023d347698fe314860b446048fa112562efc6148bfb18be28945e38d070376144c6008b951baa397c7c98c4317a62ca44b68f2d164a35342188b629e9b3d241fa8fed165225b45928f4d1cbe34444d68b951b66113c7528cd51eb2282c5d28b1318a93d362cb843119e633545a1844e9f27243c4498dfb1bf229c40768d251f262c92521cc091f422efc5fd864b14863d346048fe31f423b4c4e78a4b06f22efc5fd8c871e922c347a784b707ea252459f8b29153a34d2521cd070376144c7738f30978f30245df8bfb1f423dfc4878fe312563b4c4e78a4b06f2260c4e4898113862f1c7a78b3f0fd62e7420f80f9168226b43238cd7086227d4641cae917793d264e389c31e922fe2643cc091fc63e8476989cf14960de45d48bbf17f6192c4eb89d50faa3cc4773851303762f1407f8b8917153d366048fe31f423b4c4e78a4b06f22ea45df8bfb0c96275c4ea8f311dce144c0dd8d07178e1f545e280ff1da93fae6048bbf17f63e847bf864b139e292c1bc8feb16163e847698c09177e2fec0f5864b1e7a234431c81cb174a3cc46a78a57152232da7f5cb3f1a0e06ec2898ee71e613e7e5128d4d14ae3e7a5b1cb6314752f1e5df8bfb1efe243c4e78a4b06f227244e18f4f178e2cfa7f1ced318122efc6148fe31fbe3a6c5d24fe39f4224ac7698c09139e292c1bc8ba9177e2fec0f58c5f144a3f8c7f58dc714a206ec63f851318022e546ea8e5f1e9a2c2c6438c431fb6053c6f588dd194e320c7f689bd1222290c02c844f16163e844958c0918022e5472f8ed3177e2fec1948c29139e292c60a8b8d13ae297c6928b0d047e33f45148b29080e26d45928e1d1b9629fc55f8abb15c22e9470385b319d63c745174a43967e18e40e58ba51a9a295c7cf4e9b850608347894f1d950e2dea643cf4d161630244e78a4b06f22ea47f58dc70376144c6008b951baa29447d08ed3177e2fec44981eb144a3d645d2863905722cfc6a68a5f1d2d3d367f18fa1125630244e78a4b06f22ea47f58dc70376144c6008b951cbe165c5288ed3177e2fec62f8c831e9a2e546ea8aed18122efc5fd8893144a30547ac8f95174a) (ReplayFast.packedGroup 6 0x2c2c37d81cb05d633f45ac8bed1d96283c41687b1183632d473b81f90fbe38e45d64e4f9eba24ac7bb8ee1133626844bf85c506f22ea47274bbb92122e1a7c7c9c513861f54663c6fb198d3a264b3899b1d8a34245128b2f1b7e3d744958f771d123b844b38ec51a122e644cd8a25165e3e3c7ae899b1e7a28944498bbb07c6224c0948f5d12563ddc7448ee1131a32544d085c506f22ea45558fe91eba266c5128b2f14823c5c5ca8eff17953fa65df8c0b1ea63fa45238df311de144c47081bb1c42341c06a8c7f1d962ed4732882d17da1bec6254bbb98a62e547ba8dcd1f0e35327c7c48117f62f5472c8bbf172a302c6ea8bcb1f1e302c4c689671eba2aac7a9844d148e2eec37d82b917da219c6204f8f98a6353422687071b6e291c7c78a8b13423d745da8c7f1a0e06ec289898d182a2e345858b7517763b2c55e8a63135e0a043998c41175a3da414a8cf7093e2dea6dfcf4b17aa39645ca8bcb12423bfc09182cb1ad236fc6e080db0c7a0dd46b88bd11832257c2da8e409e97224c3b38df902ba036a5ddc9a11eba2dd45a78ecb161a09cc5908a9d1ab5291e76289d713aa02fc5f680ff16093d4e4cd8a25165e3bfc5e54e8992ce266c7628d09144a2cbc4848e8917aa39645ca8bcb1b0e19146c58efe9d132a4c3258893146a20243718e889dcb3dd45e54efb944a37546a6892b13423d7477d80e5108e3b2a727ce4f176a3d4c7724bed8b8a0de45d48c5f178a398474f4c3985023a5a527caab131a2bb45274c53944a2cbc6ea8bcb189e35326f9c893180226344cd8a25165e30545c68b9517961e446f98a8115122dec6298bb6990f3b2c6438ba49e0b1b04168898d13423d745128f4f1a9a2a2c7828c87169e333c7658abd143a298c3e78f69196e30e44fa87970e662eb2782cb0b1f1d3d3e55582b9169d2f4e7628c1513ae275416f871d1d3e2edc5c485a114253d766048bbf1eba2f4c7898a7717493c9655e8e209e43086c6334a7793ae27547ea4f139852161c2958f129d93161c7644bd397a6302453b8f21139e292c1bc8ba91e4a06ec6e38d07177e2fec3b38f4f1d4a2e5472f859714863c745aa8c05129a3cd2521cc09139e292c1bc8ba913ae27542288bc501fe3b525e9cbd314ee290c6048bbf17f620d44e78a4b06f2317c5128c431d4a06ec5ca8d071baa3a4472f8c7f1e0a21dc7bf8a6314ae2cac6348b3f1a9a2c2c587829b17da372c1af82db1776291a53bca771e963d345214a779dd229da629c22118a5385e2be8ce09b3b373c7704f1d931e30244e789c5138e020c5aa8cf313da188c5a18d19169a1d4c67d4f5d98122efc4eb89d51eba3c746ce8e1718ca3f6c0aa82371812290c5df8bfb106a273c4c1898115a6327c30e8d411f462c2c5958b0d188e2f3c7838fc317c13e8e0aa83d518123c045e78fc316263bdc5f04f5d9eba2e92623cc09177e2fec3b38c29139e2c9468c837515c2036c4a68e1c98cb367478e8e1718123d3c4e78a4b06f22ea45128f251d4a06ec5ca8d071b8e3a4472f8c651812273c5258379175230545858fc3178a311c7d18bb698cb263c5218c09177e2fec41a89cf14960de46148b2b056602a459f8a2916522c944f68f9b18c9250e62e8cee9b3b30245df89d713aa36744a18f1d1812385c7a5898d14862efc5fd8767106a273c5258379138e270c5698c9f0016187446e8da317862d045268fbd18122efc4e78a4b06f22ea45fd812916163f0c5898ef7178a2f840dd851317793ef65958b0d17f2071c2fb8451129a036c7e1863d1f7936767ae8ba49f7b30145f0494398122efc4eb89d5128624ac60489cf14960de45d48f1d1b8e06ec2898c01172a2ee45288e171e96290c5df8c2917f620d40948ad3193e002c30e88dd19622d045268bbd19723e145878579180a2c940418fbc92872e945c487a517153ef63a98c9a9e9726344958f4f148630244e78a4b06f22ea45df8a251e4a3a940dd8b951a0e371c6ea8bb91e962c2c7de8ba500ea16146a68bc505be3f4a7a5cc0914862efc5fd8835139e292c1bc89c5138e270c5958cb91f0a2c345878c050bee020c7a54fd388a2312a7a5cf4b17f13ef6683898d17522c2c6438b3f097e3ef42288bc49c2f30245df89d713aa385c78e8fd3128630247a78b2d1fb605544e78a4b06f22ea428981bb1b8e341c5218bbf17f620d44c1898115a6327c30e8d41179e34647808ae113da2c2c70e8b0d1655385e7ae8ba49747341c5fd89c9161616143c48b3f17462c342be8b2912ca385a5e7cbbf17f61d9c4e78a4b06f228a46358b150c7a3014437853519353c060038c09139e34645708b1319753d3e6048bbf17f61d9c6148f4f01da05745928c6b14513f4e6048bbf13ae27547e98f1d18123c044c88ee914ee290c5df8b1117f61d9c41a89cf14960de44e389c315a6327c005861d11ba30346d18bcf1b3a2eac654892b18122efc5fd864b1da2341c0dd851318022e546ea8d0513763b82654cb2b19722c3458781c717f238844a689ed143a2abc55580db141e2ca458a863d162611e437c8d1d195232ec3cb847f19e93f4e5d28f5d97121e945c54b09932227244e188471f9a107c5ce4ed193222c2c6438a4318122efc5fd8835139e292c1bc8c7f167e031c40380e51da231a46e58aab161e388458483910f2e283a53bc92b1812))) (q (q (ReplayFast.packedGroup 6 0x353453e8a8115122dec5e98bb69ed73fa47818b951baa341477089071ed624747ae897f1e62349c2f786450152362c7978c189e073dac7f4891d1d8a34245cc8f5d12fe3ccc4498dfb1bf229cc53880ed1e063e727b5cfe9123a3d744bf8e89182a2e345128f6b134e3d5c5c18bb5172a31fc6ea8d070376144c5ac8c0b177e2fec61488931eb23e1c6fd8df9174a353453e8a8115122be40768b7b176e2c9438c80f3044233941178bef18ae3e0c7704b599ed6269c7f4891d1eba3d2c79d89c5138e270c5ac8597131e0b445aa8b5b19e6253431188e1169a36045a9897708622fe467c8b0d096e306c765863d01b616044268b4f18312d667ae8e891ed6269c5c18fe9123a25fc5498ee11e62241c2f78645115e3e2c6c58dfb1dde37e25a7ca9d1ab53c9e5fd8f2716513bbe53780ed01ee32144bc8c1894bf3d7458684b71ab2297c7654f6b9fd2245c48e8ec51a122e647ae897f1d122a4c79e8e5f1b9a2e546828f791e66302c4498f6b1dc2241c6fd8df91e3229bc07680f71a5a25e47ce4f6b9d8a34245cc8b951e66224c7ae8c951e963cec4bf8a25131e0b447c38dfb1a9a29f45408a8917361c747b58c4c9fd33b146848b991d123cf44688a251d22373c7f48ec51a122e645128e891d222e5479988931e963d747778c951e7625fc79e88d10b2e263c7c38dfb1ba229f45408a89148a2f4c5cd4fe99dc22e5479987671126192c7ae897f1bf205744048e3897a7088477cc71d18b138e606d8949146937ce4e589cd19f93cee2e283791752371c5108f3a98c71bb431e8c629a4f3e2c7984c8d921e37ec6fc8a7314e203b46468d27183234ee4b58d3a9f1719144578d8b1f16356255cca2715723242782c909170d24964928f569ddf28947448b6b1eba25fc79e8eff1b993e2e5388dfa9a53176c5f64f4b9d8a34245cc8e891eba25fc5128f4b1e662e54748890f1d8a34245cc8bd512ce3d4c6948123059611346e080db06ea35c460c895d0aaa356a694c90f090237ec6fc8a7101da34a45fe855513de2c82727c555121e29cc5388e791a513d4e5498d8b1b1a37ec6fc80db14de1e744a54dbf884a2c1261cc9a718713d2e7ae897f12ce3d2a4bec69914be356261cce3d1ea9331e4e289c3198d39665208f169ccb2ce46f24ef1924a3d525c1cf3d11a2373c773891d17053bee5128dd51d2234147984e05880e3812744cf5d12fe3a2477d8f5d13423cec4c8899b12563b146848a25165e27144e38ef11cca2f5472c8b951796248477f8123059635a46b58dc118422eec60d85f701062d54679894d0c46036c5a68b1519f53bee7628d0917323d744bf8e8913423cec4c8899b144a2cbc77d8c391d8a34245cc892b1342224c4be8dbf177e328c6054c3989022fec5ea8e59177e2e546058dd51796328c3608eff18821c1c6db8e49046e337c5318aaf15563b2c61c8d4c9df73b146848f5d12fe3a244d08f3b1322266c5128b2f1df63d744bf8e8913423cec4c8899b1e7a28940f5897d177e302c3608f531eea3734724823719be298c5558e4f1a9a0b447c58f489df72fec5ea8e59177e2e546058dd517961b0477f87071b6e392411b8cdf14c62aac7278d4d05a22a2c7a48b0b18a12eee138863d0132318a7e9c75717593e2e5858e969c93268479d8ec513ae271c4e189d519121f545f680ff16093d4e4498b951ea525f64498f5d14823c5c5ca8f529b7f3d7477f8dfb17722a345ca8e531ea939964cd8a25165e3b1468489a112563bc45ea8e59172a2f2c77f82cb18e23d747bb89bb1dc13bc67ae8893106a3bfc5dc8ef117293cee2e283791752317c6e38a511cc23cea744cf5d12fe3a247ae892b1eee266c7628d09144a2cbc60a8e651dc226346df897d17aa39647248b9502462f2c7c58b0b1ae2109407f8bb717da176c7e94dbf92ce266c7628d09144a36fc5974eb792d63ada744ce891eba25fc4b38ec51a122e644cd8a25165e3d2c2408bfb17aa39645df8b9518162f2c6518eff1882048c3d28d709d133d744958f77133625fc7628d09144a2cbc60a8b991d122eec5888e651dc225f42408bd51cb22e545e58e4902463e2c77d8b131ae21e9421280ff18822edc5f68ad91ddd2eee7ae897f17763a247628d091732266c5128b2f1e0a37cc7448f5d182a2e3471c8c0b1df231cc79f8f7915022a2463f8bd3176e341c7f44f0589022fec5ea8e59177e2e546058dd517963c145fd8bbf18160b4436084811322259c4d08f5d138e270c5558f4f1c222d3c6208da303962a345ac8ecb1bf639bc1e68b209e0b35345458dfb02461c1c6db8d710f4a3c146204bbb9eba25fc4958f7713363b146848a25165e3b845dd864b0c8a2f5472c8d8b172a3bfc5e54eef8e3a3bae2288c109c9326847ae8ec51a122f545da8c7f1a0e06ec2898a251cb22e546ea8c15171a37ec5408a8915162dec5db8d4d04421c74724497d92ce3b146848b991eba224c41a87671bf637e406d8a7312fa3adc7758b951dde3e72775c893144a2cbc77f8bca9ccb259c7628d09121239945ea8e59172a3baa732c64b11261d9c51a8df90a82036a6f9c89313363d7479e8a251be62e547ba8dcd1a9a2a2c6fd4df3944a37546a68a8b1bf5312e2ed8c4a9fd339240dd851304422dea71ccaab018626444d08f5d138e270c36082d11c4238445a786471b46) (ReplayFast.packedGroup 6 0x34245cc8f5d144a27144e38fd9134e266c5c18ee11ae23cec77d864b0bde19140278d9109022f547998d691b1a36dc0408bb5172a31fc6ea8e911236308473c8bed14f2002c6d18cb118c639ec29a847f19f23d145878c3c94f33fa40a78a251826319c6a68a7d15a6295c53c8cb69df73d747ec89a713362e0c7708efb170e3d745ca89251e5e24140f084e11799318e6b5863d18c631ac35f8c1894f301d46204d719eba3f644d3899b17063b847818ec51a122e647f48a25121235c432588af1b2212047998081172a3754748887712fa35647658a7914c6295c6a68ddf1f3e107c6068c129ae33d747ec89a713362e0c7708909170d3e7e70b8d3b1641377e4cd8b111fd227244e18c130c3a2d0469e8b2b16162e7466d89ff1bbd3f667818ec51a122e647ae8f3d144a3c247708fd91eba3c247708f031d8a34245cc8fe9144a2cbc4e289c31f3e35c47ae8f0914be3b826b8c48117f63ccc5df8b951cbe2f2c4d08ef30bde19140278d911b6e02046b88f031d8a34245cc8fe9170a3b244338c409ae32fb45898d710f4a31045698f6b1eba2c2c2798b2b08763b2a7b5cec9193e3dac4b3899113422c447f48f5d0a3e1fac7e68c61143a2abc70e8ecb164210ec7444fd99fb23d7479d8ec51a122e645128b2f138e270c4d0892b132226ec5128b2f0c962eec3258ef297772f2c5c38f5d172a3bc4480890503c213845e649bb89023ccc5ca8dd5179624844dd85ef0c8a35a46b58c211cf22fb45dd8e7b08fe24fc4d08b0d0722211c5908ecb12ca3a2249fcbf9046e337c5578aab1d9624fc0728d4c9fb3397c7ec8b95120e3ccc5b5864b1de6373273cc5ef01fe35c24ddcb95125626ea722ce3f1c893dae7b58cc09d132a745bc4b859b2202040278db91b6e22bc6aa85ef1ad224844c889a1172a37544848b111eba2e140278db7115e26847ae8a25155e2aac7658e891a992e166308b0d0722211c5908ecb12d620b425f846b196a2e1408a8bd098c32e546ea8fe9144a3054710861d193e28ec5678d4d18c23cc67b18bb69cf717141bc8e7a94bf192c4848b869f3f3d747848ee112123c0c7628d09173228945978b870c9617bc32288af17aa3ccc6b48d8d1aaa2e545e5892112ce3f9460c8c6b1f3e297a7eccf5d1e123b8479e8a251cbe2e54799864b1fb2361c7434f9f8c7a2f427f2c37501b52d6625f8eca94bf16d44b582089f4f3e9c5c64ef193423bc27accb0d0722211c5948ecb1f0725947934f05938a270c5e18b1319813f9e7f48fab1fcd3c0e7628d0917323fa47ae8a25138e270c78189a713362e0c7708f051f06053c7ac864b0bde22bc5fd8f33177e2e546058e91120e297c5ac8bf91fca08da7accf031eba269c4cd8b831dc23bec5ca89251e5e3d625acc7d517da03fc6b84f839e0a3c0c7628d0917323fa47c18b591e053e0e5fd8bbf18163d2c7c14f059eba3c0c4d3899b17063b847628d0917323fa45128f3b029e24247828bfb1e662efc5ca8e911df61914457804f12fa36dc7658c0b1e662e546ea84811fd227244e18f9f1e622c343bd8d59164229e44b58e789e632e7420f8fe5981a37ac7a5c39d08e23092782cf5d134e266c5c18ee11e76192c7824d8192ce036a781cf5d144a2cbc7848ee11e063fa46c08f4b1d8a34245cc8fe51eba3c247708fe91e7a28943258f311fb23eac5b58ef31b993f965fd8f33177e2e5472f8fab13221b047f24f0398162efc7bc8bfb172a192c7798bca9b033d2c7ae8f091dc236047ae8f091dc23b146848b991fd228945978f031eba3c2477089090c962e1a781c48117aa3ccc5ca8e5f179624ac7d589910d823c0c2f788af009e36dc5e98fd317da35c43d28c41087a31226c0cc0b12122efc5fd864b170d3d2e7ae8f091dc23cec4848ec51a122e645128b2f1e963ccc5ca8bcb1242361c2f78645115e259c6b48d8d1aaa036c31e8d7117a2257c2914c83923a3d5a7c1cf5d134e266c5c18ee1144a3ccc5ca8e91120e375424089c913863e0c457804f14be25f46db8ecb1f3e2e7407c8b410c8e333c66b87eb0862320c6124f8393363ccc5ca8efa9f3f2c2c31c81cb1f3e31027accb87120a07842708bcc96b33d744d3899b17063b84484864b170d3cbe4938f569a4f1eb40f04fe79fd226444e389c31fcd3f4e48486c113222e546ea8fd297a724243608991172a37547ae87d517da3f4e4d08fe9144a3f3420f8fd31a9a2aac5dccfeb14753cc67ae8f091dc23cf4512864b1e62192c7ae8f091dc224ac4c886c11e062ee45ca8f791fca24245c34f319e622dac7798dcc9fcb3fa47ae8fe51c913c0e4958f5d1e123b847ba8b9513753f4e7ae89c913863a247658b9d1616083c7e98c7a9d13248448f882d14b61b346ab8f6503c13c2679e8d051e123dda7b5cbc300153d2e1f1864b1eba3cec79e8a251fb23ddc77089091b0e37345dc8b6b172a26844b38a6d176a31fc68381bb0a263002536c95112aa0822537ca6f14da34b27eccf3d122e3f647984fe99fd20b2c6e088930902048c7ae8f4b1e763dac4c78e891e062e5472f8597134e3b146848b99138a271c5e9845117da03fc6b84bd396aa33cc4f6862316422d346358b150c7a33ec60d4fe99eba3d2c79d8f6b131e3a247818b951cbe165c7f4891d134e2ed463f8d070376144c6ea897f182a2e345128f871bf6)) (q (ReplayFast.packedGroup 6 0x3c0c7628d0917322c3c7998b951cbe26347f489c113ae2aac5688c6f08a210cc6bc8c670016187446e8c5d1a7a38846cd8a4d194e367c6778c2b1cba324425e82fb1bba16e44528e4313de28047038daf156e2fd2637cec51a123c0c4c68b991e663d7460a8bed18de002c62e8bef1fb20ed45db4f919a9a3e445df8e249f232fb421983831cf6259c1388f911c12002c30e8c5d17de2d0467784bd1c8e2edc7f18f63101636345ac4f919e063b146848b991eba31045ac80751b1a164465c4b1f963e35347c889671df6002c62e88ef0bb62edc7d38f630766364c788808119722cac4bd8f889f232fec5df8f5d1c4a2fb27d3cb0b1e093c464058d8d01b53bee7818ec51a122e647048c41182a023c5db8b4b9fd22b3c5a58c9e963f2c44781898d1fd23d745558ad1163e2fec5df8e24963f2fb416f8b1f11de16e447081951c422d246da8a3b183330fc4fd87b89fc7268458580e51fc538267f48ad31d92327a712cec513ae275407f8b049af32b444c68403043639b46774c6f9fd212047628d09173228ec76488671881381642d8b22992f3c0c7628d0917322c3c7998b951cbe26344958bfb177e12047f48c1518163eac64b8f5d177e35c47814c97992e3fa45df8c0b1f563c0c4c68a3b001631745f78f4511dd325e64b8e05193e002c62e88ef0bb62edc63786c1189210f40478c40992f3b146848fe917323ccc5ca8e5f1f563d74781898d138227545f68c97193e002c30e831b181a31746d28d79089e23bc5518ab317b23892637c98d1fd23eac64f800b18ba33cc606844f063635e446e8d9f194e366c30e89c113ae27547128403097a09fc5608ab71c4209cc5078f05087a11cc0158e0f18de289c7044ee39dc62f9a702cfe9182a2b3c5698bb7011e3102712c98d18ba33cc17d80831b5e38944f782731c09325e7f48acf1d8d2c3e7628d0917323d742e2837917522c3c64b8e5b1cbe2e547bc8b8392ce1d9c76289d713aa3f947ce85b51a6a371454d8b90992f3c0c7ae8a25165e325c7bc8f7517962e0c7ae89671ef23c0c3b38b58970732544c68f5d1d8a275c4ea8b83001631744778c1917da176c77d4b83992a3b144eb89d517062d2c6df8b9a992f2c3c5128b2f172a2f2c64b8f5d12562e547888c7f1a0e06ec2898921123e3754781898d025207ac7f48a25182a3e9c5ca8dd50ece04a47818a25182a002c62e8bef11de3e447ae8a251fb2377a7c8cbb71f2235345478df7044e36027d3cfa71d922d2c78f8bb69eaf271c4e1839113da1bda515cfe9145628ea77dcdbf17353ce65228f21958e3c825accec513ae275406d863d1b8a39ec5c8838301fe2fb2515cfe9138e270c5558ad1187e283c4fc89fb14561bda5a5c98d1fd22acc5678c67187e100c5078cf313f22d2a7c8cf451e05377e2ed8dde992f2e546ea8f03131a268441a8fe91eba289464b851f0bee114473d8bed04e23e446a68aab15a2388466f861d083e30fc5ac4c979eba24ac5ca8f1118fe341c0dd85131242247c6ea812903d63fa47818a25182a325c5db8f39182a3c0c5ca8dd5192e2edc0f58f5d144a002c5e18efb11ba293430e8f03131a2c4441a8fe91eba2aac5688e21161a3d5c16f83831cba39ec5858f929eaf002c6d58bef18ba3c0c3af80831e8a33ba77dcd4d1f223d8c77d8bec9e733e9c7648f1e96b3283c65c8e1716b13c7e78f8f5d12563c4463f8d070376144c7f48c15171a2b446338a8316f93c7e6a68f1f1ec63ce45df4fa79fd23e9c60a4c97931a3fa44e08f5d144a2b3c64b8fe91eba289462e8bef1fb235347c88bed08663d5c7234c978016327c6338c3f192e1c742198ddf9a9a3e445f64f1b98f62a1418c8f1b196d3e464278f9097073fa476289d713aa327c5678dbf17352c3e7ae8b0f1cbe2e547bc8c0b192a3fa47818ec51a122e644c189811ae230f45c1861d181a113c6f98d409c0b333c7028cfc98333b144eb89d501fe2c12492c9c5138e2c5431e8e7b010633ea61ecec513ae27542f1839d08e22ffc53cc7a516092e0e7f48ec513ae275464f8acf173610946e28b909ae33b144eb89d5017e2fb407f8b04961f3d745878b951ef2302c4b38f5d172a3de4781898d13421d9c5238d71001631746798083183618f406d4d719fd23eac4c68deb193e11e42018abd141e33cc1398e2111c12c3e4958f5d144a2cbc6ea8bcb1e2231fc68381bb0a262c3a651cf03131a24ac7f48ec513ae2754047842517122e945098ca30d823122643cb0b1e0626344d08f5d07361b346434b0f9eba3dd4490891f1e0626347f48a25182a2c3c005861d18ba2fbc5e18d7116823d747ba8f03131a07ac5128c1517063c0c4c68c151fb22edc781898d1eba0ed45f68a7913421d9c7818f5d0706306c31e896701b529e616f88ee970735345c18bed14f23d747ba898d03d63fa460a843319de12f47238b13176e3bdc5858f6294f323bc2ed8a79176d35c65df8c0b148e33cc47784bd16263d146a68f1f176e2b3c6f04b0f82523fa460a8b0f02523fa460a8d711f4d2c3e5df8c0b1f563e9a7a2cf5d182a3f6416f8bb7076a2fb253ccf631df72c2c5898ef69ae33b144eb89d51ebe3b245d287a51dad2e0e4d08f5d1f222c2c1cd86cd174a3f8e7f18eca9fb31c7462b8f57897a33ba784cd051eee3c246ea891d1eae2e52781cf031d8a) (ReplayFast.packedGroup 6 0xde45d48bfb0ece3b846828dd5172a300428981bb1a0e2f1445a8f35180939e67848ee11fc624247628d09144a2cbc73c8bed161e39e45f689091eba3b1468489390d8a39b46058b990f863c0c7ae86c518160fe44bf8ad1182a3dd47d58c9f11ba293472e889d147a2eda781ce5f172a3ccc3258b26961f2f2c5ca8b991ef23ccc1f1896714da3dfc5ca8ec51a122e64799864b116a39ec3768b269fc73c2c6a68dd51b9a3dd45ca4f7f9706302a736c9091eba24e45df8bfb0c962c9a73cca25165e2e765ce89091cf22dca5cecbcb172a3de47124ce1961a10ec6708b3e939327244e180d503962e726bccad1131a1c746bc8e3f18ce39b40058bef1fb13d767ae8f7f17da3f8c5878c951e063fa45a38f7918722cdc58f8b9a968f2c3c78185971eba3dfc5f68b471aea259c7f1899b144a30545ca8dd51d2235344a7890f1c7a33c42ed8bb7151e3dcc5fd8bbf14792cde2cb8acf0bb62d4459b8cf0947b3b144eb89d51b7d3dce4a081291a5a06cc6fb4e3d961e269c7ae8b951c7a2ed463f8d070376144c512899b1d222d1c6ea8d4d14ae3dfc5f68fe31fd230545c689c5138600440ca8bd716922d445678ac7176e2c4c5bd8cc116163dcc4058d8915053dfe7ae8f7f1ef238927bfca25168e2e546ea8d4d1aea3dfc5fd8bbf1c492d1e7f18b0f1fd23c0c7ae85971826002c62e8cf10e3a0b7c5f68b471ef238925a3cc15076a2eda6bacfe3161e269c7f48f031eba275c79d814f0b2e263c5aa8cf3137227b431188e1032a31746a48d7517262d245a38a3d159e2b1c5028def0a513f8e7818ec51eba275c4ea8fe31e7611445f68f1b1ef203fc6e28b909e373f8c7818f5d1e7611445f68f1b17f62efc7124f1b961e269c7ae8b951c7a2ed463f8d070376144c512899b1d22246c48c8dd51fc63c0c79d82d108a22fb460d8fe9182a2e340f58f1b1fc63d747818f3b131e2c3c2cb8fe91826002c62e8bef1e8a33ba78dcd4d14ae213c1da8f1b196e2edc5bd8a7d16a2002c5f78b131d81306e76289d713aa03fc5c48a129fc73c0c7628d0917323d744b38fe317da0e0c73d863d18362e54799876701b5306e7818f5d1fc62fb41c18e7b0c7a10cc4b38b0f1336269c7f48a251baa3a444878c1b10ee25f47658c2b1a9a295c6ac8b5898373c0c7ae8fe317da02fc58789a718162efc5fd87671e063d741c18c1b0c7a259c06d4c2b95a2304c6188c2a92fb243c4b3897d16b3213406d4fe39eba3f8c7bc8f031d8a34245cc8f330ece259c5ac4fe3961e266c5128b951baa3a444878fe31a9a295c5238877109e35642068b2a948f28945ca8dd51fc635347ae8f031efe2fec5df8a4718153dfe5878fe9144a266c5ca8e9114ae246448d89a71eba38f45da8c7f1a0e06ec289890f182a2e344e489c303d63dfc69283b51d962c345db8acf16a2002c30e8bef16822e745858f1b16f62c4c7604fe39fd22c3c609800b17de2b447818c1516263e141da8bb69f0b1c746f14b059d8a275c4ea85a116092c3e7818ec51eba275c4ea8b0f1f0a3f8c72f8c95172a3de47128bed1c0e36fc5cd4fe39f0a3c0c7ae8b0f1e76263c7628a25165e275c4ea8c951fc62efc5a58b0f1e063d7479d898f1f0a3f8c5df8c151eea2d747f18bbf1c492d765f68b5d163e2eda5a5cbcb1c4a2fb45ae8dbf17352d762ed8b5d16953f8e5878f031eba3cec4c78f851fc628945978c1517f6290478b81eb106a2e546ea8bcb14562fb464b8d4d1f4e28945208f5d1e2e2e546ea8f031f0a2c3c79d8fe317f607ac41a8b2f179628ac5f68c971a9a30547048b4b18313e9e0058c5d11de3e9c2ed8f30945726847ae8bb518fe341c0dd85131242247c5ca8dd5131e3fa460a8b8d144a28ac6a6884f1ec63c6c63d8bb716f62df45778757159e2d2c1108bad001623746d18ca71eae37746724a2b9342263c7ae8aab1456002c30e8c5d1c4233cc586884701063b2c73d84bf1f253e167ae8b0f1e763c0c2288bed1c4a3d747818b0f1e7611445f685f71cf63f8c5128b2f177e3de45fd8b950c7a1abc41a8bcb04e202647c28601195d3f8e7818f5d161e3cec76289d713aa3e447f18f5d1e062c3c79d8f91131e28945978c151fce302c6398bbf1e7e3de45fd8c7f172a07ac6838dd5179606ec2898d8d1242247c5ca8dd517f607ac4d08f031eba3cec4c78fe9182a2e345128c6f1d8e35345678b4b190e002c46e8f1b18f6368c6538b7b16fa2bbc3ab8f57044233946ee8bac9b1b2fb464b8d4d1b1a002c62e88ef0bb62edc7b18b0b194536367818c151c122d2c5d2808f176d3f8e72f8c95172a3de47128bed1c0e36fc5cd4e079eba3cec4c78fe91306260456785db11de31747508b4780163d7479d898f1fd2271c4e18c3f18ce100c68b8cf313962d1a6eec085141d31be7ae8f3b131e28ac0058c5d17de3d144774f919d8a275c4ea82d108a22fb407f8b8914252c7e76289d713aa36fa61dc2df0df630ec1ea8b43010633c260ccba5176e01d47b14f559342249c7aa4c97931a3fa45558ad105be325c4778fab1d9223840ca8e21169236d460c4c9794760b7c5ae4b0f9e063b146848b99144a2cbc60a8b0f09022f547998b951baa397c5e5898d192e2c7c64b8f031d8a34245cc8b0f1e662e5472f898d144a2cbc5e58dd517f62efc2408fe91eba30547c88c971622))))) (q (q (q (ReplayFast.packedGroup 6 0x3e340e34ed79d8a275c4ea80ff1dad2ee655589910d823eac5dc4f019d4a3b4c7af8a3a96132b4455589911812273c5258379177e29dc5d28f130b7228ec584861d181a2cfc7108f01161a0e447c18a289f6f3d7460489cf14960de45d48fb318be28945288dc70376144c6008b951baa34146a68ee107f2310c7ae86c51da630245df8f5f15a2327c30e8aab12722fec32589cf14960de47db8b269f673d747628d091f663b245788fe3172a2e64799864b14f2268449589911eee3b247f18b951812300428981bb1a0e273c525837917522efc7628d0917323ccc3258af11f663d7479e8913172a30247ae877f126e03647528ec31da5244e6e68d051dc21fa428e89091da63a947af86c11d86244c7e28b27178a240c47d87d503c23f1c76f8f6e9eef3ddc7bc8f551de23b843f4851d1212302c4bf86c11f562c9c59e8fcd046e27245f687d51f8e33f47ab836f141e3b2c3d88edf1a4e39ea53ccf5d1e7a289453c8f5d1e7a234448b84b91b3929e66e68d0516d6338e2bf8ee09d872e545df8f5f0d82300428981bb1a0e273c525837917523b146848b991e6607ac7618af10faa3f1c585836f087a2cfc5d28a5b1522338a761cbc51f8b32545788aff076a2e6c5678c9f00162fbc6d28aa51626378a764cfb31eba3cf45128b2f1d923c247708fc51d923c247708fb31eba3cf45128b2f1d863ecc7648f091dc224247628d0914f23c247708f5d07f225fc5128f7513221b047d58b951baa35345688aab1c42187464f4a799cbe2e545cc8f330c962dca761cdcd179635345ca8f791d863de47828e2517d93b0e5b5839512fe27245f686fb0faa2b447628d091732275c4ea8c031d860e742f18a7917fd3b0e56889831302327c30e8c0d089e37cc6a04fc59f8a24247ae86c518162efc5fd864b16e53f166e68bcb1a9a2e547bc8c0b08d2198c4bf8b6b13222aac64a8fc51c420e445078f5d08d225fc5ca8f791c4a2fb45688c3f11ba29346cd8c951c8a28f45cd4e77801a39da722cad11e7a289444e8e449f8b18b45688b951ef22c4c7128a3d17da2e6c44e8de293932e547bc8e249e0b1b044c88aab1c221f5437d8f049d933d7479e8a25165e275c4ea8c09139e2efc5258c9506f22ea476489c91d9230245df89cf1f663d7479e8a25165e260c4c08fc51d9230244848bbf17f6192c5b94fc59b9a2f2c6a68b951f8a2e546008513037626443608aab1c420afc60489cf14960de45d489c513863f0c5e28b130faa1bec6604fc596d634441ca8b491d4a3d7c51d49c99da611a43628dcd179635345ca8c011d4a144c56881bb1f862f145898b89171610943d28b9b174a22742dc8f369d9330244e78a4b06f22efc7d98f5d1e7a23447708d051a9e37546e68b95122e24f46008dcf0a262aac0dd8d071d9230247708d051baa2e5460085130376341c7d98f3d11a2373448b8dcf13222aac4e78a4b06f22efc5fd8b110d82384c66f8bf3046e272459f8fc51f661f547708d051baa2e5460085131d8606ea7e2cf5716523f145d28e9b1e9d3b2676982771d4a2b444b38ec9161a0e444238f27167d3b266048bbf1a0e26445fd8835139e292c1bc8e211c2618745f98c9f187e3b245078ba519c22e8c51c4fb39eba3cf47628d09144a3ecc5788fe3172a3b747d98fe3172a2bc47ae8f3d144a30244e78bbf14962fec1bc864b1752300428981bb1a0e281c3f4857f0a3a12e44848ed31d4a37345b58fc3178a3f7c5d28b27087a1bb473c8fae940f30247d98fe3172a300428981bb139e292c1bc8ba9177e2bc47ae8f3d11a23b846828dcd122e1dfc06c8dcf1d4a3b4c7e18bc51fbe259c5038f5b1f5d3b767848b991ef23b8479987e90afe147425c89090c96302c4bf8dcd16d626847aa8ef11f563b745f68c45164e07843768edf1cf63b2c45a836f1d993b7632589091dba31140f04b9d964e1bb473d4e79916a30127d6cfab181a3eb47e64fe39eba28945978dd51796341425c8ee09f673cf45128fb31fc63ecc7848ee1121239e479e8ec51a1228945978b9d17da3c0c5cc8f791e66259c32583e314da2dcc6e68bcb1efe3b146848b991ef227144e186fb187a1bec7ae8a25072a3dcc5b58ad5113a39746198cc6987b25fc61e8a3b00162f0c5898cc09e0724247ae8a25165e2e5472f8bcb0d8a0fe44bf8f0318162efc5fd864b16e53c0e37d8fab14763c140054f739d8a34245cc8f331ef232545cd8a891526242476289d713aa3dcc6e2896917212e767d98f091dc228945ce8b2e9f673cf45128c09177e2fec3258fb31e063ecc4848c09139e292c1bc8ba9177e2fec3258e79144a2cbc4e289c31f863f7c4b38f4d174a3b4c74d82b915b22dcc5e58b951802144c0dd8bc51cda3a9464f800b17862c4c6604f039a9a37344848b729cdb1d9c44980db053e05745378df49f7330143768b269f6730244e78a4b06f22ea45df8bfb1126325473c8f5d1e7a23447708d051a9e37546e68b95122e24ec6008dcf0a2606ec6838fc3178a3f7c7a68ba51da63a6c15c8ad91f663a947dc8df5199e2a045448503148a2e6c5f78221113a3792587c5a11da939e679e8a251cf23f0c6048bbf1e9a3b4c4e78a4b06f22ea45fd864b144a2cbc587890916e62f2c5ca8c010a2606ec6838bc5116a30143768b26961f3f0c6048bbf1e9a3b4c4b389cf1496) (q (ReplayFast.packedGroup 6 0x32746818aa11a0a002c6ea8f21148a2e5270acb2f151e2ea47228a59175e144c70a81291b1212046de8d5f1016245c6288c011f1a2e546248e909c2b2ea45d78513165e2a0c6af8ba9175e144c48b8c0116f62e547908e911d5a002a624c991133e2c2c2938c1717822e646248b3f155e099c4238e211c2a3844709861d1b4636a45f98fb719b227b455f8c3f13e931264c88b0b01ca0a046e18c410faa1b042f18c489997332c3ee8cc49abf2f2c6008b949c9b2f2c5ca8baf1c9938a647881eb0766150c33f8dbd144625744af8e2914aa251c6af4d9d984631d473f88ed1b3a308c63a88ed1752349c5c68e7f1c8a2ebc2898dfd1e9e308c63a88ed151e2bd45418f27162629644828aff1bd612e45bd88af009e3c846a88d571b6e002c57e895f196e36945e18e03161603947ab87d5154d3c9e6118c01172a2f2c6018a2c9e9f310c5b34d9d9bb23a4c3e98d891252191427084b9179932fe36c8cbe9bfb1f4c6c486451bd624a2476c8ed1bfa3762553caa71991349e6e98b1d165e245c4908c031fc531e65b68bf718f23f5c6018e729eaf30bc6e189c993a62e227e6caad1a8929764878a5d1c5526ce4d98c8a967b10c453c4f2992d63ca262cc98d18b13bc64c782d119e53a9e4c78fd09acf2b5c5ff49378efe24da62ccacf0bb6317c62c8b570806359a540ca811d4d2fc65008d4295e31bec578889d17e138162bc8e0492272a044894d01879a34027b7ce77167d3b7e5738a109a5b25a46964d1388a2344a79ac9671e693f1e76288f291f73b144794fc58b6a34ea689cb6900222d0c5ab8b7f02c2344a591c09904e22c8a761cacf18be2d5c7e74d13803e344a68dcb571a353b265fb8fd694eb2b4461f4fb988fe3ee26c7c6451b1222bc5328df70366363c4ad895f129629d46ab4e459c8a341c7648c7e9c7311fc60286ed0c7a38e27a3cf4709d52c265bd8b7d1ae630b45844e8781b201c474349379b9a212c5b54cf7996e20ec67b491386a637d2764c5c506f22ea47bb8bb5135226ac4798ec51d922ebc2894f8d9f1a2ebc2894ec59d8a23dc5b74f779c6e2e546008baf0a253b265978ec9123a245c6008bb5172a269c5e54ec99f1a2ed44918c011f072e5471d4f8d93422e5c7484ea998063aa44d289a31f19300e4cf899d1f1b3b144794fad8a8631c47d64bb98e5a3ee271dce3b165d3f2e3608c35155e3faa6becd7d18693f3e46e8c669bd7241408384b919cd39964c784510bb639945b44a0f950a0c6467b4dfd9d2636243228f7c9acf23746334e47954a391a62fcacf18bd36f65fd8bbe9f931d846a88fc90c3e36f27e4c95f1c0523b62bf88ed150636243228fac91db2a3c2bf890b11da295c48b8fc919ce19f46fb87d31b12359c4058dfc9f93295c48b85ef009e359c6db8dfc9d272a3c7494eb1950a0c647584c5f98be391a6f2cde518bf0ab46f04f2591de313479288e096132fd451380951c1d37f665b8cf7107637f27dbc633038e11fc5804f01950a127c67b4e2193222abc4238e209c8b2fdc63c8b7114323f5c76288f29fa3114447749439286002a7d6c907170d2db648b8bf716d9388e5348e229ce739cc7f14fd7965e39cc6e94b6d96da2c7279ec31f1a3d392655681cb198531de3768b269c5f2a047174a6394c62ab468f831f18ed29e666a82b119ad3f8e6e98a2c9df32b5477c4ec59cfe2dba63ace7f18e9398e5b68e629f673d747d98ec51fc629e45ca8e491d8a29e44d08a4b06f22ea47f18b951f663d7479e89d7138e270c4ea8c010a2606ec6e389911fae268452583791752300428981bb1b8e26447ae89c713861dfc06c8ea51da63eb411b8fd09faf37346828ee10fd214747698ea51f5a08dc64487d5178a03fc7eb4e499e123cec7bc8ee113221fa428e8c0b12fe3eb411b8e489d8b3ecc7ae8f3d144a271c4e18ec51eba3cf45128983130230244e78bbf1c8a30244e78a4b06f22ea47d98f5d1e7a28945978f011812273c525837917523d7479e88d11f6e2c247db89911812273c525837917522efc7d98f5d144a271c4e186c118be3cf44688d051a9e37547e48b9498bf3b841fc8c5f1ebe3eb411b8c89038e1f544f68a0f08f237ac30e8e21155635346ea8b951802144c7e781ba98bf30244e78a4b06f22ea462f8a251d4a310c5ca81bb1baa35347828fcb17892c2676986c504ee3b846828d4f1baa2e546008ea50a2606ec6838fc316122f12780cdcd179634146a68b951dc23f246008ed30a2611a40dd8ea51a0e371c5848fc31789391672f8f0b1a222e545a48e4518122efc7ae8f3d11a2245c6e78ee107f21b147804e459b9a34145b58ee10cc60e547804ec59e123cec7708ec51e763d7479e8a25165e325472289a11e763d745128f7507f21b145ca897f1baa35345558ad11772302c5df8f591f1939166e68bcb1a9a2e545558f791c8a2aac79d89910d8238446d18e489c8b302c234897f15a23e341c88a0f187e23746cd8a4d1c8a3de47124e4597da391451e8b9a9d8b397c7858b951ef23b145ca8f791e763d744e389c307f21b144bf8c0b15a238946014ec59b9a2dac3318395181625fc5688c031d8a3de44eb89d501fe37145c84c0397da1f5437d8c031f560f5415f8bc3181a2d4c61f8bf91396345a7d5c6fb138a270c5898cc09f1b26444e389c31c42384430e8da3187e) (ReplayFast.packedGroup 6 0x11a46fd4e2f935626a46d08d09139e39147178b990a4e27cc4f889d1139a272c05281e5155e23e47468d09139e2abc47c81e51c8a38bc7628baf17323ac432589f313e227344e58f9519fe10f47108bfe9d1b285c3ea8cff17f210f42b88bff0f4a2e2a7cac909116a3e545f44aaf939e2abc7224e2f9a12273c7228ec51aae2e545118b991d62224c4f989f1162638845ff8ad70bc63a947178a45144626ac4d48ec11a7e18b2762cc371a12355c5ca89cf1c8a2e644f989f1135626a44d389a111e634fc762861d1d1a3a946ec8e2117fd355e4d58dcb11ea26a45b788f2944732544d58a231736372c47a89a916de23ca5e3c965178d288e5118e449f9f086c6f64a23939e288a562c6df0a8e3152730ce61135626a471888f29f9b286c7e64ea394b2347a511c425144538863d28a22955f03fc5114dbb95aa378a691cf6717893fae4e78e4514463fac4d589a901fe23e42898c01172a372c47a8b6f11e53fae64a89cf1c8a305c6e28feb135626a42a38d3f11e618b47628dcb084a2e6c56b8af78bb6378a7f5cd09139e39145cc89f313e22ffc3d28a2293c32f9c4f08cba9cff37b41a18de09f5b04fc7c34dcb965e269c4d08f0e9d6334244f989f1184a2e6247bc9e30a51376656985e3193d23c63158cba98eb308c63a4e63965e3e345c68dd29dcf3b9c7704bc197662efc2934e73931e26346e38b6d96da2fdc7394b919902305c72289d5172134266408d091c8a2f0460b4e61934e30dc4d08e8097cb234461bcc95186d32066408c7f1a0e2f947308e6291eb23d447888f71bb131e65f98ba9184631d463c8eb11b963ac463c8bf317522c745c68f8d1752308c63a8fad163a308c73f8feb15ee24ac4c8899d134227045d48baf0a262e344828a591a462d9c6008dbb17ee2edc6838bc515662b3c18f8b3f155e211c7108cdf1c2618747518c3f193e2b144fb8d189fd7308c73f8b1d171a24ac4c88ba9175e144c4828a591a462d9c5bd8dbb17ee341c5e2831f167e2abc4238fea9f5b3eb45d48baf0a262c745c68c011f9e2eda6e5cdd91806372c58e8baf171a144c7c68b1d171a30047e78bb69b3328645b88fc69f5b2a145d78513163a2e344828a5914ca2d9c6008bf7172a2f145e58a2d129e15fc7d68cb7109e1b346cc8d571a422954457833b1a56339c70086e312f2252a6ccca59150a15fc7d68cb7120a3664457804f1f9235626ccc905170d3fae7f58f209d6331e46118c7517e62ea448b84b91d6231e46118c7514b237ac48288af1aae2ea43258dbd122e39146cc8c23180536667398bf7178a187c5114eb19bb2300c7398fe3175e310c5c6851318022edc7e786d91d62150c6388ef29d633c045358eb10bae31c47794fcf959e2dec5be82211f9e36645ab8e4698f3308c63a8bf3175231e462d8c7917e62ea458e8b8d1f1a2ea45d78513163a308c63a890514b229947228ec31846300a761cec3150a283c4a78b6d0afe30046838bb718fe33dc56783d517ae2e046934cf799ee15fc4828fb90c962e1a7dcc57f129e2a144828a5914ca305c6de8fb9150a2964457804f1ab236dc7e48cb69f733ee467386ed0dc630145118afd12c2371469781610f4636dc6608b0b196d33de68f8d571a4212046de88af0cfe149c7dc8ce70dda1b8c602894b12c625945c58be30ae2007c67b4a0f975e144c5168bcb18022e5262dcdd918062c745d78b8d0a26372c7618f8c9b972ebc28984e11b9628b42bf8a5718b6283c6db804e9b972f2c6008b9499ef33dc65b8dcb161613746604d279f9e0d0c62f4ec3963a2e346008ec3176d31e66118c7517e62ea448b84b918f2308c48b8bf317522ebc6938c2318ea296425c8deb009e36dc7808ba9175e144c60089171c8a357c6838d9d120a29646f588af1aae192c6de8527009e36dc24084b913422ecc4d08c7f14b2245c60b8c491b8a288c6288c7b03223a7453e8a910eae2cfc6208dcb1c42151c20b8ae509e612a466e4d9d9fc62e347618bb69a4f310c6018e7298f3376460181771ce63f8c5d78c43171a144c6008bb71d862a144698c790a8631c47794c799e0229ac65f85d718e23bca761cb7b16fa08847614d5f94322dc476288f297e72ea45f98ba91abe2ea463c8d071a4e2e346ce8f8d1cae38526afcd4b175e144c76c8d5f1a9a308c73f8ba9175e144c6b14bf397e62ea44768b2f1cce2ea45978e4d165e2ea47228ec91ba62ebc6838bc5171a144c76c8e291abd393672689171cae2c6c6c48645175e144c6008b951d22267c4ce88f3123e3b646828b3109723bca58dc91f1d26327458d4e679f1a2e346e94bf39a962ebc2898ed917e635346118e7f122e38d25f9cbcb18022e52714ca59151e245c5b589911c5204a46c48dbd1016149c6288b0b0d9a213c59f8dc3155e211c7098bf31cce16845c54e29932229645478941150638a42d08b7d16f6314456386cd109e2cfc7e58f5691db308c63a88ed19b2300c5168baf0a26357a66cca8f19b224146c78dea99b312e46118dd91d2636243228ef29b5f2ad44f58dae9ac7245c6008b951baa38d272bc91b1242395c71d4f8d96ce2ebc6214e159c2a2cbc5d48e4d151e2ea4722891f122e3e347db81290fa636242408dbd1ac6202c5d7851318022e547488ead00163c845bd849f103632fc5358c4918a13ede7498a8300a2))) (q (q (ReplayFast.packedGroup 6 0x2f065df8bc1172a3ec472c4bc19b7a192c5f28dd51a0a31147704b0f97722f947d9899b144a2c3c7848ee112122f045ca8e91160a36f43258c451c552c165878b0518712f065878c3915fe2f02671cfb313363d745128dd51d2234146718d4c961f30246de864b17722f947d9899b1eba28945878c95190128f67d9899b1eba28946ea8e911a0a0e547704c819baa3a4468289331dc2311452e89ca9c573d744988e2b19012ee65128be51f66266c525837917523d7460a89c5138e2ee45f28fb114792ee65db8c95187237547488b451812341460089331da636f45df8ee10a26192c1ca81bb1d4a341c6e38f5f1fb605545dc8c771f7e3012640c9191236078251eca3d076a2fb251eca3d18e6320428981bb1a0e31fc7d88bb4968b3ecc4cd8f5d144a37547488d0516892e767d9899b1eba28946e88d4f168b198c7704c8199023ecc4cd8f5d144a3b9c6008b951d220e545a28a2518022e546ea8f5d13363a442bf8d4d0cc624cc609800b17862e744e289c30faa1bec5898cc0973b3b4c6de864b177e2c4c5ce85b9011e2e925a2cfb112fd2e764e289c3198211fc5ce4c819f623cea5f2cc1517ca32045a28b9b017e3b4c51081bb0a2630047d88bb6968b2f942288b9a99032f9461c8c81076a30e2640cbed0706114473d8f3b147a36f43b38f349dcb28946ea8ee51a992f065f68f79160936fe6e68b6a97cb2f9461c8dbf17ca30e45e089c5138632045ca8f2b00222f5c5898c1e9b7f0ed45f64c8193ae27547bc8dbf19012f965f28afb14960de45d48c15144a30246de87671f622edc64a8b45180237547728ed30a2635340dd8d07187628945f28fb1192a3b946ea8d4d15f62d147698bc1138a270c4c78b131736307c78286fb173d30ee6e38f351f86301461d8bc49f63275c4ea8fb093eb260c4c0819511de33c44c685971a212f965e08c1517ca2edc64a8c391d4a3cac0ca8c5d169227d474f892f193d27d65a48ad116a228ec53a8e5f13ea263455589fb1c213cae4778cf1131a3caa5cfc3d5160e397c5cf89b297cb2f946de81291736275c4ea8a83171227cc4bf8425171527ce4f9898d1782260c4c089f119e2165c72f8d7b172a0c6c79c49f1978227144e1801117ae27c25f2c9d513ae2f924f8cb13183d27ce5e089c5138623bc0088bd71626307a795c5971cbd2e6e5258379175230544eb89d51736275c4ea83b501fe3b5461c4b9b97da2f140dd851318023ec45db4b45982a2edc64a8eb11d492f065e08b449d633d747588a24968b30e45a28a4b06f22ea416f8c15176e300428981bb178a275c4ea8b8901fe2e2a7bdcad91ef632625e0cb9b17813bde4eb89d505463b525cdc9d713aa10945c48b8a961f275c4ea8b0e9397269c4e581e097832d1416f83b517d93c567f58f1517813a1e7f58bc0986f30dc7434be59b7e320268dcfeb1a353a0661b8e8097ab36fc6404ecb9fd63b2a785cc371e152ec67f585c517623ae46e14b8f9fd62e3a509ca13190134265ea8d089a9f2f946a749ad9fd626b2686cfeb1a1935ee7f58d7a9b9b30dc6e64c95992a2e6a687cfeb1a1d27d67f589f49a2f3fac68b4d199fd634626a4cfeb1a9134467f58d109b9f2f946e74d419fd635025d9cfeb176537465f28dd097332e646844bb59fd62ed2525cfeb1495272e5128919123e38ea4d3ca251236248471d4e2b921a38aa758c20504ee38ea5a2cb451d623a7c61c8b45134e3c4c4d049a7977e269a758c92f193e002c6d28aa31902002c5e18a2513ae275475889cb134e2c4c2128b891dee2e2c21e8f7914262e5473849cb992a002c5e18a25138a270c5cd8c391baa35346b88ed3087a2c4c6604eb19d6230e46048bbf1fbe2e9274fcc95168a28946048bbf1ebe3c4c7698eb1173639c25a2cc95182a28945a28a2513ae275474f8d4d1baa2e547d889ca968b2edc5cd8dd51a9a3b9475249cb9ef2269a74fc9d713aa269c2128b89171625fc7728f79172939c66b88e7094433fac525837917523d346e34eb193422efc4d3492f95a630544978ad3134e2efc7bc8fdf174924be5db89a1177e269a4d0c08f1749269e6048a3d187135c67ae8a2500e2036471d4ee59eba2894425877f1c753e0e5128f5d027e01c406c8ea51f0530e664a8a25165e30545db8b9b18723b9472f49cf92fe24de61b8f5d126e28927f5cc37192a3fac4e78c091ae23cec4d389a11cbe3ecc7ae8a25125e3ac47438f0b1442273c51e8fea94432e6c38e8a2108a2389474f4a21934e3fac7d989cf181235c479d898f0b8a0de45d48a2113962d147954eb1992a269c7f58fb3139e30246b88f3b131e17141bc8ba91342397c5ca8eb1025228844f989f1139a272c6058f911e5608dc3478b53168630346da864719e633346f98403104613c47908c67148a2b3c5418b9a9ae332546408feb13ae27544e789a71342397c6b88dbf173535c668489cf1fd62e6460489a71f66275c49789f313e235c468489cf1fd6269c4d08e5f172a2e646048eb1125e2e0a6b8cc0b1ae22c4c7128dc51d3e2e442ed8c110f4a359a6e5cdc517213fae7f5851318022e546e589ab11ea26a45b788f29cc315c45084feb9fd6288c73048f197de23c2511c9cf144639142938d57172a38bc6e18a7d14462c4c7228c17139e26ac4d48d3f1b8a18b47554a7d9d62224c53e8acf1d4a) (ReplayFast.packedGroup 6 0x367c5d589c1126a0e647f68ba51e2633b464c878d1d9620b45f64fed92ce36f43b38fed14522c941ba80da9a1b3de45ca8bf09dab3b546868bd9161e36f43b38bbf138a270c5898a3f16263b545878bbf1b7a1d9c5258379138a270c5f78bc316063f7c5d28ad7087a378c77a8cc1113a22d46718b951802144c0dd8d071e6a3012581ced5177e30a46de8767160528fe0058a3f174a3f7c7bc8f35172a39ec45a8bf10106176c5838c1e97e33ecc51e8ce3182625fa51fc62b0a0617645878ad71d3610f479b8cbb0bb62b845728fb31a2e266c218891519ad2c0e6588f351cf622d45814ed59a1a2f645878bbf1daa27045678f5f1f52002c30e88dd1b3e2eac51f8bed1626219c6768ba4947f2c3c5df8ed51ebe3ea446e8bab1b3e002c30e8acf138234345ec8fdf174a2c4c676cbef161e2acc4ea8de11d8214f46a18ced13de2b8465e8a3f1975326e69e8b41161e2acc7d98ce30302266c08785350572326464d8cd70bfe2fc448a4dd79cea3ecc671810f1bad3b565878bbf144a3f5c6de876714960de476a8f3519563f7c4338bec99572e9456b8e9b19563d447e18b9517c228f47728a4f180932ae5df8e9b161e2b5c7bc8e7b172a28f47728a4f95da079c041871d0572293c6558e5e9a1b259c5df8dbd1222343474d8f5f174a3f7c736897e9a1b3b8c4888b0f138a260c4c089c31a1a3b8c5ec8dbd0ece2aa467e80bf03ce3cd44814cfd99622efc6148dbd0ece2c0c5ec8ee3155231745878bbf144a3f5c7ef8ba519fa113c7c08fdb0b2e33c42ed871d134e3d440dd89b099fb2efc6148c5d19fa2c944b68b2915c22f0c4de8b0f144a3f5c5548dad199e2b845128fd7057210f401589a71c3a06ec7ed8f511361333e6678ef5136e269c0038db303763f6c4fa8f5118861c746ed49b7961e2b5c0158b13197536b65548b0f15ae36b46588da718ba26dc5128fd7138a275c4e38cd5057210f439289a70376144c6008b951dca3cac72f8c430fa2053c7d48cf91afa23746f38d9b0a5208846f84d0d9a1a002c7d48f411eaa165c48085db19e200445eb8b13183d24064b38a251fae36f47368ed49baf0ae466a4f559222259c5128fd71b7a3d545ec8ee31bae18b448889671b7a39b44804f559cda3b564bf8c43134e06ea480cb0f177e25fc7528fdf172a2e94671878d164f22746dd4f4192ce2c3c5df8a251fae36f45258379175239b44bf8c431d4a3f7c7e181bb172a2e945e28ad7017e1e3421e8f4119c5240e52583791cf630147e18be09dc7266c4c68fb29363310c6edcb951dc9269e52583791752269a67ecb0f15ae27bc67e8b0f144a3f5c5258379175230347578f811336376c2cb8cf10bb61c747a88b951dca310c4d381ba99fb00fc227800719fa26c448a863915ca3b8a67ecb0f15ae28944c1898119fa333c21882b91f66263472f8d7b1e162e5418d89371d5e3a924d3cfc317893d465258379175230042898fc31ea13e064c189811f6626344d64fc193ae27547e04b0392ce27144e38f3501b639ec58a837516061ec45924f4d9e9a3b4a797c91b1e5e266c6e78f811dc2269c5ca8b991e66192c4818901164d34b65338d2c9f03269c5ca8a4b06f22ea4600851303763e0476a8bc49f033e044d38b95144a3d546008513037602fc2288a211da53e0658789a7172a28947aa8c091802144c0dd8bbf14960de45d48fc31fbe2f145d285db1f013cbe52583791752269c5ca8a251802144c0dd8fb3123624846e68b6b131a3cbc5ea8c4b1daa2f125eacbd51f66269c5ca8a251eaa30042898a4303752f567978fb3123628944908dcd16d626344d38b951eaa300428981bb14960de45d48fc314422f1476980bf1897312c5874f2f934e2e545128f5518122efc7978a77174923be4778c399676307a797ca4b06f22ea44d38b95144a3d54600851303763ecc7978fc317893cbe5878ad7134e2e545128f551802144c0dd85db0f1a10f46088ed308a2288276aca25134e2e547aa89d713aa03fc76a4f1d8bee3c727aac92112363d547978dbe961f2c3c6048c3913aa275c5ea4e599f66266c7ae89831cb22d7a7dfc44f19aa333c21883f51a312c3e5878a4b06f22ea47df8e2b1b7a2c145878bb9144a2f947d98fd713363d7460a89d713aa30ec68381bb0a2630045ca8bb71d222d1451e8ce3139624c46218e771a3e257c79f8c3b1a0e06ec2898c01182a3ec45db4f3f9e7e3b2c5298b9b177e3d7c5898bbf1ef626825cdcb8914253efe5e28bed0376144c6008fbe987731cc5f28c7f176a30ec7df8c0117363b4c5a28fb1192930ee6398c7f176a38ac5898bbf1b7a2ee45f28a4b06f2305461d8c8118e631fc5da8be51e0a31cc63f8bb5162636f40948bbf17ca3ecc5688ef718e631fc5da8e2b16262efc6de8bb914960de437d8fb1192a272c7ef8ba51ef63dba77bced3168a2e5464a8ef7174a16e464f88dd149a2eac65d8a1d1506334c38c8a449e0b2cb451e8fb1192932066008b95176e2d144e58ef71da62e9473b86fb190130ee5f28ce31f6232525cdcbbf17ca3d7c5968a3d1f6232527dfcc151f622eda640cf7b167d396603887e91cb12f067d9899b1eba260c5af8469040a3962715cdbd0c962c145f28e2b160a2f02715cc951baa34146228ee0960b2ee45f28fb313363d744c18b5f121224cc72ccdcf1c61)) (q (ReplayFast.packedGroup 6 0x30465cc8f330ece2c3c7718dbd18123d745128f3b18222c3c5888b510e3a3a825a8cb0f159e3b8c6de8c09186e2d440058bef162638946948de2982325fc102813f1ba23cd456a871d1626389473d8bed07063042750cb0f159e3b8c6de8c09130626045898e251b762fb45f78f3700160ad42dc8c1314ea3ea475087b89dc72c3c4cd8fb31dc636f460489c513862c4c7128bed0bb623bc6de8c091872266c7d98e2517da26344bf8b0f0bb62c4c79d8b991f063ac47ba8b9515aa3ccc608876707063cd473d48ef981602fc4774c39961e266c7d98ee31b7a30244e289c3162638945f684510bb630e47e84f75933628947388d4d172a3dd46e64c379eba289461b8f0a9b7b2c3c5df8dbd0ece2acc52583791752271c76a8c731a222b6c4cd8ee31f663b4c688899b1f663b8c76a8b0f138e270c53b82d10d82322411b8b811686337c6798abd097a2c4c6f04a779a22266c7d98ed5161e28947eb8bbf14960de45d48dc70376144c6008b9514ee2e9456b8e9b1f6a28946888ed514960de45d48dc70376144c6008b9513363ecc7718c73161e3f5c6de889318ba2fbc7ec8c53188626347e08dc89f6b1c9c0058fa918863b9438e8fb49da73b4c6bc81bb1a0e371c78e8c050c7a31ac06d8a43165225341c88b5505f63d1a6bcc99b1f6628947eb8b0f0a2630045ca8e711d6235e46214a7794ee31ca688cc731daa2efc5128fd71b7a192c525837917523d746888fb3155234447d98c73168a34447d98c73161e2efc6de88931e9228f45408b95180229142898ac9044206ec7df8c7313ae27547ea4fbf974a3a6c5878a4b06f22ea45898fc11bc22f145c087d5087a3efa7a4cbbf1daa31cc6888f491f662c3c4e389c3159e053c7af8c671fb6187446e8237089e29345528d7d086226d468c89ed07ea2fe47138793143a334a552c2371db62c3c5678fb3029e319c0058da517de2a945898de29e933ecc5128fd718863a940dd8b9519c63d2474d8a7717493d2676a8b0f14960de45d48f491f8231ca7a4cbc50faa1bec44e8f491f1e0fd415f8bc31a92140c59e4b459da62d145e08e59172a2e746008ea51826144c00581bb17de3de2554cdc70376144c6008b951d222d1451e8ce312663b4c6218c1313823d7c005861d11ba2d245548d9f17561f3c5ad8dab196231745878ce315aa292c1bc8ba91b8e06ec2898ee714a233b43c68c9b18ee375a5adca771749375e6eb8c049ef32c3c525837917522c4c7e08dbb1be322745e24d7d961e2b3c0a78c6700162fbc53c8b131bc637840d284bd1af93b6e5878acf1f66053c63388dd1b36002c5f789c7138637943ea8edb044212f45fc8473005637c46be4d1198e63b545878a25177e292c1bc8ba91eba260c4c08d1118e63b545128fd714960de45d48f791b8e06ec2898c01172a2d6c76989371daa292c1bc8ba91ef2371c0dd8513161e28947eb8dbd112630545c68ad50e3a2ae45878ad516a2002c5f78b131f092ae66218ab9161e2b545f78b131f092ae6393822f15022dec17982210e322ae249bcee518863bc46e48fc118e5344672f8d0f1a2235045ca8b571692238460085130376371c4c78fd91e1630dc49b8ed31d4a3d7c7d44ef1961e02fc59b4b5b8a2630045ca8b0f144a3f5c7388eb115aa310c5a8800b17de2c4c7c24f798b2e31cc587898f1ef2165c5878ad5131e1c74677801116ae2c4c7c24f799ef231cc76a85971b7a2efc4eb89c7138627541688b5b1de22d5459488e1129a2d4c5fc8b0d1a6a2a6c5c48b8a9ef33b4c7b08e71159e2d445ca800b180231742898cf3148606ea738ce7114493d865128f5d1f0635346e88dd5040a3d82639ced5161e36f44498c73182a2e347bc8bb51e762e5463f8d070376144c514897f147a3b944c78ef9161e3de45ca8a2912fe28f4772871d1daa3cec4c78eb1177e3e447f58f589f232aac7c88f25097a307277cce5f0b2e3be41108a8116f528a67bc8b951daa3cec5148f79172a3b5479d8c73176a3c246de864b177e3d745128d0d161e2b3c7bc8b951baa3b5479d8a25131e2d045878f79172a375476a8bbf144a35e46a68d7119323cec7c889c71386368c6448c1a9933002c64c886717492d0672f859716a2002c62e8bef1de23f646a68d71183534367d98d0d1dc2338c4cd861d1d222d044a78931126631144e58a6514c6347c759831f12ca3b2c70b8b2894532fb45148b0f159e3de45ca814f18ce002c62e8f4d19c6176c7534a299f66263472f4f4d961e2b3c0a78c6700162fbc44e8b131b753b565df8c291eba289476a8f4d1ef22e545148a13174a3fb47488e3b127632b44bf898d10ce2fb24c6cb0f159e26342ed8c59068612f44a18c66995b36f44498e6d951a37d2509ced51e9a2efc5878f79172a28a45098bed1baa28947368cad1d623b5a656c97f1af235346b88ed69cdb2c3c56b8a291daa3d347bc8b9512ce2f646de8f5d144a397c7488933126a39b44bf8b51001618745f78b41195a2fb43c68af6993332645874a13961e2b5c3c685db1e6e378c2dc8bef1dca002c4bf8c999e263ea2656c3e312ce0e646ea8f4d144a275c4ea8cad02fa3b2c64c8d4d1ae22e245094a299daa3d347bc8b951e12259c5ec8bbf185236f41f18b0f1eba28947d98d0d1dc228f4671899b0016187446e890912fe2b545548e911682) (ReplayFast.packedGroup 6 0x234c0bb8d6e9557266c5688aab1e4239a2709caab14ea384c1c88c2495b736f473e837917522fb46018e63133e2674756800b1a1639ec6e3899115b62e645598acf18ce30fc2418c2513da26fa5f6cdbd1cfa0de45d48baf0a2630045f68cdb1c4a18b4610899f133a34fa610cdbd1cfa0de45d48e7b175e144c6008bed19b6271c5e28b951842176c4c18ce31b163bcc4cc8907170d30866de8e7d06f22ea473d8baf0a2630045f68cdb1c4a2e041ea862d1d7e271c5e28d07172a2e642408c211b7a39f41bc8ba91cf6371c5d7851318022fb466d8e2516ae00444e38fd1178930864c18c211b7a338c73e8379175239ec6e38baf0a2630045f68cdb1c4a2e041ea89c7178a3ecc6838b9909023e1c16587071b8231c46db8e391db631046648fb31cfa2fec52d8e9716161ccc6628ca108463712664cb3f04ce13cc6644c219d0630845e68c051f1616e476d8c409f172fec5f58dc4979b1bb46c58ce31799362e6de8ce31cfa0de45d48baf0a2630045ca86451b163bfc4cc89071f1530867228ce31cfa0de45d48e7b1b8e2fec4e38bc51a0e25ac7298d0908fe1f546028dc30dda364429085c11c72308463185ee9b2336f46718e7d06f22ea45d7851318022e546c88d95146a3bfc48389989db71e944934981884a249a4bfcdbd1cfa0de45d48baf0a2630045ca8dd51d0635347244bed884a249a712ce251c8a39f41bc8ba91cf62fec4e38bc51f6625ac5cc848113a63aac5c58ad70f4a3102712cbfb1b89320e6e98e85165e300a671cdbd1cfa0de45d48baf0a2630045ca83f91dc30e544cc4d859b7a3f1c73e837917522ebc2898c01172a31d456f8fd7133e36127d9cbfb02c23712777c4d118493e2e45785ef152634246fd8df91dde3e2a4c1cdbd1cfa0de45d48baf0a2630045ca8dd51a0a31d456f8fd71c63269471888f2961f09dc77f4e7b9b7a28645b88ec911f5271e07f89269f8f36f44d289a31b09272652089c89d7b3af47224a419c8a290475e49279c8a2fec493896b171539f65fd8d091d0d336e5db8dd3165e336c6018fe29c6b37546a68d4b1c6a3f1c73e49c5946228966a68c029ebb246448f89989e13191c6de8ebe984f309c7224b8f9b7a2eba56fcf0f18e927765c48a4117653f5e4d1899d172f2e5c7874d999b7a2fdc7eb8d9899b72edc7718dd3134a268c59788fa933338ec6018a2d179639264d289a311f5283671d8fc71806283248acdbd1d59335e6008b8d176e2dec7c280f317de18ac62a48f5923e23d25dfc20d15c22b6415c89e0924f2fec4e98dc49ca736f45fd8d091d0e0de45d48e5718453f1e4d289a31f8d23d671d88f49d7b25ac75e8dc49dfb27bc5fe8b9892e33c544b7c96f12e23bf274ec95312a228e260bcc171d3a2e947298e869417099c5054dbf923a248c6df4c9d95062dea680c96f1a013e1656a8f849a0732746814ea9924e3aa2711c9971c452c064c58b009b8b305c5df8dc492d72efc2934e8f93da3a3a7e6cab51f993f464c78fd09d9f02647674e4f92d6393a78cc3951e3137464b28d349c6b38d46e888f49807308c6014a799b7a0a0c15c8ad90862266c4d189a513de1c9c132879f0bb2140c3158a7919aa335c48a8aad1c922b946698cbb05b60bbc4cc8cdb13ba2b7c6c281b69e1f3c3c5974a27932a265c51349c9976627245c74c0b9766149c5948bbe9ce33b8c7f18c01176d3b8e48b8c01176e2c725b0c98715aa12f45b0862d064e2fbc3938ee31b7a261c4ca8d3e9dc732444c98aab1af5305e60b8e459b7a3912604c53d1bc13cee5468c8e9ba3353448c891f1ba2266c6e64ec195923b026decdbd17b23cea6decf3b1b7a30247718e7118163c247ae8a25138a271c73d8b0f1b7a39c46058ee318123c247ae8a250c7a260c7d98ee119c62e546418e2517da25fc79d8dbd1ce2302c604863d130638945f687d51f6626040058da317863eac76d497f92fe14746e88ad50df622745898f369cf739ec3968e751f663b84671810f0a6a2e5467c8c8302aa2e04606898112fe14746088dd09c4b36f47124ce39b7a30246718bf100162fbc60849839e7636f47388c0b1dc630241688983129a3ccc5ca8e5f198e38945f64981961e2b3c0a78c669e672e64799876701b5260e4c789831302271c4e187b716aa08dc2cb89ac9ceb2c3c51289c5138e270c041898f1cea188c4708011032a2d345a98b57169233ec67c8bf90f0e043c0d68c571e163ea44e74f3b9b7a302479d89671ce2302c7718f09173228944c189d716be3bc414f863d06ea39ec6e28b9114ce29b47978f5d129e24cc49a894b05820db459d4a6d9d222e547998a6d1222242471881e71fba2492536c3e314da34b454a8f9c9de336f46048ee31ce2302c784898313ae2d7c7788b951cbe37145c88dbb1b7a30247788b9515da338c5f8800b17de30426ddce31198e03fc5f64cc7961e176c6634c1198122c3c5898e25182236ea778cdbd18123cec4b38b991e661d9c06d4cc7998e3bc4772897e96772f441044cc7817e331c59d8f2a9ce32c3c6de8c091ce22f044bf8e59173a2c447128ea1182322745f64e71961e2c446de8c091ce23b8c6de8c09161e304461b8dbd1dd6304261bcc371ec22cdc4eb80ff1b952cde5f68451166d39c65ca8e711d621c74750897e9dd72c3c38e8ad518122c4c7128eeb17d9)))) (q (q (ReplayFast.packedGroup 6 0x24c47278e7d06f22ea45d7851318022e546ea896b191e24b46278791161e3bfc1fc8df51b862a244e28e7d06f22ea4777862b122a2db45e28e7d06f22ea45d7851318022e547388adf113a2d8405f8f85167233c2647ce7d06f22ea45d7851318022e547278a0c99232e64141820d18493bbe5fd8eef1b8924c673e837917522ebc2898c01172a393c2268e6d0f222832736cb99090239b46204eef85722e645df8eef18a9393e4958919109a11345498bfb1cfa0de45d48baf0a2630045ca896b17322fb42408a81191a370c727884b072a24d44988c911bea323c57c8efd17fa2c847428c91126224d448c8a9317322fb42408bf718822a5c69d8e2d14f6299c4934e859d0a2b7c7418ee312322fb454b8d3b1c5a29ec53389269dc7310414182b91dc639f41bc8ba9175e144c57a8da719ad3b8e7718941163a2a6c4934b1d9a7638b453d4bf7909639f41bc8ba9175e144c5fb8b8d16f62c746d380f3050639f41bc8ba9175e144c6008b951c46315415c8e3497ef374c5978e48963b0a0c2188395109624ac73e837917522ebc2898c01172a375458e8b8d16ce2fdc57f82b90e3233a44c14aff95fe35345e28c75087a02fc7848cd4963b374c5978e4899d33f1c75f844f029233a466a82cd191533a62f08ce899230e54425892b122e2e642408a8d151231046488bed1dfa259c1ba80da992330946488dd3163a2cbc7244c91850639f41bc8ba9175e144c6008b95171a2edc5bd8da701e632443158bef1c462b7c7c28e82992339f41bc8ba9175e144c6008b9518aa0ae471a4e2393462694550862a9c9f2e645f684811bf637e472780ed1dfa2c82646cbed1a1221dc1028c8c9eaf2b5c755499195a63aba512ce7d06f22ea47c68e6314492bfe57f8d4b1322374a7f1cc031fc539ce7298d0901b239ca519ce7d06f22ea45698ad71f1a28ca739c071125128de56b8e7d06f22ea4315800717de303451b8b8d1f1a317c1a18dec94eb2fec53a4dbd9b7a39ca689cdbd1a2531e66de8c789caf36f472b4b6d9b7a2db2722cf571c89398e6de8e629f1b36f47c64bf39b7a2fca764cdbd1d913dde6de8f769d7f36f475f4ead9b7a3ab2617cc2f1c89285e6de8a169b87370c7224baf9b7a2eba6a3cdbd1a8d27666de89d89a1736f46854b8b97163912550cdbd154123e66de88f89a7f36f469f4bf79b7a2fda512cb8d1c92320a4bfca2512fd389e4f68e269e973d2c5cc4d459c46351253ac5471b8928be3c48a2e9dbf27b42b88ede932336f473e837917522ebc2898c01171a2edc5b38991178a2fda4c8c5a1124d2fb66de8e7d06f22ea45f6899114ea3e347318b8d1e1f39247424b77956a2dda53acdbd1cfa0de45d48bfb175e144c6008dc514ea260466d4a759b7a2c4c4c88a7512fe2fb473e8379175239ec6e38baf0a2630045ca8b991a1212045678eab100618b45f789c71db63afc0058bc518823c3c6bd8c791bda100c7324d7b9732161c2958c249cc327ac5718e609b4f2fec4078dc496ef18745bb89979326265c6a24da59702345253acb99090229d46de8bfb18262b444c88e7d06f22ea400588dd06362fbc6d28a4d1b4e26147398d7b132626546488cd30de631f46e28b131d55369e6de88dd149a002c30e8ad1138239f41bc8ba91cf6371c5d785131802369c4c98995132e324466989ff14762b440058bef17f637145898eaa9477336c51d8ab513d635144ef8da89477391473e837917521bcc5e28bfb12d616845c54a7594ea28ec612852b1db631026d4cda91b46071c319855d160127fe6de8ad111ba29346d38993132a334c4cb861d1a7a002c5f789c1132239f41bc8ba91cf6371c5d78513180227fc7228e7b1cfa0de45d48da7132623745268ad1132a324466986f3178a265c0058da517f626446e3896b15ea31f4659861d1a7a002c62e8ad113822ad46d78fcd1a8a0bec5738cf3056237fa659c5a1171527fe66d8ab31a8a27fc1c38dff057232cc6d789db1811369e6de800b1b4e18745fd89c11cfa0de45d48e7b1b8e2ebc2898c0117322a844c489871b8a2b0c5608d4313da309423c81730a52200c4c08cda958736f45fd8e7d06f22ea40058aa1131237144c38da7175e144c6008ac308f205cc29488031302336a561cdbd17f639f41bc8ba91cf6371c4e0800b154226246d78dc5130e262c6d1861d18262b445d7851318022e6461289ed1a862acc5618ab719b6329c47b8e4517f639f41bc8ba91cf625ac5c58dc511ba2eac5268b99090227ec6d088dd1b3629347098e431c15384e64886f30b422f126d0ccc313c236847228bfb12d62e2c6e28b9909021bcc4f082a31881368662086e9178923de27581c70fba271c5e24ca791ba329c0058da7043617ec47b8bf4982736f475f861d182526466de8bed1cfa0de45d48e7b1b8e2e644cf899d18063ab44c88da11cc6002c7098dbd155639f41bc8ba9175e144c6008adb19b6266c6418b8d17da300c7318e7b1b8e341c5ca8dd51ca638546a64aab9c8a36f473e837917522ebc2898c0115b6336c5f68c031cc6266c6418b8d133e26746d080111d5a002c3938549172a24ac4cc8e7b1b8e26446838f5d1baa34147298d09178a2aac6de899f133a2e842d68ead001636844c88b991c262a8a555caab17e635347198cef1c523c847db8c0515d6340c5bd87d30fbe) (q (ReplayFast.packedGroup 6 0x2fd636f8bf49a6f2b841068cba9c3f374c6008bb693732b5c5598cbd09a21b7c6a48add1a8937a64c98ab1133e34fa4f1c6df13c607a46f485291372387c6a44edb865224c254ec7671261309641a8930964309744984f0f87c624c2764c893126123ee0948930954307ac4984cc38c9624c249dc993132a3342790cead00163c82770cbef001614ac64f4a998b0e3aba79ecbef001618b45708a2f043635125b2cad70f1a2d946f189871a7e18b262fcbef18bd298653089051e792b465688c9e950f2a1c3488a989cef2a3473b893b1dc1317662e89931985317662e8aa119df26144c38cee9e7724c44498c29174a3cec5924b71975e144a4b7c9ef16512e664b78b9892e325c45cc4e519ca22e62620cc4117313dc60388f709c372b844f683f51c3528be2958dec9f9f2b1c7e74a99953228ba73bca8d1bf53c8e2aa8a971e452ff64c88ad311ba2eac5fe4c4d88a23132486c931121a3a8c73b895f167e27241bc4a1994322dc476488fa9423018c508493b927637ea56ccad9023a32ea49dc93b1be92cbe59888f29c4f0e447134dd39ba62cbc6018f0e9edb086c7b64c4592123112729c4d105063152627c9311126313a6fbc931025237da7d2cb8d126204a47d24e7d975e374c2898b8d1f4b30047d24bfb959a03cc65e4d43934a268c5504989931226146a14bed959e317c1a18dec9ab727746e24efd8a8e27746e24b35959e3abc59a8eaa926324c477e83751ab621345f6896701b524c66ad884d17da259c4988bfb1cfa0de45d48baf0a2630045ca8b991ca612045908c25079a2a7476d8c4118d618f469b8b79124e37145898981138e35946b4836d1072257c5198bd11a02390452d8d991c6a336c6838bc5113a30142dc847f1dda2faa612c9c717da356c4268f3509022fec5cc8b21184a10344b3893111ea39f41bc8ba912d6394c6848b131db63104487898109022e6476d8c41146628942408b991db631046488e7d06f239ec6838b3f15ca2e9c0038c0d1d5d243e6e185b5124e371454d895f09a234dc5bc8d6906da2f44720846b121e24a46cc8b2b144a341c5e28b0b0b0e2cfc602847f18aa1e8c3158bc31415356e5fd896b173212046ad8dc31b722c4c4c089c71db631047278f4b12e5393e6128e7b09022e6476d8c4115a63d2c5f689671a0e393c5d38007181a3aba6dcc93114492e9e6488e7d06f22ea458989c7174e32ea4b9c93114662b8473e8379175225cc65d843d178a36626aec00b193d25ce0038c0d1bb1356e4e38bed1ab634242da89731ca623d443b8d5d06ea259c7f2858100e636e46b085791b82216c50a8b17051a35b42408b99164210ec6aa8d53126239f41bc8ba9146e036465c8075117631044c08a33124e33744af849f128a2c8c59f8ca117a2148c7478d7b1f1a398c5c68fe2928b341c73d4cdd962e1d0a51bcbed1ab621dc73e837917522ebc2898c01172a375473d8d07178a27142408b9917da356c2da8b211a1225cc72988f510ee35742bc89671fca37041ba885b142a2c5c21d8e7d06f22cfc5748931144a2b443de8931144a39f41bc8ba9175e144c6008b9909022c4c4c08edb19b631046bd8a3719b935866b0885b125a24c447a8e7d06f22ea45d7851318022e546ea8d0517da394c4a2890d07f636646818a2519060aa45c681a302da23f447f88d319b638145bd8e730d0e38fc71a8cb51be1356e5f68d551aa6259c49888f51cfa0de45d48baf0a2630045ca8dd51a0a394c6848d5b12e63f941ba85811ac235ac493893d1ce628e44a2890f121a35746cc8d031c6a24b442d8939144a320c0d18b8d17b205b447f88d319b63b3c5bd8e3f17a22274720817d178928e65f68967124e35544af8bd9073124f64938bed12ce34246ad89731fca37041468d551aa623d47298c690af21afc6ae8bd1121e257c2354d5b97da259c6ad8a9b124d2cae595893d14712ff665d8a0319b924c65f68d0912622ff464682cb1b2a37044b38fe512e6249c4ae8fc4991b2ff449888f51ca634245878c8d1ab92ff65fd896b17fa370a47ace7d06f22ea45d7851318022e5448c88f497fb24c473e837917522ebc2898c01172a2e645f68e531a1212044b38bfd0a4237046ca8e6d1cfa0de45d48baf0a263004549898119b539b66208e6d1e761e444b98a971a72155447a8d5c95272ff42908d9517da259c4988a93146a29944868c851b4e338c6c28d909b4f2fb44868e7b1a0e369c73e83791752323c5e284a31dde25fc52c8d96946b39ec6838da717da259c4988e7d06f22ea451a8c8f138e2f126c2c4d91bf125fe73e837917522ebc2898c01172a37544bf4eef9b4e3244777862b000e2fbc7c28d8497fb2fb44b38bfd06ea036a5fec931138e12045fd8b991db631046488981162634244b98bfd17da259c73e837917522ebc2898c01124e37144ae84d11ab60f3466d8ad71d562fbc3158cbd18aa2b9421e8e98991f393c6474a359ca639f41bc8ba9175e144c6008b951baa34147ae8d0317da242467184e1146a259c7a94a358c8a28d2727ce7d06f22e645f6848114fe2b945708b3f16420f346ad4c8f95ae324421e8cbb0c56001c5f78d850bb6378a498ce7d06f22ea45fd896b1262271c6478e7d06f22ea45d7851318022e54727844d161e2832647cdc31922323c53a8bc51b31323e2268bfb138e) (ReplayFast.packedGroup 6 0x12643d18d230dbe17ec5668d7f1a2a36c40c18cbd1b062b845fd8d1696e7329450b8513188630045ca8b731ba62e344c08c1712de30045db8ad712622e545408b7b1d822e1c5d88fad1d7216e471a4eb99302305c4988ad71d822e1c5d88b0f17de18ac3168eb913922e244ae8ac513322b747cc8c0a96e73aa45d94e9d89321e8c6bf4b87887a34da484cadf12122e1c5b98e9c937330044868a9d13722ebc47c8da517d126e66008b9513722e345b38c4315022dec6008eb71ba6260460b896b185225bc5db8a9d12aa387c58a8375171228bc59288f1101e1b7c79485f11d7634743d88bde9d6f2ec454d8a2f1392257475b49b99c6e2eca6d2cdd312de2edc49889551ab6200c3d184991302305c56b8eb51b4a18b45f789710c5627bc5708b63184626e42dc84f3135e2ac27b8c8031711308e6ad8c551976134457089709d7725546068b811d762b3c73f4ebb971a144c7608b7b16ce2a046214bed981a2e045f64e41964e3532607c84b13312a7e54f8c0e96672ccc65e4b7197922dc274ec57f133125564e48f7712aa2ec27bbca1b041a0a0c4b84b9994363c4c5cc8e8695bb286c56b8ab315ba27bc4fb8989132e34fa4aac95f084a2c4c4b489671c3e25545d98375145d25564a9895112aa3ddc71b8e9d18d2390464a8b0b011a3aec4868b951802144c47c8d5b18461e8c6654c23953a2fa2538cb67171924665068baf0a25283648f8c011729247e48f89191419373e5388dce9237246c6008b949caf395c6114a1b9302305a508ca1b14213d766ea8d051eba246c6818f71141a03645504d4d9baa27146a68d4b122e39245e5491b923624845064bfb8bf62fec56685f115762fd2607cc0f14b638d2692c0ed145d29c66828a7106f22ea46924a719a0a37545388b951d4a2b1c6828dd514e22e54752891d130a3a1c7af8c9f0c3a24ac75f8e80958f2e545638acf148a2a0c64a4a71930a24ac740891d14e22a345d483791d0e3c8c60b8d43151625d47968f1514f2353a545c92b1d02350c3158a8d17520de4538891d1d0e3c8c60b8bb3130a302c5458d4f177e2e22796c84b1e592a2e545884b18d92a366928d0494e334145388a8d1096353c49a898512563a04682891d1d0e2ecc6ea8b951802144c50b8acb12ee3c5479d89ef07ea08345b184a9177e2e22565cc2915f628bc5928acb1a463f1c0038965178e34d460b8a7f1d360ae45f34a7186f22ea46ea8b9518022ebc2894d25975e144c6008b951ba92f9e0798be6951b26144958e811a0a24747c38dfb1bf2353c54680ed1a4a0de45d48dd5172a30045c785129a4b3a1c60b8c29164a350c53c4985923a2614692837917662ec41028a709a4b34146ea8b951802144c5d48bae94e337ec6fc8a7314e203b451780a91a4a252469a4ce581e633924c2cd05130a3a946008513175e2ea41bc8bb112563a0454c892b1d02304c6a78a9114ae01c403a8cb69533305c5698d43153126165ca8dd49bcb2b3c4018de49347268c5ca4987930e26147cb4bdd9276342a665c89d164e2f746654f3d93823cf468d4b8d971a374a4d1cb7118012cbe6e3837512ce387a4d2c471073a352254dc9671fc931ae6358a2e92d325a454d85b51a69301e39784a9197632f43678c0695bf2b7c4d289a3165d2b7e56f899f133a2cba55acae3156a37640058bef0c3a2b4c4e088c10e3a3b045fe8d450c7237a25ccc5870a562e625bbcae316ed243607f89c89cef144c729cc01172934de5f7862b170234dc68c8e531ab52ff62c38bfc9b0f1b146c3493182c2356a478cae511e1249e71a8adf1212249c5c3857f1419348e7528a81148928666918a1894c329844984ec99d9239da683c90d1a0d330e6618c449ee33dc44984f7d99863df2540cec91501327647d8c9c994332846834bc7978e24c274ecc251d392c3e7648b0e9e533ca44984ea39d4624c27d6cec91f592a16498849f150a07ac2e78f0114d632fa54eca9d1e69244e76489129bd7330c6f54e9391f63a4a541c8fb150529be53789309ecf3d9c4984fe5953a3f92565cec915953bfe7648efe9d6f3adc4984f999f3224c26c3ccc31b0d3e867d089309e333c644984aa195423d927c3cec91f0d3cb679689309d2b23ec74a4f0f91f62a0a6e8cdd112613496692893097bf2f7c6834b3f967e341a745ce8b126131b67648c6c9b8f371c50c4ca5994a2862602cc051a0d2f165e28a1898a32a846284d319a6224c269acd3512612dce6618b72943f3b2450f4c6b953a31aa524cec914913fae7f581509bf73b246fd4df99d9237e2673ccc319cd37d67648df49c833c3c7204c0f9642303a65bcaa1196d387e54e80da98d330946344b8799862e1a6d2c4d11b4a3ad24f7c9ed139225d44f7894d1c3e356c4e489fd13f228044f788030f4a305c56b880f1d6a18b41938bef16ae3afc5c98d77001618ac4dc89e1197a264c69f8987193e278a70fce1f12be2f8a70fc9c913da109450b85131c3d3aa64918ea897c72a747878fe5164a2f8c4a889551c8123c64078f5715ae18e4478496f884a2722791c93116323cec791896e9cc3180c7304d079a0e2862517ca2f12d538ee661890b0cc62e1a491c91d124638ea4c0c7a51391249e6618b729a4724c46918dc694bb29744984a2f985225bc5924a9980162a640a78a2f1a2d2de64cf899d1a7d))) (q (q (ReplayFast.packedGroup 6 0x39c65d48ad316262ebc28989091ce230d45698c9f1eae2fbc6ae4ba5974a30045db8acf180a31e46e2895b01fe200c7558bc5064e387c5928c40980b2b3c5d28b131b8a3aac5f7800b1f512c964c083750c7a2c946028a031d39327e5698959193d332e5d48baf0a262bec07f8bc519963a946008b95124d30d65d48b13175e144c61a8f6d14c2394c5d48bc513222ca45d48ab315a624244e08ae1180e35044f489ed1a8e2fb46e38f5715a22fbc486862b19762862594cebd18523c345944f6d96262b647b64a1994323d72603c62d1eae301a4c8cba915a627044c88b350016187446e89d917de2eac5bb8f8518aa371c4868b0b1ece3d72530cad3138229845b28ae5132130d661a8e4515662b4c4848b131382327c005861d181a2fbc7ab8de313b22ad45714c3596262b647b64ebf9d7e053c30e8c3492d725ac6e14fc79f8e34626decba90bb6371c6de84031a2525664ac8d4c97db002c5f78f5713b129867b68ad30bb6378c5f7800b1f5132ee4c08b0b01ca32ea571cae31a3227a46a04f6d9752246472b8ad31eda371c5598dcf175e144c4848ed9172e270463a8a6115a63db44e08bed000e3ea4559800b0c3a2fbc7ab8b2713b2315457184f31bd23512530cbc514c2330c6814d4d93b2002a486cba9175e144c4868d4c96cb2acc56985db1bc62d944c98f3c95cb002c5bb8bef1eae276265dccbb15ca2cfa530c98114c23d9c52e8b3f155a28c256ccad915a627045f78eb51eae0d0c6f68b7713b12b660058fa896ef27ac5bb4aad95ca2ab456c8d4509512c3e7308b0e99971e345598ad313822c9c2dc889d0c5a2fbc5ed8ccb0e4e002c5ee8dd91312262c347894d13da309c4f689eb113a0bc44088d471a92108c0b089e513ce2c9c1938b93192617c47068c8a984f18b459381610f1a10241438c271b8a2ca45d28a971f422fe45868d349d4b2ea45d785131d0624366008b94982f109460b4c55997631545708ae31a9213444ec4c1798f23c4c75e4c79974a3af27afcebd1ebe3912741cba913022ebc2898b9718f23a0a48ccba91231395e72b8ba9975226061bc8f779eee260460b4f779ba63ddc4868ea5143625bc5db490d9ba6286c4868b9911f2144c600896f176d2e665cc8ad31846187464f4b0f95c6301a611cc2309e62c3c5d88a1b1392285c53f8ae116f23afc6058a1b1d52109464a4c0b9816374437c8bc9175e144c4b78e70942f285c77e89c91ab6308c27985b916162e6450d8b3312e227bc5b18e27161a3afc4b7895f192a39c454f8b70980f18745698fcf1322301a611cefd17322b4c6118007181a327a587cdd31eee286c4b78bb71d4a2b4c5cc8b0f121a300428988f91dfa308c0038c0d193d2c3e6e9843d121a23e450d851318022edc21289c89eef286c4b78c951eee2ec45878ea9133229245d94f779ba63ddc4868a1b12de2edc600851311f210f44e489631ab62ebc5898afb1a461b7c2fd8ac503063a745f4863d1c3d3e1e6278c0f1f0d2e1e1fc8b869437286c4dc899694372e344868a1b11f2144c5b98b67188630045ca8ea915022dec5648e87143e285c760862d064e2fbc5c08ebf185a35cc4cb82211d3634dc70d82b90e4a346470785f119c93b065c6890d143623e42898b7316ce310c5408ec116f52e1e1ca89989437286c5c389311eae356a5c3c981182d286e50d8931143e2b5c5c349979302305a50fcb73142e243450f8997175e23e44898ea5172a3aa47438bb3185237544c78b7f0bb611441938b5700222da425e8a731fc937565c68b7312263a945ca8dd51a0a2cb4506891b121a265c47c8a1f17622b7c5428b7312263a945ca8ea91d0e30a45d9890d132e23e45d78a1f04423b041938a731fc92a165bd8a851c820c9c5b989131d4a2e547548e8718522ecc486899711f22ebc50f8a731ee23f92542cdd51a0a1fa45428d031bd638ec4cc4a859efa234c542899894e7258c4e44fe59c3e3f944c0863d164a305c5c48be909a23a72489c90d132e23e450f8bb1142e2c3c4898a73172a2914760862d064e2d5c61680111f5a2de475f8dcd16d63afc5bc8fad1592088448e8dbf138a2274732895112a611a46344e659cca31d25b5cbb3149227145b5889d130e31d42348df902ba03b4635498795920884732ce65130e100c5138d3e94e72ec45878ea9176629244cc4997971a2ec45b98b670a26310c6008b0f172a265c5d98999149329241028a731bf23e6469249978a2630045ca8ea8943f2e345d88b7316ce243449889b911f2305c2898c43143e30045878b9513312dfe2ed8b7f1006356a484cebf0c3a327a48fc91f1baa34144844d4196f235025b9cb7313722b3c4cb8b990c5a2fbc00589911dc235224cbcf571ab535064c489971a8126e64078d5a96e7260460b4a17942e374c5b9896f121a26e447c851318022edc5ca8ca5173238dc6ad8e87101e30a459a8a9b1649285e4c08c1693732dcc5cc8981182e3bf456989b91ab6379459a862d1dc235224dccdd313723a1c614896f176e30042898a1716e6260460b8efd173227744aa8dd3137225bc5db8c010a26285c5d78981182e2b845728c0b1e522f224aacb3315362c92599cad31322134459949b992de325471b4b7396e6258c4e44b73971a2d9c4868b731302305c48689b90a2623e477e8d5b175e255454e8be91b4a) (ReplayFast.packedGroup 5 0x2ebc5388c4316a6371c00f89eb0a2630045ca8ea913822b3c5598f8d1d7e274c5c44ebf9d7e3a94593889d0c5a0c9c5f78b81134a3b7c4c48d41142230b43938dc31a3234fc55d8b3f140628244ca893b19d622947bb8b7a9efb2f144338f8c925b24b47be899896a7371c2b8801f13d62b3c228898f0bb6378c3168b531a7a269476f8a111bfe18ca7e7cfcf178a219c7c64e7f959e18b430e8e7e9f9f2ebc5388c43159e24242898c01172a3aa47e78dc7159e007c59a8dc70c5a2fbc5c08edf00163abc68c4b359bc62c9c2ed8e829f9f3f3c5bd8b8b175e29c46218acf1212371c4e08ab31f1a2e240b088031bca2cd43168bef16ae3524393800b13da37b44c48d411b7a343c50e8ae91d4a26545788b3f113a334461788a51eef3ddc76d8a869f9f3f3c1108c5f0015255e4ab8a411a653e367c68e8b1bf53e365d28f8c9bf72ebc5d28a7118862edc2898a811bf62ebc5388c4315ae342c5d7851318022e545c38eff1bf22664404890719cd342e6858c749bf730045ca8b7b1592342c63a8b871dfe37ec6fc899901ee03b44838f191ca225e45374bdb98ae1c745f78b5717b61c9c0088cee9a172a045d7851318022dec5ca82211f0e243462b871d17de2d5c5ed8727002233be6778e551a1531d66e78baf0a2631d45cb8fd71c612e965d28e5b123a2ea47244ba5974a109463c8ba5182e2b4c5d28e91128225744af85a1178a2b445474941974a25047488ba51626373c5d7851315a224345878e9318ba395c2798d0692830ed45e24a8f9b9e2ebc2898909121a2a3c4a08af51e1e3a4c6fb8e5715e629647518947121634c45168a691cfa2c2418d8fce961f2a3c5d785131b8e3a4c5878c5d1cae2c2c21e8a59180232dc6288c2f172a01c44cc4e91974a3a445d28baf0a262b4c5898afb149a24342dc8b8d1f9e002c30e88dd1756315257dcba5175e144c569890916262bec6e389811e1e16e45be4e91876a2f1262ecf0f16f929365d7851318022e5448f4b0f93a62c3a568cad315a20b7c2dc800b11ba293462e4b7d95a62df46f6800b0c3a23745d58c5497532ea44d18e909ba73e946e94e7d975223ec73e4b8f97522e3a5c6cc9d17193dde7bb8ca09cc72ea47314f8d97523e345c6498193022fca584cb0917192cfe4c08b3e9b8f2ea46e3491992322cc25d7cba9175d396e5d48e5a978b2ea45e24e579cae24646814b7b96f62e325becb7d17192ede5d48dd3175e144c6008bb6974b374c5d48baf0a262c4c5d28dd317522c4c5d7851315a639c460085870bc63c4c2958bb71f8e3af407f896b178a332c2ed8de31a9218b2665cba91996371c59789691fd5)) (q (ReplayFast.packedGroup 4 0x24ac5d74ec99d922de43168ead0e4e152456a8c570e3a0884735499f933e24ac479899d175e300c1fc8efe975f2ebc73b8998933b26745c789190a263b646824c039d922ebc2898c03159e2bd47908dd2959f2edc6018ec9159e2de43168ead18ce2c4c6f04c039d92398c6014c67959e002c1a18c66925724ac764499d933a3b224cfc99f1d933b240478f8c9d932edc7648a8114e13b265388ec918e92a065d7851315022dec6008ac904422e547c38bdb12193b267c68baf0a263b246008b9494e329c43d28f8c94e32ebc5388bb718862f144b38908978b2f147be8b8b1b8e2ebc5388c43159e3f3c4c785db1712200c6264fcf9efa3f3c6e78baf0a2630045ca8a71188627045678ab31f1a2c6463a8e57175e144c6008b95120a2d4c6f2862d134a30bc71d8d871331395e72b8ea9182622745a9816110063794316832717de2e043938989129a387c5928c291d792f1669f8bc492cf3e344b38e1f06ea3d7c7d08956921324245e288671f1924265d7851318022e544848b8b171237945f7800b1f51242600f8acf121227045598e7f1c82247c2ed8de317de002c7578d4913d22b9c6a04e41803e39045f7800b1f5134fe4338f8c931326246a08d3f13ee24ec3de8e189d5331d47548dc7121a24b47414b5397122e2a7becf7d1f9e) (ReplayFast.packedGroup 1 0xa89180637d4601899f01163a52544c99f1512300a4cfc99f176e300c764890d189e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x5040000000000040180050000004100060640000100040401800400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x5040000000000040180050000004100060640000100040401800400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have b52 : plus l z d 52 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 52 = true ↔ _s 51 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 51 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j21.mpr trivial)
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
  exact peel_all [8,34,47,48,58,66,80,102,105,106,113,114,128,134,160,162,175,176,186,234,240,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b23,b24,b29,b33,b40,b51,b52,b53,b56,b57,b64,b67,b80,b81,b87,b88,b93,b117,b120,b121]) rfl
