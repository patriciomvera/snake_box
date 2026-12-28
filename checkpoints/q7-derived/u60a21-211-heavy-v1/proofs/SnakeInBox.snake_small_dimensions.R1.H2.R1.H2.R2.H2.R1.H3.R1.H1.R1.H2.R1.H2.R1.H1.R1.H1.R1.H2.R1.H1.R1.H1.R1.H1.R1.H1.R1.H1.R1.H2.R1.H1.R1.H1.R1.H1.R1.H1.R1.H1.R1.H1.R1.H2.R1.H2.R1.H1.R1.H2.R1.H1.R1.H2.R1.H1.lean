import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 1188499817268455151218130681952)) (leaf 4325759)) (.fork (.fork (leaf 4489697) (leaf 4555257)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 460020114175) (leaf 131405666967751)) (leaf 111610833232003)) (.fork (leaf 4588027) (leaf 4260119)))) (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 123710025179345)) (leaf 62129454227497)) (.fork (leaf 127008828317795) (leaf 4276553))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 4374849)) (leaf 87421577486363)) (.fork (leaf 57039645) (leaf 4407687))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 1148880900271092483464258715728)) (leaf 134705812644067)) (.fork (leaf 673482905652448238364382035976) (leaf 140202699579551))) (.fork (.fork (.fork (leaf 54696447) (leaf 128107668906183)) (leaf 70926889394241)) (.fork (leaf 53959077) (leaf 4473271)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 4440571)) (leaf 87421443301511)) (.fork (leaf 1143928535577249675705230868558) (leaf 466194883345))) (.fork (.fork (.fork (leaf 109411004637315) (leaf 127005338427527)) (leaf 476799378221)) (.fork (leaf 56531679) (leaf 43433863553039))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 120, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 99517816152117)) (leaf 4497955)) (.fork (leaf 453979579121) (leaf 1010224360840251973481186525208))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 4587987)) (leaf 4456953)) (.fork (leaf 53331750035473) (leaf 120406925860891)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 438945358537)) (leaf 4292939)) (.fork (leaf 139103322218653) (leaf 70926889590897))) (.fork (.fork (.fork (leaf 4424185) (leaf 4276569)) (leaf 1178595087991454503742496538716)) (.fork (leaf 4538821) (leaf 54155709))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 4374837)) (leaf 1208304440598833875861399470184)) (.fork (leaf 647) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 118211393151111)) (leaf 1084509830362490931463398277174)) (.fork (leaf 4497955) (leaf 47782756376)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 4424089)) (leaf 445254361817)) (.fork (leaf 123709890896077) (leaf 4276531))) (.fork (.fork (.fork (leaf 118208171532423) (leaf 4243805)) (leaf 68725718491165)) (.fork (leaf 35736342732817) (leaf 4309289))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 4 (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 85214097530899)) (leaf 53778831)) (.fork (leaf 1252872095844639916863203786938) (leaf 4473223))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 64328745918563)) (leaf 4571547)) (.fork (leaf 68727597867061) (leaf 41743278143)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 127007486189767)) (leaf 1138976170883411369896697167948)) (.fork (leaf 95115071037453) (leaf 54483429))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 70927023824991)) (leaf 58384669)) (.fork (leaf 871577492225609516479488393248) (leaf 70926084087873))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 119311441764563)) (leaf 4522397)) (.fork (leaf 58203051) (leaf 18144022454295))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 443777786579)) (leaf 140204444672231)) (.fork (leaf 59928820162629) (leaf 4440499)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 767577834835439091427274276902)) (leaf 4456879)) (.fork (leaf 693292364427837485998026178580) (leaf 4522489))) (.fork (.fork (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479219892256)) (leaf 4555191)) (.fork (leaf 4210967) (leaf 123709622395033))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 54] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211063) (leaf 140203773255855)) (leaf 1247920940039705215139034103928)) (.fork (leaf 469013799703) (leaf 4522493))) (.fork (.fork (.fork (leaf 4292893) (leaf 121510330736797)) (leaf 103915996749877)) (.fork (leaf 96218744217647) (leaf 125906229502117)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 1218209169838954549289179250796)) (leaf 4276521)) (.fork (leaf 4407767) (leaf 57826173))) (.fork (.fork (.fork (leaf 49796268086) (leaf 4260113)) (leaf 141304224751809)) (.fork (leaf 4342093) (leaf 122610110881991))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 131403384938543)) (leaf 53331750412361)) (.fork (leaf 1168683104938148213610415063128) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 4456857) (leaf 53332555702301)) (leaf 1267728283084220674327277207680)) (.fork (leaf 4473315) (leaf 70926889607277)))) (.fork (.fork (.fork (.fork (leaf 4489629) (leaf 140204578889967)) (leaf 66526426882133)) (.fork (leaf 4342091) (leaf 463107498759))) (.fork (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 4489665)) (leaf 48185458718)) (.fork (leaf 5014110) (leaf 42280214599))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(incC true 25 50 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 478275953455)) (leaf 54494462076)) (.fork (leaf 4276601) (leaf 452771472107))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 4563499)) (leaf 99513654485013)) (.fork (leaf 128108608643271) (leaf 55417431)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 140204444672215)) (leaf 35737953542169)) (.fork (leaf 1247920940039705221736103870584) (leaf 140200551833775))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 58384705)) (leaf 4522465)) (.fork (leaf 4432411) (leaf 4538781))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 26)) (leaf 139103322218701)) (.fork (leaf 444985893593) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 4489723) (leaf 106115557138605)) (leaf 136901614280857)) (.fork (leaf 861672762837928402911926845516) (leaf 29140078338053)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 114912724066501)) (leaf 53330676293649)) (.fork (leaf 58022805) (leaf 1193447346517305449837751713954))) (.fork (.fork (.fork (leaf 66526426882073) (leaf 70926889590881)) (leaf 4325657)) (.fork (leaf 54532587) (leaf 140202699579599))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 4473305)) (leaf 464718308107)) (.fork (leaf 53330676293661) (leaf 96217938927759))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 134705544192197)) (leaf 4596271)) (.fork (leaf 931005867408065628105368862776) (leaf 54319569)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 4374835)) (leaf 4407743)) (.fork (leaf 57105189) (leaf 44025258081))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 51129505521691)) (leaf 822053845287149898848545570828)) (.fork (leaf 35737953558581) (leaf 136905775440055))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 911196409186092210183895384112)) (leaf 87420906365063)) (.fork (leaf 57662313) (leaf 128108608643239))) (.fork (.fork (.fork (leaf 4407727) (leaf 53762445)) (leaf 4260129)) (.fork (leaf 4243835) (leaf 58384719)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 445120127705)) (leaf 4407799)) (.fork (leaf 136904298930329) (leaf 1129071441200555326253214793800))) (.fork (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 4292895)) (leaf 114912858317003)) (.fork (leaf 4538839) (leaf 1158785629216065251710269030484))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 2 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 95118293082253)) (leaf 57645927)) (.fork (leaf 1119166711812874212685653246020) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 455724622579) (leaf 1247920940039705221737177874552)) (leaf 64328209031237)) (.fork (leaf 123709622509721) (leaf 4334095)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 55630449)) (leaf 99509896388659)) (.fork (leaf 50601672770) (leaf 127005875364007))) (.fork (.fork (.fork (leaf 48453926946) (leaf 437468783299)) (leaf 4325655)) (.fork (leaf 473846227747) (leaf 4292961))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 50064736314)) (leaf 66526426865737)) (.fork (leaf 4391295) (leaf 47245819920))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 4268551)) (leaf 139105067180253)) (.fork (leaf 48856629288) (leaf 17044242358287)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 469148033815)) (leaf 4473241)) (.fork (leaf 4473319) (leaf 64328208916533))) (.fork (.fork (.fork (leaf 96210421899303) (leaf 53975463)) (leaf 440690401997)) (.fork (leaf 615) (leaf 29139004497941))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70927023824959) (leaf 881482221023039860632889884708)) (leaf 95111849811981)) (.fork (leaf 4210971) (leaf 4506087))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 57219891)) (leaf 91819355463811)) (.fork (leaf 458543538941) (leaf 4260121)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 4227369)) (leaf 1158785629363639204299945443412)) (.fork (leaf 45636067449) (leaf 4587993))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 732911281978543932467369508872)) (leaf 5218911)) (.fork (leaf 1129071441495703231432567619656) (leaf 66527500738633))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 70926621089889)) (leaf 846815667870933741150711365654)) (.fork (leaf 464852542219) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 54352341) (leaf 4506057)) (leaf 4227357)) (.fork (leaf 138003407855771) (leaf 452637237995)))) (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 457335431929)) (leaf 85214231765019)) (.fork (leaf 4358441) (leaf 58384657))) (.fork (.fork (.fork (leaf 56548065) (leaf 4456849)) (leaf 4276563)) (.fork (leaf 135805189939383) (leaf 4374811))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(monoC true 25 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨⟨(monoC true 21 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 931005867666333557035696324664)) (leaf 127008023044231)) (.fork (leaf 732911281978543932467369525284) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 139104664461493)) (leaf 134705544077493)) (.fork (leaf 70927023825015) (leaf 51272843340)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 1143928535577249675704961974350)) (leaf 1084509830362490931464203714614)) (.fork (leaf 137997233119323) (leaf 56498907))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 137997098901595)) (leaf 125909315919971)) (.fork (leaf 105015105871919) (leaf 911196409186092210184164016176))))) (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 4473337)) (leaf 53332690001951)) (.fork (leaf 70927023349823) (leaf 4424141))) (.fork (.fork (.fork (leaf 4358521) (leaf 812149115899509319876720754696)) (leaf 119309428007063)) (.fork (leaf 473577759523) (leaf 1183547452611514839356069363806)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 4292989)) (leaf 629)) (.fork (leaf 136905775308983) (leaf 4243813))) (.fork (.fork (.fork (leaf 57056031) (leaf 53332287348761)) (leaf 141304358985919)) (.fork (leaf 792339658304644129070137081888) (leaf 42951385169))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 92, 108] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 39058595863)) (leaf 4587977)) (.fork (leaf 623) (leaf 4342113))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 48934106112023)) (leaf 841863303177095435342177665044)) (.fork (leaf 35738356228129) (leaf 56335047)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 67626072694811)) (leaf 120407194820635)) (.fork (leaf 53330676293663) (leaf 55990941))) (.fork (.fork (.fork (leaf 122) (leaf 119311441666201)) (leaf 35736342700049)) (.fork (leaf 455456154355) (leaf 70926621139033))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 109411541508227)) (leaf 4260193)) (.fork (leaf 4587981) (leaf 48932092846103))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 66524279119897)) (leaf 123710025162911)) (.fork (leaf 130) (leaf 4211027)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 673482905652448238364382052364)) (leaf 931005867666333555936184696888)) (.fork (leaf 53332555767837) (leaf 89619526868995))) (.fork (.fork (.fork (leaf 31339772813353) (leaf 4227381)) (leaf 1168690358751333830316596461656)) (.fork (leaf 822053845287203943693542785036) (leaf 95118829920301))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 44] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 28, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 101717107974297)) (leaf 4506061)) (.fork (leaf 4243837) (leaf 18143888220177))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 990414902064898750246649167888)) (leaf 30238650343447)) (.fork (leaf 4506031) (leaf 53188935)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 53286355050)) (leaf 53332555767885)) (.fork (leaf 70926889607261) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 118207768879239)) (leaf 4309293)) (.fork (leaf 35738356211759) (leaf 62129722662957))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 688339999733990172990103502854)) (leaf 4309253)) (.fork (leaf 141304358985951) (leaf 4391243))) (.fork (.fork (.fork (leaf 4571541) (leaf 140204310323383)) (leaf 74225826193411)) (.fork (leaf 4424129) (leaf 38521659407)))) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 53328528744465)) (leaf 123709622509769)) (.fork (leaf 66527500738601) (leaf 70925010083873))) (.fork (.fork (.fork (leaf 35738356211743) (leaf 33538661785629)) (leaf 1183547452611514839356069757022)) (.fork (leaf 55401045) (leaf 4424137))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 47830836387863)) (leaf 98)) (.fork (leaf 141304224751841) (leaf 693292364427729395758477246472))) (.fork (.fork (.fork (leaf 4243787) (leaf 35736342732825)) (leaf 4358453)) (.fork (leaf 70927023611969) (leaf 141304358985967)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 14844950634499)) (leaf 58384685)) (.fork (leaf 56187573) (leaf 39192829977))) (.fork (.fork (.fork (leaf 4506083) (leaf 1188490447982663666200514658400)) (leaf 4243739)) (.fork (leaf 4243763) (leaf 693292364427837482149534138376))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 4522495)) (leaf 58006419)) (.fork (leaf 1134023806189555049689116655690) (leaf 470356140827))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 4465183)) (leaf 136903762026697)) (.fork (leaf 101716973494325) (leaf 50467438656)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 70927023808609)) (leaf 96214716899343)) (.fork (leaf 29138736029701) (leaf 4456929))) (.fork (.fork (.fork (leaf 130307497500845) (leaf 55531042086981)) (leaf 990414902064898750246649135120)) (.fork (leaf 54303183) (leaf 1025081454921766890906921844766))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(monoC true 19 8 (by decide)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(incC true 26 52 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 140204578824415)) (leaf 457066963705)) (.fork (leaf 58384665) (leaf 5021748))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 56875785)) (leaf 4489675)) (.fork (leaf 631) (leaf 4555189)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 1257824460501553204927940493436)) (leaf 439079592649)) (.fork (leaf 44) (leaf 70922862583841))) (.fork (.fork (.fork (leaf 4407775) (leaf 34637770743847)) (leaf 732911280207620468745741565960)) (.fork (leaf 48933703852101) (leaf 131404458745903))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 139105067032699)) (leaf 35736342749201)) (.fork (leaf 44535388905489) (leaf 99513654485043))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 46173003905)) (leaf 671)) (.fork (leaf 101716972740661) (leaf 827006209981051255601953849358)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 42334217674757)) (leaf 122608365592731)) (.fork (leaf 96214716899371) (leaf 451160662759))) (.fork (.fork (.fork (leaf 70926889525313) (leaf 458677773053)) (leaf 136904835915977)) (.fork (leaf 72019286728707) (leaf 57596769))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨(endC h 11 true (by decide)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(monoC true 27 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025212121) (leaf 4506059)) (leaf 54876693)) (.fork (leaf 822053845287203943693542834188) (leaf 475322802985))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 4440501)) (leaf 4571537)) (.fork (leaf 100617059360903) (leaf 62127843418185)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 4243741)) (leaf 4260161)) (.fork (leaf 66526426865689) (leaf 112711552966797))) (.fork (.fork (.fork (leaf 4571585) (leaf 87421711769627)) (leaf 57269049)) (.fork (leaf 713101822022495500225963294736) (leaf 4465183))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 57072417)) (leaf 1143928535060736335292688089166)) (.fork (leaf 575) (leaf 42414448713))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 69827109511223)) (leaf 470758843163)) (.fork (leaf 4358501) (leaf 4243797)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 58219437)) (leaf 4399639)) (.fork (leaf 4374813) (leaf 817101480593356630685620125706))) (.fork (.fork (.fork (leaf 123709622493337) (leaf 56924943)) (leaf 1109271653573446052925511303232)) (.fork (leaf 1010224360840251973481320841240) (leaf 135805324288227))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 32, 80] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 926053502751125314043747418166)) (leaf 99509627953173)) (.fork (leaf 47834058006599) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 42817151055) (leaf 72018481422339)) (leaf 990414901474535384244131266576)) (.fork (leaf 18143888236565) (leaf 57252663)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 66524279136309)) (leaf 4325661)) (.fork (leaf 1079557465668652625655670014100) (leaf 131403384971311))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 4292941)) (leaf 24740957888517)) (.fork (leaf 139105067245805) (leaf 34638307647519))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 85222151577731)) (leaf 70926620958785)) (.fork (leaf 457201197817) (leaf 4374825))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 61027123585063)) (leaf 4473301)) (.fork (leaf 55073325) (leaf 4407707)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 4292891)) (leaf 140200686117039)) (.fork (leaf 31339638497305) (leaf 4571551))) (.fork (.fork (.fork (leaf 53017886822) (leaf 473711993635)) (leaf 136905641074869)) (.fork (leaf 139103053652125) (leaf 127008962797667))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 51, 43, 27, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 990405230067978467210733617168)) (leaf 70926889607285)) (.fork (leaf 1010214688548219814063071363096) (leaf 43085619283))) (.fork (.fork (.fork (leaf 4227393) (leaf 4473303)) (leaf 911196409186092209084383756336)) (.fork (leaf 655) (leaf 54628696190)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 70926084087889)) (leaf 51944013910)) (.fork (leaf 113809185431687) (leaf 70926084186217))) (.fork (.fork (.fork (leaf 4325685) (leaf 931005867666333557036501762104)) (leaf 4506063)) (.fork (leaf 4391241) (leaf 1005271996146404661023355322390))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 56154801)) (leaf 4587989)) (.fork (leaf 64328477483107) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 29139004465157)) (leaf 44535523156043)) (.fork (leaf 51132727140365) (leaf 69825498701903)))) (.fork (.fork (.fork (.fork (leaf 119310502125765) (leaf 649)) (leaf 653)) (.fork (leaf 58384693) (leaf 4243757))) (.fork (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 140204577906811)) (leaf 172)) (.fork (leaf 4301323) (leaf 673482904471784551806394269704))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [40, 48, 56, 64] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 91, 107, 11] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 6] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 123709085573325)) (leaf 4227353)) (.fork (leaf 54663675) (leaf 18144022437911))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 69826975031351)) (leaf 53942691)) (.fork (leaf 1158785629363652716749034520660) (leaf 1119166712108022117865006071876)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 443375084243)) (leaf 4407783)) (.fork (leaf 990414902064898750246514917392) (leaf 4571545))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 54843921)) (leaf 463241732871)) (.fork (leaf 37934560485379) (leaf 53328528793617))))) (.fork (.fork (.fork (.fork (.fork (leaf 4587997) (leaf 51133264076869)) (leaf 98416693764227)) (.fork (leaf 106115691372719) (leaf 53746059))) (.fork (.fork (.fork (leaf 4260137) (leaf 68726792429613)) (leaf 85218258313243)) (.fork (leaf 4211023) (leaf 43354087511)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 4358445)) (leaf 454248047345)) (.fork (leaf 44535523123217) (leaf 4456897))) (.fork (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 7129)) (leaf 96218744414255)) (.fork (leaf 4309265) (leaf 1084492905179650891422031331382))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 3 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 861672761804897222335639683100)) (leaf 52229017165851)) (.fork (leaf 42334217707533) (leaf 460288582399))) (.fork (.fork (.fork (leaf 4325665) (leaf 68727732084829)) (leaf 250)) (.fork (leaf 105015642808479) (leaf 1010224359954776731096469012504)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 1138976170440675999679115264076)) (leaf 4440557)) (.fork (leaf 4456839) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 58384741) (leaf 99517815234611)) (leaf 435857973953)) (.fork (leaf 100615985488007) (leaf 1143923699357457876775989264462))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 139103322218709)) (leaf 56171187)) (.fork (leaf 55528894341157) (leaf 70927023825007))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 643)) (leaf 31339772813337)) (.fork (leaf 58384761) (leaf 54893079)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 461630923525)) (leaf 114912858317001)) (.fork (leaf 57613155) (leaf 136904298930389))) (.fork (.fork (.fork (leaf 42682916941) (leaf 585)) (leaf 38655893521)) (.fork (leaf 4309361) (leaf 137997233135739))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(monoC true 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 55974555)) (leaf 29140078370853)) (.fork (leaf 4292909) (leaf 53002939))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 46734412161093)) (leaf 56892171)) (.fork (leaf 4407711) (leaf 767577834835439091427274178582)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 66528037642341)) (leaf 4530727)) (.fork (leaf 4522451) (leaf 114912858316945))) (.fork (.fork (.fork (leaf 62129856913489) (leaf 135805726941411)) (leaf 4407803)) (.fork (leaf 665) (leaf 119311039013063))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 4358523)) (leaf 57088803)) (.fork (leaf 4334095) (leaf 4473289))) (.fork (.fork (.fork (leaf 51809779796) (leaf 53331750412305)) (leaf 473980461859)) (.fork (leaf 56908557) (leaf 51132995575837)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 1178586625400023222798062420060)) (leaf 141304224555201)) (.fork (leaf 127007083520135) (leaf 58384765))) (.fork (.fork (.fork (leaf 44964896879) (leaf 657)) (leaf 43488321625)) (.fork (leaf 1119166712108040132263515553860) (leaf 4342045))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 466060649233)) (leaf 58384717)) (.fork (leaf 851768033450251791294590943256) (leaf 4235779))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 4505991)) (leaf 599)) (.fork (leaf 53332287348809) (leaf 476665144109)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 87421577420827)) (leaf 114912724066449)) (.fork (leaf 68727060930605) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 140200551833759)) (leaf 119311441764553)) (.fork (leaf 4538783) (leaf 945862961526514563876414799934))))) (.fork (.fork (.fork (.fork (.fork (leaf 65426780774423) (leaf 66526963769429)) (leaf 136905775440087)) (.fork (leaf 4530727) (leaf 4243789))) (.fork (.fork (.fork (leaf 56367819) (leaf 99509896421429)) (leaf 4358451)) (.fork (leaf 4506001) (leaf 124808731320451)))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 96211495673871)) (leaf 140204578889919)) (.fork (leaf 464449839883) (leaf 4342033))) (.fork (.fork (.fork (leaf 817101480593356629586108497930) (leaf 4276581)) (leaf 127008828055651)) (.fork (leaf 96217938911367) (leaf 4440541))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 48934106603545)) (leaf 4407703)) (.fork (leaf 136905775554777) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 475054334761) (leaf 4407755)) (leaf 4596271)) (.fork (leaf 95117218521101) (leaf 24740957921293)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 57990033)) (leaf 140202833862815)) (.fork (leaf 58384725) (leaf 133))) (.fork (.fork (.fork (leaf 43756789853) (leaf 141304224768237)) (leaf 54680061)) (.fork (leaf 70926889525345) (leaf 4342021))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 841863304062557166928214507588)) (leaf 965653078595662189055595044870)) (.fork (leaf 4489679) (leaf 4555265))) (.fork (.fork (.fork (leaf 4374829) (leaf 4366867)) (leaf 871577492225609516479488393296)) (.fork (leaf 583) (leaf 66528440148023)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 454113813233)) (leaf 822024830477183337389646970892)) (.fork (leaf 4235779) (leaf 4424081))) (.fork (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 85218258296859)) (leaf 44535120453701)) (.fork (leaf 114912858284177) (leaf 1138976170883411369896697168012))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 29 59 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 708149458509379421723259224078)) (leaf 46732801122309)) (.fork (leaf 4358513) (leaf 62128917192783))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 117110136348821)) (leaf 4555235)) (.fork (leaf 62127843385361) (leaf 4456911)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 119311307448473)) (leaf 46843117578)) (.fork (leaf 4374789) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 4292987) (leaf 1129071441495734758279226654792)) (leaf 122606218076311)) (.fork (leaf 123710025162959) (leaf 475188568873))))) (.fork (.fork (.fork (.fork (.fork (leaf 95119232770093) (leaf 4440477)) (leaf 443509318355)) (.fork (leaf 68725718556701) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 4440525)) (leaf 1138976170883411369896696709196)) (.fork (leaf 4555201) (leaf 226)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 53331750395921)) (leaf 58383297)) (.fork (leaf 4432411) (leaf 62129856700463))) (.fork (.fork (.fork (leaf 67626206978075) (leaf 62129722695761)) (leaf 56859399)) (.fork (leaf 68726792233005) (leaf 4391293))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 40] (by decide)) (by decide +kernel))⟩,(monoC true 23 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 441898509007)) (leaf 68725718556749)) (.fork (leaf 51407077454) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 58384737)) (leaf 42336097181701)) (.fork (leaf 76425118900227) (leaf 822053845287203942044074016780)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 1084509830141125496230477217846)) (leaf 136904298930377)) (.fork (leaf 99516339658901) (leaf 478410187567))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 66528305913909)) (leaf 55433817)) (.fork (leaf 1059748007188411278803332268172) (leaf 679))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 4588003)) (leaf 4588031)) (.fork (leaf 4276505) (leaf 4358465))) (.fork (.fork (.fork (leaf 42145980485) (leaf 4211031)) (leaf 34637770743823)) (.fork (leaf 46734143692805) (leaf 1134023806189564056888371396682)))) (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 136903762043093)) (leaf 461765157637)) (.fork (leaf 641) (leaf 4391245))) (.fork (.fork (.fork (leaf 4440533) (leaf 926053502972490749277473914966)) (leaf 827006209390692394298373619726)) (.fork (leaf 767577834835439090877182820374) (leaf 4292929))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 51, 43, 123] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 55531042054213)) (leaf 4440531)) (.fork (leaf 4473321) (leaf 55777923))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 53332287234073)) (leaf 18144022437905)) (.fork (leaf 136901614297269) (leaf 66527500509225)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 123709085556937)) (leaf 4358525)) (.fork (leaf 69823216672815) (leaf 4587979))) (.fork (.fork (.fork (leaf 40132468775) (leaf 123709085573321)) (leaf 54335955)) (.fork (leaf 69826572574767) (leaf 4456935))))) (.fork (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 57730333745221)) (leaf 4440573)) (.fork (leaf 99515801968661) (leaf 136903762043081))) (.fork (.fork (.fork (leaf 4587983) (leaf 464584073995)) (leaf 1129071441495734758279361364040)) (.fork (leaf 4342047) (leaf 134702322327605)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 4571575)) (leaf 55958169)) (.fork (leaf 123709085556881) (leaf 95119232573485))) (.fork (.fork (.fork (leaf 4374801) (leaf 4506065)) (leaf 1247920940039705221737177612408)) (.fork (leaf 58186665) (leaf 4522393))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 53331750363153)) (leaf 62129453998121)) (.fork (leaf 123709085573265) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 577)) (leaf 473443525411)) (.fork (leaf 52212482138) (leaf 4440469)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 62127843434573)) (leaf 639)) (.fork (leaf 4243795) (leaf 4227345))) (.fork (.fork (.fork (leaf 57729259987013) (leaf 836910939368709853920291733522)) (leaf 792339655980340863884071403552)) (.fork (leaf 48934106505241) (leaf 112706183602245))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 58384753)) (leaf 40669405231)) (.fork (leaf 113811198697607) (leaf 69827109511255))) (.fork (.fork (.fork (leaf 58384681) (leaf 1010224360840251973481320742936)) (leaf 56138415)) (.fork (leaf 99517816021045) (leaf 440556167885)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 4342039)) (leaf 4210999)) (.fork (leaf 124805644050563) (leaf 55530236715013))) (.fork (.fork (.fork (leaf 643768717489364360317315907589) (leaf 1262776220732490710621275799678)) (leaf 70927023808625)) (.fork (leaf 4424161) (leaf 66524816023605))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 28 56 7 (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 52] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 762606125262424593148619816980)) (leaf 1015176725534081272640691126410)) (.fork (leaf 1178595087991454503741959667804) (leaf 681))) (.fork (.fork (.fork (leaf 470893077275) (leaf 125908377215173)) (leaf 1153833264669796396540917596242)) (.fork (leaf 1188499817268455153417153937504) (leaf 5014111)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 1267728283084220674327277469824)) (leaf 45631544647683)) (.fork (leaf 4571549) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 89619258433539)) (leaf 4391281)) (.fork (leaf 635) (leaf 62127843434569))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 35736342749209)) (leaf 45501833335)) (.fork (leaf 136905641205941) (leaf 4440517))) (.fork (.fork (.fork (leaf 57285435) (leaf 140202699514015)) (leaf 53582199)) (.fork (leaf 140204713140347) (leaf 1247918824308831417896466317432)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 140200686117047)) (leaf 62128917192777)) (.fork (leaf 99509359501333) (leaf 51129237069837))) (.fork (.fork (.fork (leaf 53565813) (leaf 138003542139035)) (leaf 52228882915351)) (.fork (leaf 141304358772929) (leaf 4555259))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 43891023967)) (leaf 827006209981051255601953816590)) (.fork (leaf 4276503) (leaf 4227441))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 55040553)) (leaf 1109271653573455062324326301760)) (.fork (leaf 4227417) (leaf 53328528777233)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 118209782145159)) (leaf 4456961)) (.fork (leaf 117111747322053) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 633)) (leaf 4268551)) (.fork (leaf 4555253) (leaf 460154348287))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 124807791796355)) (leaf 105015105675311)) (.fork (leaf 96214716899367) (leaf 56711925))) (.fork (.fork (.fork (leaf 55450203) (leaf 58039191)) (leaf 4440493)) (.fork (leaf 4227429) (leaf 99513654517813)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 822053844696854088489839919116)) (leaf 4342043)) (.fork (leaf 53823291506) (leaf 1138976170883411369896294056012))) (.fork (.fork (.fork (leaf 141302345490653) (leaf 4587999)) (leaf 85221614641283)) (.fork (leaf 24740152582149) (leaf 56695539))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 4 (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(monoC true 29 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 1109252612881106658073752371264)) (leaf 4227413)) (.fork (leaf 123709622509781) (leaf 57731139051561))) (.fork (.fork (.fork (leaf 56679153) (leaf 4260209)) (leaf 123709890928845)) (.fork (leaf 70926621089897) (leaf 96210421866511)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 4538849)) (leaf 4522491)) (.fork (leaf 4325729) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 4538769) (leaf 54499815)) (leaf 56351433)) (.fork (leaf 123709622493385) (leaf 118210990497927))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 1163730740281207899548793618518)) (leaf 4555181)) (.fork (leaf 4440475) (leaf 141303956119745))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 18144022454287)) (leaf 89620063739907)) (.fork (leaf 4276533) (leaf 116008879808643)))) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 4342041)) (leaf 70927023743073)) (.fork (leaf 4325697) (leaf 732911281978507899821858521096))) (.fork (.fork (.fork (leaf 120407060602907) (leaf 4407779)) (leaf 55024167)) (.fork (leaf 4407759) (leaf 136904298930391))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 22 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(monoC true 20 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 70927023743041)) (leaf 645)) (.fork (leaf 130303739125805) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 1109271653573455062323789299776)) (leaf 131407143362735)) (.fork (leaf 437334549187) (leaf 69825364353055)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 4522453)) (leaf 4342049)) (.fork (leaf 140204578660475) (leaf 1188499817268455153417690808416))) (.fork (.fork (.fork (leaf 53926305) (leaf 1158785629363652716749034913876)) (leaf 4301323)) (.fork (leaf 458812007165) (leaf 48933972287513))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 95110776004621)) (leaf 911196408632676376074215096368)) (.fork (leaf 1242966761957119472988094644342) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 4325757) (leaf 69823216607263)) (leaf 53331750412365)) (.fork (leaf 4210975) (leaf 139104933028021)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 625)) (leaf 469282267927)) (.fork (leaf 4211071) (leaf 139105066262651))) (.fork (.fork (.fork (leaf 57729796874309) (leaf 106115288703129)) (leaf 55827081)) (.fork (leaf 940910596906454227163330347068) (leaf 68725987057749))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 52] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 51132727140421)) (leaf 48934106603603)) (.fork (leaf 105014032031895) (leaf 66528440164439))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 5021876)) (leaf 452368769771)) (.fork (leaf 58399683) (leaf 1242968575345848894931856703606)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 4211019)) (leaf 4588001)) (.fork (leaf 141304358969569) (leaf 442032743119))) (.fork (.fork (.fork (leaf 4391269) (leaf 56515293)) (leaf 1064700371882249584611865968782)) (.fork (leaf 68727329169461) (leaf 96210421899279))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 4243717)) (leaf 70926621139049)) (.fork (leaf 99509896388629) (leaf 713101823203226734181224775696))) (.fork (.fork (.fork (leaf 4325659) (leaf 57629541)) (leaf 67626341195803)) (.fork (leaf 55530505150469) (leaf 4473299)))) (.fork (.fork (.fork (.fork (leaf 4506095) (leaf 53332287348821)) (leaf 105015105904687)) (.fork (leaf 4456905) (leaf 139104127590573))) (.fork (.fork (.fork (leaf 703197093815532109814848192524) (leaf 47832447000599)) (leaf 57731139264581)) (.fork (leaf 139100905971885) (leaf 100615985504407))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 8, 32, 48, 80] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 1238016210762704572061983604852)) (leaf 1168690358493065901385463300184)) (.fork (leaf 4473237) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 4342101)) (leaf 55056939)) (.fork (leaf 4538777) (leaf 4587991)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 140202833862863)) (leaf 136904835801289)) (.fork (leaf 53332689936415) (leaf 140204578693311))) (.fork (.fork (.fork (leaf 450892194535) (leaf 4489631)) (leaf 41877512257)) (.fork (leaf 4424149) (leaf 96216999387271))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 53332690001999)) (leaf 57730333810761)) (.fork (leaf 4522423) (leaf 58384695))) (.fork (.fork (.fork (leaf 1178595087991454503742496931932) (leaf 693292363247137775041065943048)) (leaf 455590388467)) (.fork (leaf 935920755438411884356153589818) (leaf 59930430972003)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 128107668906181)) (leaf 1188499817268446144018875940960)) (.fork (leaf 122609976598687) (leaf 470624609051))) (.fork (.fork (.fork (leaf 135805190037703) (leaf 103916265447477)) (leaf 4522419)) (.fork (leaf 4571527) (leaf 54712833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100, 124, 76, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 126, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 451026428647)) (leaf 124808194449539)) (.fork (leaf 461496689413) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 4563499) (leaf 86322064891931)) (leaf 53332287332425)) (.fork (leaf 112711552868493) (leaf 55810695)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 58384671)) (leaf 131407277777123)) (.fork (leaf 443643552467) (leaf 44535388872717))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 4555255)) (leaf 62128917192781)) (.fork (leaf 86322065793051) (leaf 455858856691))))) (.fork (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 35738356146207)) (leaf 693292364427837485998026178568)) (.fork (leaf 48051224604) (leaf 18143888236557))) (.fork (.fork (.fork (leaf 476933612333) (leaf 47380054034)) (leaf 139104127393965)) (.fork (leaf 1223161534459014884902752075886) (leaf 123709890863261)))) (.fork (.fork (.fork (.fork (leaf 1208304440598833874761887842408) (leaf 30239724216359)) (leaf 4456927)) (.fork (leaf 130303739076653) (leaf 4227453))) (.fork (.fork (.fork (leaf 792339658304644129070137147440) (leaf 841863304062557166928214392852)) (leaf 4325717)) (.fork (leaf 141304358985975) (leaf 140200686117023))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(endC h 14 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124, 100, 84, 52] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d5e05d8b5696ab22845aa4c378132253261ac627057130ce3cd8466986315340e94c2f872600a2616c9d30d5130ae19e8816985313f40c54c2791fa174a612c2610e85308e20780b89843258c31e4c1f85b61f1260ec4870239306e1d380409833265c3364c17861a1fc260ac4c502b5304e467859e982308943884c0f87b201f2606c5330375302e4f186b498130d2c4124c07920e178a602c26d0ea9300e2828b4a980306445a54bff920a2d2a5fec5dd16952fee1338b4a97f31d3c5a54bf78d1608625fac68b0e052fce34583d297e32d2c1f785fc97df2d2c04a85fc95df2bbc5a54bed8a922d2a5f5c02516952fa64e78b4a97cf0cec5a54be5902a2d2a5f1c18916952f8614e8b4a97bf2d2c3bd8b4c97bb2d2c0728b4c97b72d2c2988b4c97b32d2c0dc8b4c97af2d2c1ba8b4c97ab2d2c0098b4c97a72d2c4ef8b4c97a32d2c3598b4c979f2d2c1a38b4c979b2d2c4108b4c97972d2c39885fc97931a2c03c4bc792562d2a5e2c60716952f0e14d8b4a97831b645a64bbf875e2d325dec04716992eee4cd8b4c977319c45a64bb786222d325dacb4d00560a3252cca5916992ece5a686ab05192ec64b28b4c975f18fc5a64bad85ba2d325d5c7c716992ea62448b4c974f047c5a64ba5913a2d325d1c56316992e860f28b4c973f0ea45a64b9d96961adc5a64b9b96960d345a64b99904e2d325cbcb4d0a122d2a5cacb4d04de2d2a5c9cb4d0eae2d2a5c8cb4b083a2d325c7cb4d01862d2a5c6cb4d12e62d2a5c5cb4d0c9a2d2a5c4cb4d05ce2d2a5c3cb4d09322d2a5c2cb4d13462d2a5c1cb4d04c60a325c0cb4d0e920a32524ca4916992dfe5a6827b16952df62158b4c96f7032c5a64b7992fa2d325bbc2f516992dd63ec8b4c96e71a2c0e34b7192c618f406a4b6f8c7613ec2a38725047e21f40a988131156103403b4b6d8f7e0a625b5c01116d30d8426c4b45968a154c16b4b658f222d3452c8b4e96cf225432b851316be15b420c8b67168a2c045ae830708520b5c1a9855308a609a40938b6496cf0b241cc82d696cb133c0ee4b5f90da2c045af4b6396062d864368b5f91b207725aecb4113862a0453f825102fe1a6c5a34b5b920e178c1414b598c862d5e0f38b55940e281454e8a9f095625fc309830f0e292d4e164839908312d462f88a2304fd2d3e114805c969724bc5a54b4d8c1a2d2e39383f09693102453e873c968f102458f873c968b255c5a1c8ed1683270c1974b3f8d3e148a59ec80d0a452cee2798522967306042914b3791e2148a59ac5c50a452cce12a852296631cd42914b2f87fe148a596c5590a452cae1ce8522965300d42914b279316148a592c2110a452c8e291828f03492c86291884d03492c7e291836703492c762bf85fc963707d42fe4b198dde17f258bc1df0ed52c5601f876a9627264c3b54b118cd21daa587c3090ed52c363f6876a961712fc3b54b0992521daa583c4410ed52c16364876a96071dac2f9843496031dac140843495ff1dac3ee843495fb148c0df80d895f7148c1bc80d895f3148c00b80d895ef148c4f380d895eb1dac3b9836495e71dac21f836495e31dac42b836495df25242fe4aed873617f2575c5fd00660a32574c5fd05fe0a32573c5fd0fca0a32572c5fd041e0a32571c5fd0df60a32570c5fd00d60a3256fc365013e1daa56ec365058e1daa56dc4cd01b12b660b280d895af16ac06c4ad5845e0362569c42701b12b4606c84a510912b3e06c88b310912b3606c858110912b2e06c81f710912b2606c83bf10912b1e06c805510912b1606c89ad10912b0e06c877706c92b0606c844306c92afe06c80e106c92af606c885d06c92aee35685fc95730cfc2fe4ab7903217f255ac3650a020362559c3650bae0362558c86506c92abe29c8364955b07041b24aab80320d92554c365025e0002553c3650aee0002552c3650dca0002551c365009e0002550c365134e000254fc3650cfa000254ec3650636000254dc10f03492a6601c81a4952f26440d24a958cc60692549c30503492a4603881a4951f248c0d24a8d852a0692545c77103492a2621e81a4950f06944fe8522950b0694367852295070d7c0d24a81834a0a142914a7f834a26142914a7d834a1f8c2914a7b87d60a3253cc08d051929de4a1828c94eb187c1464a7385660a32538c795051929be28c843494db065c21a4a6b922210d2534c5ef0869299e13e843494cb1d7c21a4a63886a16143b54a61834a04a44244a5f834a22944244a5d834a15bc4244a5b834a07ac4244a5993aa0a3252bc28d00de17f252ac6010519294e14682910bf9294614684390bf9293e14680db0bf92936146884f0bf9292e14680d10bf92926209828c948f179c4244a458eb22122521c423109129060628848947f25dc4244a3d8ca2212251dc6e7109128e64d48848946f19fc4244a35863a2122519c8490e420362518c84901160362517c849127e0362516c61d109128ae42480fb01b128a6424854301b1289e42489cb01b12896424881101b1288e42484f901b1288642484a70001287e42481390001287642488b50001286e146830b0bf928660ac828c942f23341464a158b3a0a32509c22305192846385828c941f0f5c1464a0d87060002505c01d00012826000855506c9281e00083cd06c92816000806906c9280e000891d06c9) (ReplayFast.packedGroup 6 0x304c2f64d7d8c120d726bdca8114fe30fa6bccc0f11a12d5e5ab827e96a3302c11e4d6b94c62e045c98d6a98732ecc08181fe96b32a840cc8ad1159611ac5ac8c3916a12d8e1dd844e9aaf2ecc40783bb0f0a07fc695cd2b07c52c0e55482991606046453f8a810e7e355c61f8b629aaf355c3524c8181c63202561cc2110a22b0a6bbca2f03dd35d63918bd7128d35ce53986a1112614f26b8cba7195535be4cc85a29adb05f453a822c9ad720e45c881af16e613b41554d6992b21bf452a4d67917212c416583fd04721f6c0ff805d148228dc5164d658b1e12c26b1c4b10b1e1f6a6b0ca550286165c37e4d5f8fae26ba6aec72510f9356e524820496872d0c16b4d5988fe2e4431a4b5f8b5a114c1a980c903f205cc15a80230b9e22643df873f05321a945af8d5788c6144c2db8657078130fe61f8b6196a63102682c847028e2e0c240820504ae113a581caa91606341414c835302321cfc35284630b6e0f0432b84290a260c1c57a8b609aab1c641e14d538abe08825a3ca63170226e40a1895910de1b145b98b9710712d7623a8a5b14be29fc5408b5d168e18b414580ad1776069a648cc910b75354660c89aa9a9f29cc1c580ec9a9b2bbc609883698872d7462182d698772bbc609890e9693018c5c9880496832c8c5908251168230ec5a44d4b980e046c3c187fc991b038c6464d49990621626a3c49306e52d3e52c8c13175611745a74d4588622f6448c4d4198262ecc6a04d438f6a180c0884d4190ce2ea42c34c85990a0fda634c36b18d22d6a69fc8cb0ee934f6128862c9a772bbc2f6813b106d34e645d8cf89a6f0bac4fb8b049a6b048467d4d3398121ef2698c17912a12d9e6098aef106d328e1b0884496db0c1c65481f902e60ad401185cf11322db439f8b6719452d4e58f840916a60b5a697ca05198134b61e18d2b8e320bda694c3890625349e65a87fa9a4b05dc6834d2388d630e42f84d2196d227c267ccc1315de134c2248cf895eb22542b68af5083132ae2168cab06b1347e39f81189a3b0e2405a4af596462bd268dcbc51156188257acaf514fa1cf416b8c3b1a330e6412882c89a2f2efc4ff4d1588ea0fec2e088091691344e60d81f29a231f444a34d0f8dbe08c2686c7250201342e16580071505342643685129a0f2bbc60988369a0b2c0c2298c8903b9340e61189fe9a03142c0d64cff89861dd2653c5b7194e0a6267ecc330e5d33ee2db8797043532c6658889499f3137c63685ec99ef21643bc851e99eb02b42048b410c5933ce3868be099e316dc23186a504ba01dc05889cd0e0a204c43e88e31936054c2ae8297084202f46724cef8aba0d8405e4ced96c6144a675c4750e7a33a640483fa99cf13ac12882c907320b5a66bc45319ae16b2669cc3f0b5a114c1a986570852144c183886d19a61c72672c49115d60492641c52f190532060cf8c80968b2d1400d4c478492311a654cca904f1322664484ce99c7194c1b08200968f13ac5a34ccd999a222a670c96f13ba0b5a66fc2990abe1c2266ec3610ab93276352849b1939336e058881310fa1c944d787d7121a07140438b2119a6102416b88950e3a1704024886d05c6144c41983450cae00f43d583c1015a16dc24d8463196d33661fb8389078d335e16b8895073232c266acc370ae1334e590840905ae22542e086df08ea27744b74cd190261032667c4db0f2d333639e8ccb90121cca664cc211585331e22385b903c533161b08652998711d45a3c3fb0b8220245a34cc198361bb265fc361127930fe61f82d6997b0afc3574cbb82a601dc26d825d08c61a9257acaf505ad32e626d8462996f1a9464e4cb584e625e2659c6df0e3932c620c856c98e331c448b4caf97e22232656c389056132ae0a0806111d12d366078b4c969725ec4d74b4d87b61c4c5a6812b169532a64f68b458552059c644cc89168a09a264dc0b11026326c43e4ca78232118c652c6a50e7d324e64985ba99471a941e08ca18b6e118a64fcb61106600f264ec25d00ed2d0e1cc8b430159326e2db88e308c6054c3528c9704ba0a5c03b4c998a161a0a64bc98f17be198264ac7630fbd324e030885902821de428f842c992310b40a08060991f0e240b44af5964210245a9c89516822d4c2b64ac395862bd457d81a8991b245c645c729019e162c4db4c89824e2252643c169190b0e241aa4c838bee32064c182030d220fd46234c7f848631f642c81b10ef220fa63dca85079d31e65078c07065628fe0ba8a3f048131de3948859136e038c2c58917019d31766098aef13f20dcc4ba82730aae002462e4c75953a12aa639c5670e8e09fa638c0e310b131be611829711562f140a64c6d86d604fc45b4c6b97660a943c883c498c7304c6314c69921206da633cab9163a112417d87ca98cb1eb44b54c6382ee20da630c1c310d625d437a84de98bf0e241fb4c5d906e13bc5764c5b92120daa62cc96b0f5a27e262bc50b0a5931561778c538f5a076a628c6f5116e25d4484886b06d6070c5eb85ec989f194c1b08010989b0dcc249800898970d844f84c4992d2159a5accb570a0611ac5508198988f311c441818f16b1311e5508198988b102416b8b4118870b241cc4c4198761cf261fc25105920e6420c856d112930f623a85c1081130ee4e1869a96832d040bf4b439686028261cc81b16b1)) (q (ReplayFast.packedGroup 6 0x23640ee4c89991207727a6c03d08a61b026c7c03d10da20ca67fcd8f19fd295638c859514a92dce38c845516e53d2e38c83e29e931c643f04b998b1e0ddc5cc4f478b1e03cc5b94f458b1e08227a1c58f13413d062c785f89e7f163c3404f3d8b1e096a79dc58f042d2c9609f87e716492c1609f852b160933ce09f8cf295db04fc23b8aec9e7304fc3254f37827e280279ac13f137d3cce09f85d09e63124c31c81169e5f124c0da8b049c0b124c4998e049e5b124c0774f2b892627ea794c49310593c9e249803a9e4b124c18a4f2389261052790c36105b2045a78fc36106e22c1278ec3610c22381278dc36104753c661b088289e2f0d843b74f15819a21845cc4f13819a052c52a4a2d819a1fe45164d77819a0bb46bb4f11819a0aac5b94f0f819a2602786c0cd0cb93c2e06681fa9507252c4298a829e13252c29a8b989e0f252c4618a5498f7252c25d8c7a9e0b252c1154f0392960512780c94b0cb53bfe4a582f89c7714a436e8e3a95a714a42888ad29dfb14a41ef8e049df714a447d4dc18712007c6e04ef98712164c5924ef78712120c08b4ef587120c4c71d4ef387121d745694ef187121e047024eef871213a2776c38903193bae1c480dc9dd30e244854ee7871212a2772c3890815373631982cf1b993746319834f1ba13b8e319823914593b8631980309dbf18cc4ad4edd8c660d0a76dc633115d3b6631983d09daf18cc3b24ed58c66131a769c59706d22a0a768c597002a2e62767c5970b6a28b2766c597042a31ea765c597115a35da764c59710de2dca763c59713c13b162cb876c9d87165c1434ec18b2e19ca75fc59702693af63b08411091935be3b0896916a931d64bf86591ade31d275dc7ad11822c9275cc7ad001e2c125f0c7ad125a2f8275bc7ad0aae2bb275ac7ad04ee2b4a759c7ad0fe53ac63d6843a9d5f1eb43334ead84b23732755c4011b993aa63f58c7a9d4f231463d4ea5829e31ea751c6ff18f53a863698c7a9d3f037c5414e9d83562a0a74dc1bd17313a664f28b989d2f0bf45cc4e9584262952749c4b514a93a464f48dd09d1f0dec6e84e8d917e3742745c1311aed3a2624e8d769d0f1f4c6bb4e858af235da741c5911aed3a0646e8a2c9cff05bc5164e7d89ae28b273dc78b16e539e60338b729cef116c6e04e7590ea3702739c149164939c61808b249cdf12dc5924e6d815e045a735c85b160939a61d98e3a9ccf267c71d4e6581023812731c2a31c0939860e2890c9b03204c0584c47936e311a6b5cc070ca61084008851c968f35ac5a34d39985a34e267ccc2d19f1336e66d8d889a23302c6884d439816350a61acc351b0128fe6038a3e9a2f30b44da4d1b9816346a611cc231a2d309661284789cbf308c0014e5d984e107a72dcc2d00bd396661683269caf30741604e55983a11b2729cc1d0f45394660e88849c9f302c4af4e4d984e09c2725cc2f08c13926603851c9c8f301c48a4e45980e17d2721cc071079390652b88b09c7f309c1194e3d984e05aa71dca310fe938e660387fc9c6f303c44d4e35981e1582719cc0b0f6938c661a84e49c5f308c25c4e2d97de070a715cc350ecd38a661187e89c4f308c0a64e2598460c0a711cc2d0d1d388661688009c3f302c1f64e1d9816024270dcc2d09bd386661689b49c2f309443b4e15984a03da709cc250395384660c83b89c1f30644d54e0d983207c2705cc1900a1382660586209c0f30642bd4e059412112a701cc351379380656f80be9bff303c0ae4dfd986a17ea6fdcc3501ad37e661385e49bef30b44e84df5981604426f9cc0b05a137c661681d09bdf30b42a54ded985a0e426f5cc23034d37a661a83289bcf30d434a4de59832023a6f1cc19128937865ce881e9bbf307420b4ddd986e229a6edcc2d0d4d376661680269baf301c1204dd594c620e26e9cc0711c93746518882a9b9f301c0ba4dcd950e1eca6e5cc1f1081372660e85da9b8f30743a64dc598321ba26e1cc070339370654389c69b5f2ecc6d74d2995ee30a44694d25946213045f483f302ee34943fa8d2906a935fe5778d7e9b7f2be461587449873304c61c4d7794b235da5aecc2316b9341e5f48d069a77304c69d4b6598262d9264bcc23192d351661a8d44957b302c6ba4bc9957a2f225b9cb8116e531ee5da8c7a969330d45a44d59981635626decc2310962e5c2924c6395de318a6ddcbe91a4936e66118a5b14be0d6c5be85249b6f2bbc5f48d7e9b6b054c471887c9b67124c2de4db1981617d4008837306c2124c26c8589128e2b5c4004daf9826017412285869b5b303c3e14dab981e12126c4cc8d0e12157c6c44c4b989621126d4c9f11b4f0d843a04da5871e09726d1c87f1a8136863bf8ce49b3f12f443e86f10e49367660e810498eb184c5028c749a631d8c3ef83c91a61366e0118d91856a2d060b98cd783f232a665480c906a6335c1648b4108a636442d64c83990621626ccc3530851323642c8c8d16b136366c686751129363649c8d8c9b2f1a146cac0931b27151c5b6c4fb1a9318ec6c5cd8b07aa35225afc1571b1f363c5af8d7b16d936466bd83069b1f2bd45af4d8d870217ac09b86850126151c27d863b1b12216464183a507a9362e1d28aa30531362655182989b0f172412987e11b0b292447f8ba10b19360e61a82889b032eec15684e49aff) (ReplayFast.packedGroup 6 0x415a837c4f7071621e47de506d8dd603b2835ca75089d419e2f09066a0d3106c5df8ea0a0cf2dd450c8e82a0bb26245918b2120b24172832cd191eb73d6c6225063997a288c800506199ea34f47adca7d188136364ec8d8d1d7a288c7ad505f943225c4741505d9eea41644c481031eee31045c98b91187a03047418a531d41416e43f8f74a0b3150419a9057988230f282aca750dd6113a829cc551c1941462758541066a330a827c00d1fd941366418cf71921412e08d8dd2a093146c73c50479f3227e47214b019cc22c0468750459c9e410e79e87daa08314dc4018e5aa07f2d4c2d6503d9af616b27ffcbf90c1e236c6578ffea0771be474987af1b9d30fe6588ce7108e295c61f872d022a2d8a81cc6291c8540de26e8f6aa06b04547f75033944e28a465e8b56a0632e6c5f48be5205a2d7c817c3951edd40b667f8cf6a0572b4477c50299542347c6918d6f158a24d45ab4b61901e07345b0502799a2357432b8b4b078236246508cb69c7f340c72f8e3f085e0c5c76b8a209c7f340c72f842f1c7d40965b48f88a04732f45ab4b6f8a6e22ec14b8e0d192e1edc6644cbb9a3e348c5628b5699af335c0d986c71975362e5b78d8aa043337c6a98aa1204231c464550219a3e283c8108fcb141e2e045d983e116f2408c37989b11e023b2c7ba8103021a3c1c5488a82a0472de41f08a0f17022ecc71c88f30f5e3dd417b8b7314da2952810cb57158a348c226887f02363dd417b8d551c71407e68e8dac9f9f320c7e7501d974e3dc280dcce1196540666ae8b6d0226334280bcd55202b3dc439b8e38a027355471c5011977e3f82807c4451bd940366da8cd0a0172bcc6725009975237d2803ce390e6e40165d38f70a0072aec7cc5001990631ca7ffc5211b053ff66508d811ea63fec7f68db49ff732846c08f53001a36d27fccf5b18e53fd66418ff49fef348c68f8a2316ad3fd65aa8d6f144632f26cbcd5f1b2e35746c08d889fe7224c7c94ff18bc231ea7f7cbc11f253fb650b8feb96fa39e27f4c75314320f927f3c09b1c8d3f961c58ea09a2b13ac68a4fe399123d327f0ce5f184610bc5104fdf98e2322a7eec98909d63c3c61e8d3d00422edc7544fdb8f6e385a7eccf0507613f5e6598fd59f5e33827e9cd7d17da32547e8caa1190628a45138fce9f67298452d8fb31ea53f3e6b78b55158a32f27e6ca6114b629d42654fcb94523f2c5138ac516ae2a8468f4fcb9542348a7e4caa319bd3f1e5e18e089f8b2a8c5508eb89f773eec6224fc3944e2d5c5148aa31542329465e859b19253f065148d6f197a2a8c6488ca51f6d3efe5408a7f1f7b34f467a8fbb963e31027d8cfb1197931d654f8c749f733d6c5aa4b0396063ede2cd8cf69f6b11a42608e4316d62d427d9c16314a6235a7d8cc83158a31ca7d7ca8114fe13ac6614fad945228ac63a8c49154232f26d8cc2d1b6131865178bef18c131466098aef18a135062d28c071a8234b43fe4fab9766304c1ca85869bab2e0c38c800b1ba93ea65c1858f13e637527d3cb850b1e1b8433c4de1827e0e5c6f04fa5970a033445486789f472e0c4a5836d1ba93e865c2894b0ae619e2716ca2f0a520a9c7164f9f970a18cc02586789f3b2e0c2cb86c51ba93e6e5c28597076a19e2657ca850f5a11ec6574e418f5a128c7204e018f5a1d447004f99945e1eb44358e2c9f2f2e0c0d78dd49f2b2e0c1ab8dd49f272e0c0d18dd49f232a140518cae9f1f2a143188cae9f1b177c7004f8b945e1e247164f89945e03c47164f87945e11447164d75981613046ba4c35976230d2699cabf1a653e16619824e9f07292437b4f81949226e2635cc1318d533065308cc09a2729846894f7f94b630a44114f7d94b630a41a44f7b9866276a7bccc2915ee168250ecc09143a21527bbcbb3182601727bacbb318260f127b9ca4913713dc6524858c9edf2ecc60981fe9edb2ecc60985869843308457d85269ed7304c57785169ed3304c577890e9ecf30440fe4f6598620dfa7b1cc2b15f217527b0cc2915ee089a60dcc2915ee057a579caf318362bf43ad4f5f95e6306c57e827494433084510898697932dfc1b0821f17913d765bf852902aa2f225facb7f0f5a1c1c5e44b7194422dc2578cc1515e22fd25f9cc1515e22fca5fbcc1515e22fda697ca611a5d2d7e42c81b116be18243664c8190b232040d84d7d90b22d7c6be4c9586b232541e484e0988f0d6462380cf0b1532f60cc8cbd0be1348e69181989a6334c40cc4c8383320afc1a04d1f833211ac2814d8d84fe1d842ec848c96ab09fc3b0874716a9332e16b8409015a1cf46658d8d0216141a6c6c7cd1b19346668c82d69a1b0b5c1a282e29b2b0c1c25e8d9512f6015a5a2c307007a2d142144d99860e114c6cc4b4b96960c1a6cbcd9705e60c1a667c1530436335c6674d939b2608fc0a94cb982a6335c65c4b419682188c10d4b6d843634345b64d9185321c146c8838f1a3d366e14c80771b3623e408c4d5385321dd46a98c82994b0a6465281189eb700bc2f84f59881202b42e087aa999b33342044ce9815a1cf467487aa9a7b34f40564ca99952160c25e4f578de212f26d2c70500ee36446d24f558e0a01dc6c589cd08193d4e38289cd016135266a483390e09334603b8cd11b15343e44a8d0f03b932ce65988949ea3225402480869e9f))) (q (q (ReplayFast.packedGroup 6 0x305467251878226091c70251858cd645528c1cb7d22d1460649881b31b2545fe5f482430cd635348becd2116a145ee50789311b262df41ad916916e626c48478e7ea2f3337c6a98a0f22f22a842268d2318e2322a8bcd00722c938065c28e0098c32aec3bf88bb18c145ae08982471de145b65328f729fbf3f7c8a5516798ee452a8bbcc4922eb3f7c68f517398ee348a8b2cc71188d45765be917186b639e28afccdf22be45c46388c8b22ba337c8b2917322ca337c89d91751b7627c45b48be91422362489e8b4b09822de48bb832d19022d446c28bc5028645a46c9517782ee36ec89e8b4b14222fa41aa86c31d62314c4f88b691b4e34945bc84c11a0245dc599832b22ce1bcc4d88eff1d92361460a835b1902364c8aa8bc517a2387c815816d0c1e45b28b3cb791422373c39b840722cd45de5bc84c1142244f45a591770de626c477f8ec91b0a0d6c6408d9322aa38d45e88b3920562c748b5517796f228441958dcf0e6e101c8b3517599be31c46235173a27a36ec4f88da716d205dc5f48c71142236245a584c116f22af45a88c471b162f3c8aa8c811b0a050c0d98ec8a2e32b148a59139191537b638b82e51bd945be5e281ed1c1145b66648e2ea2d7183c7c8516986b63b228b3cf8302861b1c76451378f8244da8b2ca111aa60f8466f900718e2311a803d00711e6029471c901d1aca01628b1c18519d545865cf8faaa2ab0cb46d65157880e3dca8adc1471cf23dcc60a8c2f1c1d401e5078ba71eda0bdc7a48d55200d3de6455879301fa2bcc4518ce5163a3de2738cb7d1ce1448671082e11c45453e161821d1b91457e66f913f22be31c4645915d19be31c489d8ab90c52362489e8b4b1b2e453c66f8c7122762ae43148d89227a2d2c17d8e472242311c0088d53174e2da46ba8b79142a1f440f690271b260d6c7648143080e3dca8a7cb79142a13048a08e43188e1b2c0db8c5b1b76354c8a7915b229e18a4721801116d231c46239141098228545bc913d1696455c17b8f4916e636141ad8c811b262f945e28fb4a2af2e9c50a8b791eda28e4613913d169639c46c98bc516a22f946408d8502861b1c764515ba04e362c8ad89891e02455c11482e51d0d455e6738ab90c52390c8ab86caa2b72e9c50a8a591eda3dbc1148d971b1e456c0a38ce71962455477889c11e9d457e562914b2272322a8aecd6f1542347a8adcba722ae339c7b986bd22454566673828b1a062eec5a151579b1e32c48aa8ef113823d3a8aacd8f05a63d3a8a9d005181a3d3c8a8c2d31de1453e3148e430d9634742608c11072a32045f2832d223e3ed2738c35b16e617fc5e08d02a16b18a455c82fb1c8e315c25790b51ce2386a8a6caa11f9d452e5ab8aa11a3d45267b691478daa3dba8a2c6371ee5450e5d38caaa28335d45b58e42a27f337c63a8c4918e2322c5508d1e98eb281c63a513d98ee3f2a89dc657078232846a48f531aba36245a58fcb1916337c638513999be31c2694c04317be2f146948f90a26f0b0c6e751358e6e373a7f6c00d1fd9318661687d117863182899ccfb22631f046e7512f89ea373a896c7b9225729e47c9512994f6106c1f2512785ca3a0a892cc53192d448e52481471d2607647b851218c5236ec6268e46a23f2f3c6d6511d97d236ec6908d1aa2373d14718511994f23fba88bcc991a3531a66348db6a22b3d242e45113929e3742888c637168d443e5da8e92a21b2eb42038f72a19b2f8c866510b975a3dc2884c0ab1ee5441e059870f0266377a882cbaf0e763dca881cedd0dd6371c6a7877d1a1544065b98e88a1ff13dc1c58d0aa1fb13dc1dd80eca1f73da487cc3e721ef134c68a50f59e0a1bca879cc01195d43c64dd8e52a1df3e6417750eda17636da875ca5b14c208b2874cb8f171a3a4a873cb8f020604346b48a911a15371e3e086eb1b8d43962458ef49aef35dc04b50e394323ddc7ba8b931722040c6bb8e851a16438653d8ea8a1bf1bcc4d88f011d962e447bb4ff18bc228645c98b911fe23a1a86ecba91ed9436e3fd8abca1b3310469e50d7853e1bac0598dc6998713ac0e6880f198543562758f771b5e073466150d3839a203c6854fbb9a320cd42a08fbaa1a32e9c6d750cf8efe2aec63050cd848635327adcd190c3616c47ad507d994241f46c050cb9a8e390a83ad07519c943265b48fc69c0f15d470350c797f232ba862cef506a9430e42f8f56a1832f1c6da50bf9c5a11f285ec6491d4142ee62d8f8aa173192453d89c9217142be8578d18a1732edc75050b794ea1784851cbb7214542d6314848b1c8e3884859cc57095d42c60f68db4a15f0abc11a8f5aa15b00dc6008f90a157424463e508194324202854cc4d1ed1429e5d390a5a00a02947b650a38d423a82850c847028e113c12b8f8298a3314470d509f978e03a46305095a12a3462738c4491ce142760bb8f68a137112467250999a0238b45eb8d7ea12f29c408a844ea12b0f9c2698f5aa1273db454cc8f31c712a5e54b8a991d1942466c28caaa11f046c71c508d818229cc750508b983e339262ccc591b85422627b838b20ad421e1668a54a10b2ea47bb50838d863daa840cb7b0ea63a0a83fc8ab1b6941f667d8471196d41ee5ba905e9b5336a471a507996ee41de50b9048a0eb191462f8e52a0e7319437a4cef99de325a838c80f039a) (ReplayFast.packedGroup 6 0x43340048d471c8536566408d8502863bfc76488f7182a393c6fa89ef184e36548dc86c7204d291e6a98935235a32041d1832d148e409c8e59169236224ec80488f71dfe3c0485251cf821a35a28e6cb75126a28548b082f70d8e2dca8e5c143095a42928d8ca151702289452c8ec71d963df4547917b9f363b42523cab90966370c36589f91dd245448b58c6515e6440458d8eb8a2032854451856b182a30a48804a45984e38328a8c9c122a146e655c84b30f6e391c5b8cc4f1c1945e666f8c711fc2311a5e6cce719613f8630a8a1517022dd452c8fe11b0a050c77f8ec90de638e43d78a6d1ad13f865d68615142a280c5ba8a23236e38e439b8f7111723bfc76c88f7238546de5ba8a230d0e016476c8f3d2385472666f8aa123922b145ab8d1f2272322a8e4d15f22ee47248db91651fbe1e7c5bb913b15762fbc6c4913d1696390c4fc8fe122762aec3cf8e43002233145bb8d89227a12cc5e68d2318e2322a7f0d0271fc22f2c58d8eb709de31c46458d23208645e43c78bd716e145e655d879f1c861b2c68e917920862f3c3c78b709fc344f4813879f16ee44ec55d8b4b1fc22f5c82389311b261e3c8218d2318e2322a7f0d13d204e44ec55d879f1c862ddc7f085c323721b2c008913d10ce21fc8228c09106a34dc78e84051b2946e66918c7119153f8689d8abb0f3e390c0088b77227a3f848dc838518222ea45a588671b46411409e82f70fb630245228a47106a3b747a48f3d1e3a36548028f731bea305c4b0825708be45ea8dccd2318e2322a8dbcd53227636248b2913d1fbe2aec3cf8e43036e316c8668c8116ee28145038d8511723b8c55d879f1c8606dc62d90cd1902361477f88f7175a44f45a589f9236a364c8d98d43236e12cc5d68abb0f3e390c0088cc513f244f45208a3d23722f5c5f18f99190223fc6c288b902863bfc76a8ed71d8a23dc6ff8d43171646c28dcca3d148212cc5d68abb0f3e390c0db8c5b00223314365913d1a7635341218c8111fe361445c81431dfe3b5476b8ec511ee37fc6a18b8b2362411c5ee8c5d163a3be28dbc78f204d472663a91c9236e354c5078b771b1214ec84786f31362016477f8ec91e7a2ddc8b28c15227a2eb48d98f731a86393c6408c2f10f6309c49290cd204e365400487b7237147266918c7119152dbe1db8b6ea38f42cc70c51c594ce3dca8e1cdf51c9e249450e51c19dfe23dc6fa51bb8dae46ec0f451bf975a29947b950139b0a3dc450e8737202616628decbad1ee621ec6a151bb89c62bca8dcccb51c2146de5078d411a4631c46454d41823621fc6a051b595762f1c4988f98a3672eb46c285151dfe23dc72751b1984e2d2c61489311b26202c6ca8a210f6e397c60a8e0ca35f219c28a9044a30312cc3db8dc31e3a00425b8d0471262364a821cba91b46410c6a1517b9bbe2db2822cba9208a3db25e6cba910ce368c17b87db1e923cf47b98e4f1bea30bc41a8c271c161edc6ca4fe195761e7c72186cb13f22fbc7f08abb0f3e390c3658d1d16ee2f348bc8d2318e2322a7f0ceb716362c74647879f1a6e3be44e081950b5d45e65d488671b4646b43ed8c811e7a0cb46d68c091c9d457e8af91ab1b7e45e45508cdf22763f845f48d89227a3f7c8bb8b4b17862aec63a879f22fe411c7219165190230a43bf83dd126200440db88ff1742364c5b48c5b1e722df45a88e091a9a36dc69d8c09184e30448d0902706b645ea7f0ccdf2276354c6c4913d1fbe45dc5a58bc3157631d43cf90471c86459461489310022364c5b48fe11fbe24c46c98b7d174e30a45028a07227a2dc45f28c81072a23fc6c288b902863bfc6b28ed51dc63b143ed91611ede1b5451e8dff169a2e2c8c08a0b1a061e9471f51819262364c5be91811cf52dc64988d9316fa30a48c08b70a34f469c72151ad974e36146b18faaa3572a848c851a99572468c8d3cd4717d200246a651a5987a008469e51a389662d6a865d0cb001146863278ddca33f22ac14b8d50a33b2bcc2b55199a3322af28cdc54523332ac47054fe196fa2e9c5028a071fbe44f45d9835b16e22f94640839511fe361445c81431aca3b5476b8ee31d8a3b243ed8d6722c228f46ff8b4d17162a4c7f08d0a96e32e9c5e18fc716a2309c604866b19020e5447f917b9b0a22e40a18ed51d8a37fc5c58d029b7f337c5509175a2ea35ba8bcd15f22f22a848c85179a2be2a8466f9179227628145f48d89153a44f47ef8b4b140e2f0c55d8a0f22ca36fc7ef9165141e2f0c89e8b4b17d245ec6388c8b1a46290c5208a3d16e2283c55d8bc31f3224c46c98b7d22d226c41958a3e96e305c43618d4d048632046c288ff174222e40a18eff1daa3b5c76f86f31bfe28fc5c491691d92364c5b8838d0b9630946ca816d132a387a8bdca0f1fbe2aec5028a07227a45ec7cc86c31a9a090c6408d8511723bfc77186f3211d36fe813917f1902361447f8ba11172050c77f8ed51dc61bcc8478a41147a28fc6ff8c1f17123b2460a91811f3238b40b886c30e5613fc35d826516a238246a68d3b19ca26545558ab10fa21e345798dbf1ca1465e5588e0ca32b19ac19691851e6639928c9ca111c72375c3d7880716f22e0452c8ec71d9645a46b48a911ef946465118cdf22e5463e55d83dd163a46365768f8aa317461c7968f250b5e38141698f64a313)) (q (ReplayFast.packedGroup 6 0x46f45a58a2914fe2a047e58cf7191632446558bad23b22f5c5f58be318fa361447f81471172050c77f8fd71daa3b8437988f71f6231d45078ec9182a475c46a8d8f1c763684819817707e61b1c8f151d794523ec463a8b771b0235741e08e4f1bea30244f78f5723ae47840bb8c2715022ddc5c08d811aba357c6508cb723c22b148008c75141e375c1f98ec91c72307c47987c10f5e33ec16f8acd1ef547661e08ca1194a166c67b8c911f9632ac5d68c8b237a2ddc6c08d5d1abe476480b817709ba115c3c68c7f1f8636145638abb028e22e40a18eff1f5a3f5c76e88f7141e23546c7877f23ba35746af88d51fae363c5308a5d1cc20f0445d91d31176309c8528d0d1ea1474e71989ef1eae13543db91d31b8e33ea8eeccb723ba45a43618db51afe2f1c2698b251f15405e1e08ca1194a166c67b8c9123b22eb45bb8d811a9a1b0c80b91dd158a400463a8a0f11aa3b7c37c81471cf23dc47b98737039e373a76fc3f31a9a0d545d68fcb1916296c52f8a5d16ee35746af83c11fae363c8098f57070e39c46da85371dbe35344f88da71a020d543618c0913de31f48aa91d517a22c748ef4edf9c66100c47b85c91dbe3bfc5b98c25030e3dca80bc3c1194232942cd8cf7192247645d68b771b0232dc80b8ac5200231d450788d523b6431447b85c91dfe2dcc5348f72a02f35343618bad07823284652859b19ee32445bb8d5d1f862b1c8da8fad1b6a283c46a9017148a17240d98b72a3cf34fc5d98ba923ce2b2c5688b5719ee32448008cbd18ea283c6a051e7969628a467b8c911f6231d42d28a0f23ce37d4727892523d238e447987af21ba0bdc5b98a6d14a947a634386f31db23c047d58a1ca1271be44c49092a3cf23dc2e48f011aaa424a805cacf024238ec29b900a9be3201c6eb8df11e16025a8f2c35b1b723086788806ca3c736046ae83c1194232dc8f183c1194232dc6c08d5d184e30847ab8c9b03921b0c7b483e709a6332a8f1ce3313de3d5c26a8c2183c215945664da195761dfc7cc8f871f123e2c2688f231e521dfc55d8ac91b421b5c5728b1b163a2bcc78f8b25048e270428784dd0b5d38ee60f880322653ec67d88c48959b2b348098e3b078e248438f8e191fb614dc61051e1984e2a045bb8b811aba357c6508fc3158e3eb45078dd71d9238e460f88f30f821ebc67d8f7b15761dfc1d58f990dea345a6e3c09d1b8d477e2698f90a3bb296c6508fc3158e46d47d68db5141e1e3c73851db941e051c73c8a691ee543161f98d4d13e2369c1aa86c31f96322c6c08d5d1abe3f5c6c790131eae326c7198c0913de31f48ea9155163a134c2248bd1195d404e0f085651de9326e6138c531d6236046ae83c11eae33244058db50a6e326a8eac3f307463bd42458ebaa02f283c0d98e78948b2aec6a689f11b4e1b0c7e58c8b1abe39847eb8d8f0efe22ec7cc8bcf1ea234348528c2709aa38cc7ab8c0913de455463e51d9975a3f2c6458b771b020f0465091d9148a05dc63f8fc31b0a361c56381431dfe37d47d686f323ad29166ae8a29170e3f5c5d68b7707822914562900118ea283c1f990171abe393c6fa8c09124a24ec7ab91d51b1d29165148b871fae2eb45bb8ca11f862b1c7d68a0f148a405c6fa51d99b0235746af8a29170e3f5c5d68fcb19162a045bb8b810782328465b91d9182205dc22b878d18fe3f0c6c288ff158e22e40a18eff1f5a3b5477086f311ee283c6eb8e4f1bea38e47648c1f13de309c3e087af1eae33ec3db91d31ef547665d68a2923b22b148008c75141e0fcc80b8a0f175a2ddc5018d5d0782393c6fa8c09124a3d5c8098eff0de638e43e08cfb05be43128eccbad150228a41e08ca11f862b1c7d68a0f202e283c5d68b771702280c6ae8d5f0782393c6fa8c27124a3d5c80988b902863bfc76a8ed91dc23b243798a1d1c72375c47f88f30f821ebc60f8cfb1ef61dfc5b383ab18da38628ebca0f1bae0e3476451d58aca4312522cabb1aba357c49d878f1b1e36d43bf8b67178e42ea8e9c77f0756345c65fccd91ca12e1e5d68b771702281c501820d028e393c6fa8f731b0a249450e88c70e023e848e28a691da2294473c50c5a18a2d9a80bc8f70b923bfc80b4f7b9b1e02245368f7b1ad22e1c6bc50a595762a0453f877f1a7231441f38ccca37b2ddc6c08d5d078232845658ad115f22bec5ac8b57191633dc6488cab197a40045d68c751b2a283c29d86f3136201648d98eff1d923cf463e8c7f237a350c7278be3196e309c4928c09214a3d5c65f8fdaa3a344f45a58c7716b142964f88d4c9b2b283c08d853b1c7145e6507908ea39312043c2515fa2be47245509178948f280c49a8ba916ea288c8048e4f124a1e3c49d8a1d23621c02822cba9208a393c05288f71dfe3dc28d5c6f9041a39e46eb838d1be945e666f8c711916347c624917918ea46ac54e83f3142a2dd4513913b188e2eb45238cdf18e2311c5d68c8b1a3e31248bc8c75142a46ac6c48a271b2e2dd489d8d95010642946c2814702863bfc6738ec911ee30548e8817715720fcc2598e470d9627e400881b7198a316c7b48cb123a630245588a451c65474e6328ee907e62a7477a9151193e04840eb900aa3a31b1c81350a5a2762ae41f98c81219a00246a38e429b2b31c46238bad07e628545ba8a272276365489d8ab907e6) (ReplayFast.packedGroup 6 0x36128b4cb4b1f9633dc8b4879f07823284652859b19ee32447e58a29180e2ddc6c08d5d182632ac5d6915307823284652859b19ee3f2c55c8cab175a304c577879f191628a46038b770966391c36589f9036e316c8668c7d1b0a3bfc47b848f0cde029c7198c0913de45447ab91810b860e146a68bd5202d454e65b91e10cde029c8a98d871b0a38cc0a381431dfe30244f78ec50c4a3d5c6dc8db51502296c52e8ab91b0235746af8e611ea234348ee8beb19d246d481981771eb22b1c52d8a5d183e21e46f74ac79c8e1b2c0db8ef518b60b7c61d907d158d33a66868ab913f21b0c7238c1f1bde30dc43c8f6909ba33a28eeca5b14ba2ae48ee91b5206605dc631800906aa351c77a8e470c82307c77c8def163a300461b860f195d47764fc86c31c8e35fc60f8ac6a2a70f046508ca50b363f2c55c879f191631f486680091a8e390a8b4cd3f175205848b483c1194232942cd8cf71f9636046ae8d5f184e454c1c3878f1eae36d46558ba90f3e2ae48ee83951b0a051c6b28fd70fb6363c7b782fb0a6e30dc8e98e46a3bb1e7c67b8c911f96322c55c8c7d23ba051c7eb8d8f05f6391c36589f9236a40cc1919012a2a7309c5d4879f1f960f046508ca50b3633dc52d8a5f15722ddc6c08cb70966391c65586cb13f2004466291530f6e46e47058c15052e30bc6da8f7302863b145e08e5ea2a70f046508cb7184e35ec6c08d5d1abe3d5c64d880b1b1e36d47eb8297028e38345589152a2d345a45d4879f1f960f046508ca50b3633dc55c8b771aba12cc7238cab0d9627e40088cc523aa1e7c55c84b31c8e004466289f918a61b2c7758fcb1916296c52f8d5d1abe429463e8d85028e050c7eb8ec51b1e2dbc26a8db5237230546de51d59eae47546c289ef1dfe23dc71951d598a63bac67b8c911f96322c6bd8d5d1abe31f48ea8ba917662ddc5c08a07208622e47a48f9f17823a6a821cba914b6297c7b99043051636f45378deaa08739847a88d0d185e39847ea8fd71a1e363c1698e0b05aa126c7ac51d59b6a46d45b790331b1e0e8c7eb814722a545a665b916917521e7c67b8c911f96322c55c8b771aba357c1e0814702863bfc6b28fd71d8a23dc3ed8d8f1b7238cc17d8db51812391c29b89f918ae46d4257903323aa31f41ca89ef1ede3d5c61b85651cb145a68ee8caa9ef7195c1e08ca1194a166c8af8d811aba47447bd8d3f22d2410c5d48bb316ee2e045038acb15a22d645ab8cf7192232f46d1887f05ee12b43ed91af1e923e9c76891c51955410e5a58fcb19ee410c67b8fcb14520e1c6558ba917662ddc5c08a07140646b48e590451f3628747688e91118d410e5668caaa2d3195c1e08ca1194a457c6c08d5d23a23dec69f8ba91766479c2cd8b771702281c89d8cb722d22b2c5688af715f22bec57e8b5719ee32448de9043197945a65a58fcb19ee322c65591ad239645a43cf8ab9235a411463e8c09124a0cb48c08f56a2d33e6c8048ed11d2223da8cecf6f1e1e3e5a8eac79f15720bec72389f918ca1b2c7748a9d0646475477a8b1d02424672852c79f065a3eb28e9d0b31c35477631b8f729f5b2ae444b91809eb313ac5408a7f19d22c7c7ac4ac7986e37ba8f0d1e1091d405e75b8b1b1d71475e1e08ca1194a166c67b8b5919561e7c5918b2115f22bdc6ae8d5f184e0e1c3c78d391eae36d46c791d91b0a051c68a901a9a732ae417d8d172166391a88ad1151a852e1e7848b4b145233dc6488fb09e132b2c64990009d233bfc8e24f7ba276479c32b83c1194232942cd915f1b023dec7e58cf71d220f046508ca50b3633dc7e58b771702281c6558bad1e12357451483c1194232942cd8cf71f9612cc3cf8ab91b8600446558b87175a06dc62d8cc513f21b2c6458b77184e34e45f18c7d1b0a3bfc47b8e4f181224948a88f571d721edc8eb4d39984e35746af8fd7150229fc6508c631f8646d46bf8d3b1b6a03d41568d8f0cee34e46654f099bea100c47b85c91dfe3dcc6c291c51f3e29a47848a5116e53a4665b8e910f3e32447e58a291aba357c1e083870f1e24ec7ab8db5202e2ae45e38931208d405e819817723c6363c7eb8b8719553a465668caa9ef744ec8f3865707823284652859b16ee457c6c08d5d16962b2c5688af715f22bf45ac8b5719ee324465e8f7b07823284652859b19ee2d6457e8afb15f22bdc5bb8d811aba309c8de83870f1e3d5c6da91d9236632aa7bdcf7b0f3e33dc6458ab91aba0f042598dc30d9627e462f8c650ad62c6c7e282d322a2394c6048cab19f635645d691b3016623dc79e8c7d1dfe225c7b88f57014a3a427bdd02719562ddc5d68d4311ee3bfc31b8f72959b2ddc5d68df511ee478677f86371ee5478e55c82fb20261b2c72351d78c0a3832748c07b1d2147665ac8c8b15f62be463e8c7f065a2f8c70b91d90d862d9a8eccafb15ee314c75c8075192d385e44b840507f2385c71a8f3307d146f6613879f157236046ae83c1194232dc2598dc319e21b2c4fc8011101632b46328cc51eae15ac3db8b1b1c2a382c5868fc4a3cf195c1e08ca1194a166c8f38cf722be36046ae8a2716962d645118c9115a232f46248c751fc232aa845cd5516e6375c60a908aa3cf195c1e08ca1194a166c5bb8b811406457c6c08d5d23a2479c32b83c1194232942cd8b7722be36046ae8d5f2276)))) (q (q (q (ReplayFast.packedGroup 6 0x166c67b8c911fa23f2c6138e731a7e45142649181229d45161e08ca1194a166c5078c271ce634fc67b8fcb200e32aa8ded1bd23ca36d40969145100e32ac7a891051e2e1be40a38dcf0e6e101c7c15145994232942cd8cf719223f4450791e51b6a07b46ae8d5f1b1e3f5c8a28b910d8e39e28a2cca1194a166c67b8fcb1956283c6508ca50b3633dc6488fd11aba357c8a28db503da363c8ab8fd6a37b283c52d8a5d07823284652859b1ce634fc8de8fcb19ee2e9c65551bda37a13246f851bd87823284652859b1ce634fc67b8c91229e3f2a8ecc3c1194232942cd8cf719223f446c08d5d1abe32dc8ec91bd1f960f046508ca50b3633dc6138e731a7e13248eb8c2707823284652859b19ee32447e58c8b150229fc6ae8d5f22a62fb45f28cab18fa0e546c281471aca3f5c3ed8d8f1ede22ec61b8c612066130455e87fb02e2326465a8eb118a612bc5b78e1b1c4236d42248565091634e466551539922454c6ae8d5f184e3f5c6c78d8720660fcc2608d110ff623848a88a631e5d46f68de8cf719223f4452d8a5f14ba35746af8e611ce61f44455864f1b6a2df45ae9017064245a45c98deb05163b142328def1ea221e47ac8d0ca2d3283c7e58d5d1abe39848b486f9028e373c39b8f71195545a67a88b7d14b6297c52e8d0d1eb22eec6f58ec508ca21e46f75017a036363a8decd3f099246f43e888ab0c9e363c6da8b7d16ba406a8decca1194a166c67b8c911f96322c5408a7f14b6297c6ae8d5f230246f45f68be5195631f41ca8d85028e050c6b28fd71d8a1f6c6c78f6f117630dc630903309822af43fd8171193232d47588c53095e2dbc70d8e211b6a11242458b7d202e37aa8decc911aba357c73091531fae363c6c3903307e6130468888e122a23f5468751d99aba357c8ec8c270fa222ac3278db5237a2df45078a5b14be2e4c6f5828b0bfe3f5c6aa8d8f0d2e375a8deca0f194235746af8e61237a3f5c6c78f5116fa283c52d8a5f1a1a3d645dd8deb0bfe355434b8dd6a3b33284652859b19ee283c7e58ca123b22fa48808fc315763f1c8648171063e0f748b48ebaa3b334fc8038caaa3c331d455c879f23c20f046508ca50b3633dc3cf8ab91f96322c6ae8d5f23b212cc6e186cb13f200446328eb316d22b1c61387d1115636d45be8db9234234fc8a18f791e3936e652d8a5f1b1e3f5c1458bc11bd547867218cb70d9600446558d1d16d22b1c61391e11572390c0db8c5b13f23f2c6458ca1234e36ec63f8fc31b0a46d40a18db51d8a36e28f0cd3f228647848e580451ef231f45f2866b16a22f3c5e19185064640ca8e5cfcb1916472c8d68ec518fa36e45f2866b20f9451e1ca91471f5541f66da8bc516a13c7663e8be51e393de68d686d51ac53c763e88b691dd22a74335832d22d62d4478e8bc31ef1358e1ca8d851ac63dba8d0c7d10f3e2ae42598dc3036e3ce462d8d4717d231a46dd8d3b1f862f0c7c383dd23412b1e7e58c8b0b36357c73083c1194235d47e18fc7157a2fa45f68be51812265469f8c7d1eae3d441ca8d8511fe051c45c8f171daa1d2c5a64f179eb23432882d1050e763bfc02986c71bc547965be91e4a29f32ac5078d5d1abe0f04650914522ae36d47eb8bc51b1e453c7048537157a2f644ca84c11f862aec7c48f1719ba33a66648e24a29f05c464c91b5095e40cc5308a5d1aba357c1e08d8f0a6e18dc7b988b91dfe359476e86f30fb638ec70d8e19186e04842b28f6f19f63d5c479914ea2af051c8ab51dd984e35741e083330a7e3d5c6da8995178a38728a2d1830286451280bcbbb199546067e58cf723af2e9c65551539766283c7e58147195645b48914d3989e23d5a6c3cabb0efe4322739cca117d244047e18abb1f8e432418f8b6907ba316c69d8e72a2d3316c69d5101898236ec6908abca1932f0c8648f88a37b32942cd8cf71f961be40a38e390e6e3dc46554f099e123dee652859aa3cf195c1e08ca1194a166c5bb915f1b0235748e88d5f2276479c7bd8a27142a33dc5a58af715f22bf45908b2316b2322c3cf91bd220228e449a80831a7e32ac5d691690f3e2ae45bb84b31b8627e40db8c6518b633948668c1518fa3b240a18d84a2d3409c7388db522d236146c381471c6634544f78ce11eae32cc6c782371a7145a63cf8ab918fa43340048d471c85440632b913b22be36046ae91d123ce3dec5138b4b237a0f046508ca50b3633dc5ac8afd15ee44048139169175a32aa8b4ca1516ee37d42e486c716e547662cd8fcb19ee32aa8d8cc49170e289c5118cf7169632445688cbca2031e7c50a8ab916ee12cc6e186cb13f231948808ce5163630547e28ec922a21ce46048d58a37b0f046508ca50b3633dc3cf8b5916462c8457e8afb15f22bdc6c08d5d1abe309c8de83870f1e24ec7ab8db5236224d469f91d91a7232ac6c78d85028e345480d51b18b362ddc8d88cf70f3e2d645918b2115f22bdc8ec8cab22d2361465981471a2a33828b4cd391b1d46c669f8ba9239a291c8d887389ef744ec8f3865707823284652859b22be36046ae91d11ef645a41e08ca1194a166c5bb8d8115962b4457b8af915f62bf45ac8b5719ee324465e886701d634fc8a98cab175a475c6a188f71dfe44328a9c79f19ee322c55c8b770782328465b91bd0966391c0db8c5b219a32ac63e8bad222a) (ReplayFast.packedGroup 6 0x41b25b0cd7b15ea2d2c6ae8d8122be35bc50c8a5919be31c46238bcd175a448c53d8b52a20735ec57a8b4b1aba360466f8bcd22063d646a98c71188e2e9c5b05103979a35ec57a8b4b1aba360466f8c7122be35bc8398c469e3f35ec57a8b4b1aba360478f9103179a464486181470cbe262466f8c711fbe322c55b8d230f3e390c8b28011036e2da462d90911aa621fc5d38f6f1eda32c451e914f17da2f9464088ff200e2d342378b42a2073c7c6bd8af5169635746c08bcd028e197c4c491912186337c6388fdf19162adc691879f1c8645940088b692206354c43f8ba71ede3db451e914f17da2f9464091e711fe401c5a6846f152643628accb79184e362c3278753001a456280bd15f19e2405c6b74f598982457c5f48dbb13e22da45a88bc51fda364a8b4d027134a0f2c7b1501796f2457c50c8d5d1b023fb473c90491b26409c68883e1223a354a688c6f914323442839cac519be31c4645914b143229645d68a75224533c637c8b791432185473c8d119d0620bc6eb514f97862d443358d851901440e5e1917f1b0a3202861c989028e3c7c6bd8af5169635746c091911b7e337c6388fdf19162adc691879f1b46354c7219165036e361462d90cd19013c7e5e68f1f1af62bd45a58d5d1b02337c8bb8c75218645928e4ca13049a28fa861cd7b15ea2d2c6ae8d812322337c6388c8b1a463f7c5e181470df245e46c2844d190245fc6a94f1f979a1be46bd8af5169635746c08dbf19be45dc6388c7519163654691513b97ca44ea848cbe91a75434e613864f1a062eec8304b61996234645e6898918822d8461c4d63839a2d8461e4aab95562d42519c931025a432289dc66b16a14786226904a958727e462986cb1dd638bc5618e26a3cf1ac4658515f9542457c6c08d5d23ce474432b83c1194247845ac8c8b194a166c67b913b17362fa45f28cab1a7e31f45198d851ac6434c45c4e379a2a211c84484e71c6d44be29e886914a644ba71bca710a79401e5d09006a19f2f0c8674d679766283c0a38ba7224629947b9500791fe356a89dd1e122be36046ae865707823284652859b19ee2d6464591e723a244ec8038d67028e38dc67b8b592122451271bcd3f19561e7c55c8d85200a31f4606866b1c861b2c4fc80111a3a3bc45b48b5117ba2f6c5e791851c6e13bc58b8eb716363c7a6b3cd5d0b361e7c55c8cf719222c8c5908af915ee2b4456591d11ace1e7c55c8cf716b228cc57e8af915ee195c1e091a71c8645143c68cab0d9627e40db8d8518be319462d8f0d1afe169c61b90c30ad6367452b8cfb0dd647226b3cd3f1ace390c0db8c571e7212bc69c91bd05f6396470c82e919a9359e3cf8b5919562ecc55c8a07140a28cc57e8af7174e359c5d38a331aba0bec8de87911eee34ac8614d679b8627e46328ce50ad6305452b8481168e3dcc45c90d31acd401e8f0915f1b0235745658ad10cae0f046508ca50b3646c467b8c9123a231d480391e116b2457c6c08d5d0cae0f046508ca50b3646c467b8c75195647848af865707823284652859b23ce44ec88181471b0a4512881d1031b0235745198a0f19ee32445038a050cae0f048a78d811aba283c57e8afb15ee195c1e08c19228a2e846c291d71172050c8998d11064246f43e88cf116fa39ca688ca0f1702281c5028a33147e373c77187af14b22de46b48a6d1d91453e8138ccb229e45146c28143230636d46888a0f15fa2be457b8b790e2e3b248de8c1503da33948398d169a2331e476750079a7e41d463a8a0f19ee2d648038caa9a7308a41529022a187195c1e08c1f0d2612cc67d90270dd6101c4345075889a0f8481151818f061c5c767514f95a22b2c6ae86570782307c71d8a3f229e46f2739c1b31d9144ce60f84e3226545165ac8c8b18fa31fc866917f13e22f3c6d39184a20736045658ad116b2322c5078cf71922195c1e08ca122061be40a391791c72375c6c28cbd183e31f45ab866b065a4512881ca0f140e28145198afd15f22bdc6c08657078232848818a0f1466332c71c8e730e6e050c31b8f82a20732dc88191811742361480a91d7117245e471c8ee3180a1f045bc8cfb1d92044c60a9074a3032d646458d5d18fa0cb43358c7f141e195c1e0910322a638e48c0832d0cd6283c57e8af71aba0f044d88f0b012e475c5c88ec9182a339413286451a023bec64c916b1ed6461467d8c37179e254c70e8c27134a430c6fb5181a37a1f448c0514596f245148a98cb6999726c48eb8b910d8e3b228a9cafd15f230143e08cfb02263bf40bd8e52a3af1bcc77f89b117023dc47b981d914ca29a47838b951d91440e5078a051466357432b83c1183e22ec2718dd7237a33ec34386f31db63c146899102a2af1e0c8a7c7172045479e5508657078232848f391e1194a2b2c568914e9ff303ac0418ff89e2f2ec4882cdf5124a393a8a7c59b19263fd28c0cbe918fa31fc86689f116d2369c70f8bcf2309451650786f9028e39e46eb8e39039e1cdc7c14e73941e281c502908f23263b3a8decb23164234548eccd5f1b1e33846595015828626c480a51e1a2be36046ae865707823284652859b2362479c8e8913b16960f046508ca50b3633dc6488fd11f96322c5148a271b0235748f083c1194232942cd8cf719223f447e58d811aba357c7308a0f23b246f41e08ca1194a)) (q (ReplayFast.packedGroup 6 0x34c70c90b320e947be83a90b31a2d397e0068e5ea3db1e7c6638ab71b02411c5e38db51ff6397a8f4cfcb191633dc6c091e9195547ae7d98f110db547a63cf8ab7219631f46c28143239636d45e3807f208d3c1e53d8f06a1b329d42df90d9059a03b2862c64921c129165d48bb322f61e44842517b85ee3d246c2917aa3672ddc3cf8d811aba0f046508bad159a46cc65b8c7d065a350472791051bea30247ab8a450f6e43126a0cb77142e17241b78b72948b309c4e28f57112e3f6a862cefd0e3d2b3649d8acca3b72ea47b84c2597be3e627cdd01b1b1d34be8ac8f9b1a5d477e7d48084a2ab29d42df84810a793b7e19a854119993a4653a85bf01d93e6e66f8fdf1b1244f45a5915f156e1e7c7218c0522c945d66c78cb319c233ac53a8cc3110e1bac61c8d2b01d940965e191b70efe4092602cbc30d9627e40088f9916d244ec6408d850286472c6c9807f1df13746059829f1ba138b63cf8dc29a5f36fc6978cdf22be45647169165222e3f7a716cd5310ce40a46388c8aa0eb1e7c7225117956e2ddc50b90cb190236140a1836f1d9134be8ac8cdf1fbe2ddc8af8a171a5e445c8b24d2f9aa6454c17b836f16e5454e6d18c771a4545ee5bb8b81140e0bdc2568f49238a45ea88bd117156e2ddc8d990cb1901445e6918c711915432e3cf90cb219945668ac91171b02357432b83c1194232942cd91b118ea467c5bc915f1432454c126851b1d923d1c4d8899d094244dc6eb8d2f147229d42655153944e36046ae8b4b1446195c1e08ca1194a166c67b8c9115fa2bec57c8af723a2348c5bc915f143228bc65b915320ea1c5c69f91bd17d205f43e88e2d136244c46e78cfb180a044c4dd8e5319b238628a9c65707823284652859b19ee322c8af8cab0cae0f046508cb71b0235748e88a271696166c50c91530cae0f045138d811aba2d2c57d8af7143205f46eb86f313623bfc8e58d8522ea31f28a9cd3f174e46b463e866b065a41f46eb8e39183e454a88bd19122b138b68e58e2d1b6a445c23e50458226394a716d1cb1d9236d460a88ab192d41f65bc8a19144e26c483e85e11d95467e8af8a231aba195c1e08ca1194a166c8d88c7519ee32445178ff51a4646e465551b78fa22af28cacbe5232946e65bc8b811432296430a8bad23722eb450186f3236e3bfc6c251b99c721cdc3d78f7116c32d848d7cec9028545668ac8d811aba195c1e08ca1194a166c8d88c75235e195c1e08ca1194a166c67b8fcb22be46e485f8caaa37328a46c08d5d0cae0f046508ca50b3633dc6488cbd1f8646e46b78fcb23a2457c8cf8cab0782328465b8bc31b023f2c6458a6114b6166c50b913119f638b40898bc31f96322c50b83c117d245fc1238c7d174223fc6c288b902863b548e58db51a361fec18f8c5b1a9a30441c28e05181237fc5c4836f1d9138b669f8e2d06de410c1d88eff1b0a407463e8c0d14dd46be8ac8d811aba195c1e08ca1194a166c8af8b4b15962d5c67b8c91197a46bc6c08d5d0cae0f046508ca50b3646c463a915f142e41146c08d5d0cae0f046508ca50b3646c463a8b4b19ee2d646458afb15ee457c8e88cab1362472c3798eff0b3634b46c28d3f18fa42fc8ba504582fa28fa8d7cd811aba2d2c5658b570b3633dc6488cbd1fea36046ae859b236231d45bb8a171b2a26c41b78ec8a3cb47946da4a6f97ca19ac693504394ea1c6a852ca171e8e267453c871a9c5b285c8988cfb02262f0c52d8a5f157644cc1b78e5f1b6a22ac14b89311c1a38b42124e5f942e2df45b985ff1782397a8cfcd811aba195c1e08ca1194a166c65b8cf71f96457c8e88cab23ab26c476086f31dfe2f0c2cd8fcb1916298452d8a171b0a472c63e8db517ca19ac4558e1d0ff632d48ea8d3f174e3dcc6178a7906de1c6c2658c1f233d47565e1917ea373195c1e08ca1194a166c67b8fcb14c2296c8af8cab16ee285c1b78ec91e8e050c4ce91bf198e1c6a8e9cd8523853eae19a85411a1545d63358be91b0236d45e28ca1196e22ac70e8171063e314c7998e2517a231fc8c25159a2b245d466f8d8918ea457c8d08d531e3a459283ec6870de63c046d78d0aa17f146c50b8a79222131be55d8bc3126242fc63751cb942e00345be8ec89e3b34b46918c711915349e8b588e116a144c60839130a343459489e8b4b142e468480c90270a36349c8e48d2318e2322a8d0cfdf178644f46dc917f1901349e37989b11dfe3b245c886371ee540667ef8be9178644f450b8a07140a30648bf8c81174223fc6c288b91dfe3b5477186f30f3a28f451f8dff183e041c5c490191cf630540068d931b16346c6938e0c9b73281c5028d8511723bfc77186f322f143665d98a17170229d43c88d69095a3dd28a7c7d11b0d430e22691789ac721fc5a9c44d1ed934b65d3887f089a3db46969178a2b3337c8bb517599be45d48818c7522b2322c66f8c70a2b3457c80b8d229c5f389c71785b31991479e66f8c7096c3375c71c83510e6e3a546b28f70a02f285c5bb8d9513620dbc764510399be45da78fcf471d2935ee6bd8af5169635746c08f1f158a337c6388c8b1a3e452c6249103179a405c63a8b6122be28645e68cb10982211c8f3805b163e0fcc5bc8d7b15ea2d2c6ae8d812092409c8ac8d7522021fec4708d531a8e3bd47228967183e2db45a98a7b1ac6) (ReplayFast.packedGroup 6 0x46f66da8bc5115646f45e291a0a37b34fc5d38d391f3646f43fd8d4720ea307c53a8d04a37b44ec68d8abd18fa2fb4604899511fe0e548308b4d0e963d5a853ccb7214e3f0c5a58b5919ee42fc65550a78a3636042cd8a170866051c32b83c115962f0c5a58a5b14c23f2c67b8c8b195641245c88b7d1b0a36d463e913b02e246d48b6871a9c7f0a2c605865f181226546ff8b4d1eae2e2c3a58e3f11de340a8d9cc990e3d47668d991d89ffb34bc32b83c119423f0c5a58b59191632948ac915f198e474466f8ffd210d46865f48d1b02e20c7c6298c5b1e7246846ee8db6a33339140088b69198a46625fdcddd17f638aa7fec59b1312051c7fe8d85178a31f48bf90a71a7d3b7e2cd814715962adc5e18b4b1c863f2c0088cf719162da4655913b1b0a31f2649cb57192632f28e4c65707823284652859b1a5e46c463a91d119be457c50b908708661be466391c922be195c1e08ca1194a166c69791b118ea45648e88cdf210e331c6c08a17028e1be432b83c119423b7c50b81470df2195c1e08acb17862d2c7e58cf7191632ac6c2913118fa46f467d4edf9f862d2c5ac8c8b19ee32ac6c291311ffa31f467d8bc52379472665b824d0a3647247d98e7916962de45658b5719ee324465e51bd97ca19ac1968d269cc731f464551599a5e474432b83c11942421c8cf91590cae0f046508d2f23a2337c8af9087159632942cd8cf719223fd483c8cb716b2322c57d8af7233e285c6638e63195545665a58fcb1f863f04602c657078232848af8ab7194a166c67b8a17028e462c69f8cab17522ecc0a3916d2245462e6458cf7219632ac6c28c7ca0db29d483651a18aea2ff47124e638f3e2ddc2cd8cf7192226240a3820d07822eb46c2910b1cf23ff463e8c0d182a398c8d0879f18fe433486580090d862b8c6298c97184e462c6048e32a34334fc49a8da32045398e7278df5220a30246138f57192e1edc6298e62a33f474466f8d810cae0f046508ca50b3646c437c8c75233e468432b83c11942457c50b8acb16963f045bb836f1cf146865ab8cf719223fd46ca8cbc9a5f35746c0915f19be46447ef8d2f1b7e468455b8d890f3e390c6029164a2a73b3c2b44a6f942e0dbc73c517390fe45ca8d0cd5d1b0246448818c7519be3f7c6978dbf227a457c84386f92342354c53790272392348c6388c8a94df051c37c8bc322ca285c8028d85226230346408a6f16d946866ae8d811b124682697cd5d1b02440c66f90871a5e31d44c491532322337c8af8fdf222e45928a9d1531aa534be6ae8d8119be1be46ca8d2318e2322a843d0871a5e195c1e08ca1194a457c8ac9191144e36046ae8b4b15f22bdc5118d230b3633dc8de91f1204e42fc65551bd944e36046ae8b4b1b2e39847a88d0d1642166c67b8c911446348c6458c7116f228bc50b91bd12e23b7c6c08d5d169646f457e8af919ee195c1e08be9228a32ac5f4879f198e360450b8ca123de32dc8d990750d9600440db8c5f16d2316c68d8db71a9a3fec61b878d1b3a33ec2a78fd89dbf34fc69c8edf1d9612b487151ef942e146c8f450879a5e195c1e08ca1194a166c5178a231a464564843919119ee32447fa8657078232848af8a271b2e2d2c652859b19ee39847a88d0d16422be457b91d116f2288c52c91ef01063a228f7d1bd23de195c1e08cf7191632ac6638a17194242fc65b80d320ea06dc62b8c5b095e433468b8c7d076e3fec8f451ef9a7e24d48f78caaa10f34bc6ae8d8123213a268af8a2716f2296450b8b8112e23a248438e849e77359479e8f3b14062eb48e94eb797aa3ada8f7cba9142e2e045018d4122f646b48828e4f1b5e437450e8ccd021a166453d8a54a10f3d2c53a85bf21fe421c0764e6b8c9e298c55e8e6b156217347054d2fa2b234bc6c08d5d0cae0f046508ca523de357c730915f21b229fc5408fc31ea234346668bc3156e3f2c645859b19ee360450b83c1198e1e7c72190471956004403f8b691b6a3fec89d8b7d23d231f286cd1ef1a5e360432b83c1194232948af915921b235745a5859b19ee2d6457c8af723e2409c85f8caaa1b334bc6c08d5d16962b2c5ab865707823284652859b19ee324465e8d5f1cc23d446868b2123a2457c8de90d91a5e36046ae8b4b0cae0f046508ca50b3633dc5ac8cab22b234bc6c08d5d169646f432b83c1194232942cd91ef22be2fa46c08d5d16962bf457c8657228a29143cf8cc717d2360450b83c1236641d43658011036e317c5b48c5b1a3636dc6a68db51ff630dc3c684951b3a33ec2a78fd8948b42fc81350d99a7e34e476f905b05ee3d2c43f90d8a3e31f448f84fd994ea1bac1f28fd901d947a68d78d84a367307c1e58cfb14ea1bac7d78481200d3ebe45c8f0d21fe169c07651ef9a5e36046ae865707823284652859b22b247bc6978d811aba195c1e08ca11abe39848ac915f14be296c53f8a811f5e3f0c7e08f511a1a33348d98657078232846528d811aba47448af859b23d234fc32b83c1194232942cd8cf71f9632ac0b08a44a3673e6c15091eca3df2d2c5658b5719ee324465e8ff50cae0f04650915f1b0235745a58b59194a166c67b8af915ee47bc32b83c11942457c652859b0cae36046ae8b4b16b233dc6458afb15f232ac07591b2a3df46f46558b77175a42fc6a08cb71a86034c61391eea3e3))) (q (q (ReplayFast.packedGroup 6 0x308469f8cab1cbe35ec6da8a0d115635d43fd88e11a8e454483a8c1f1f6610cc7ea8d0e9af7130466383f31f96322c5308a5b1b0235746af8ba7214a3fec4558d7522821fec4708ae31a8e3c94796915120ea034c1e58d7b1eca3de463e8323065a16ba567ccb7217e32aa8bec1771a0e2fa48be50f187822ddc6638a6114b636046ae8d5f14622eb46a090f1176642948bd8c151ff6476c6bd80d3076e41d436589f900223bac6298cc51c1a1edc6648c9710c640aa878cd41175a0f042cd8fcb16ee0fcc6458a271b0235746af8a311a7e05dc8788d41175a2ddc66383f31b022b3c82180a71c6630248f58c1f0a9e41d467d86cb02263ba462f916b10e23d7c72a51eb96ee285c650836f23d5410e5bb8cc714c2296c50b8a311e7626741b79042a1e3327c06990750d9606dc8098c5b1eae43348828c7d0cde33346c251db975a2ddc50181611ef244147278f6d143a02948ed88c6999b3d240914d0d942e26c41b78ec89acf45646b38b6c9ea323ac875c4c91bad30866dd89f116d22fa42608a17223a44045a88db5184e2dfc0068c20993f285c8cc8fd506de39e26b3c65707823284652859b15a236046ae8b4b19ee32447e591d122be359c8af865707823284652859b15a236046ae8b4b19ee3f2c6558ca1193e331c67b8c91144e296c52f8d81142e28c48758177198e0fcc5408a7f1b0235746af8e6114622b3c7a88b77142e0dbc73c4f519fae3d446868ccd16c2363c2698f6900123ca46d98f5f237e33ec089812121e143ae8a69101223a43aa64fd0bf196d359e69f8cab144e28c46508c0f229a3d642608d81198e0fcc6ae8d5f142e32848138a0d1a0a45b48db88e122a2359c7308fd51a1d372608387c122623724839cedd0d0d3d6685f8cb69a0b23ac2648fb31bae3c2c36d516d974e2ecc8cc8fd5028e45b4891502794b6331c530836f214935ee8cc8a6f1fa9303e5d98b770b4a407479d8058a1d7309c6da8ffb16fa30866108dbca37f285c08391310de626c477f8ec1237e43aa5b0cb77142e23544758f3b00b2375a8edceff23b52db65b68b6122b2337c6078c711916347c5bc913d1b2e457c50b8a311af6311c82490271a0a337c8e8915f1eb241cc6b74d059aa62e9c8688e871ade13048f784c1174e11a468290750d96454464f51ef81a646dc5b590749a0b307c53a8d0496db2d848ac8cdf181e31c46458d1f1af6311c2348cdf227a365c8e88a3122be2db45bc913d02ee2b0c6b784c117d236ec6929101001227c41aa8d4716d2369c776907516a222045e79185190247bc8b44b6d9aa62e9c8688d6f09823a1c85f902716da41d4365801122a22da48db8f4f1b1d2db606983cb22ea2db2743cb79142e08a44b88e871d0a3c047d58f76a1a32e9c5bc8a59142e24d48bd8f3b21a23db474580a50bc2442c68588b8958705dc6638b7908d2474489e8a17158a2b0c5bc8d5d142e46bc53a8c1f07962db43759145010a120422751af99a2146c8d7910c958741d436589f9036e3bac6298eb318b643346a68c3b19022f5c5ec91ef23d2409c60a800d1b262b0c5948f61076e404c6648e28a33332cc6c7514596f2285c1b78f46981f456466f8ac5229631c46454db1980e034c3e88db0a37b31dc68f4ffd96ee39e25b0d159227e337c8af8b6114b22de463891b923e2354c1f0907d203a311a5b0d15919be2b148a58c711915407650b8e390f5e1cdc5c08ba716c2407283ed07d174e311a8f8c4c118e22de48e8915f17d236ec0bb8c4713e22da46d38d8b028636146409185179e45fa6c5ca1723963b246c9851b178a362c70f51b999be31c46458d1f22be35bc8dc8c469f87347c8a586151add3b7e53d8a8d07c9472653c8e92a14f26346ad50878a7e340a729c113048e138c7294c6fa36a05c46378bd91a3534be6049150a2b34564697865707823284652859b23a2337c8af9087214e4564697865707823284652859b2392474466f8d811abe457c843865f0f3e3b7c7e18b4b15ee2be457d8b2116b247c46458cf7192232ac7fe91bd1ffa34bc32b83c119423f0c5a58b5919164724652859b22b22bdc57c91f11642474466f8d8122be421c6bd800d181e2df40068b4b16b2322c57b8af923e22c843cf8cc723a2357c2cd8a3d148245145be800d1696306450b828b0cbe195c5d088ff1bfe2d345c59199184e26946818f57092a106c481874b1882336a8ccc147200e30bc5a58af715f247c48cc8c3316962c8457d87690866195c1e08c1f079644a467d91d9187a310448191071eae305c4ca8e1323662af28ecc657078247628a2cc7d0cd64514520828b13122e9c1528f6f1f36363c869879f11c245447a750d3957a193c86990610836061482b514597ca451469f4c0f9926296451c8c0f05162df41e08ca1194a166c67b8c911f861e7c60c8d5f174e34e47cd8d8f21a638fc3cf866b157a23848a88f4e9c7f31f447f83951c7e2af447091511e9d303e69f8be922be00341458b7d16962bdc57c91f116422bec60c91d119be360432b83c1194232942cd865f028e45146078ba111fe401c6178f351702285c5a58b210cae0f04608810d057635347498c41001229ec6a38c3d23b241d279ace3f1e6a309c4d28d031eae2e2c6bc80731bfd3cd63cf8abd063e238462d8f351e6e3ce465691511b6e3f6c69b8cfd17f5) (ReplayFast.packedGroup 6 0x341e8bb8d230a7631d28cfcc71191545665509158943328645bc904897b72f6c5a8506994f641a28b1ca7b15123e728d2c4eb234a34f458f9162970f122c7334c9395720bec7234a099572468a817cb9f205d35b65098d6ca2bf2eac6d78f770042342a889c60b2225344650b8b7907c234425a5c4491cb1479e6368e589a23344473c4c87990e16ba8acc657078232848ac8b2323ce2d2c652859b19ee3f2c655915f22b2282459191e71696195c1e08ca1194a166c67b8c911926289c5c3919f18ea341c8e88cdf1b02357c52d8a5f163e397c6da8f6108d2298452d8a2b14522ddc8d690bf02c232dc64f848b01a60edc8e390a500b6305472286cb00223bd466291969ec33f447b090bf196d3d865e284c108d22b144558d750ff605c418f88e11a8e314c7598e4922a247bc5828f61124e300c7134e49957212cc72451c7957214dc8e38e489a0f479c8ac8657078232845918b4b194a166c67b8fcb1956479c8ac8657078232845918b4b194a166c8e88d3f19261ffc67b8c9119be36048af8a1714b6297c68391e722b2195c1e08ca116462d2c5138ca50b362e1c8cf8c7523a234fc64987ff08d23f2c6458a2922be35045b68bad16ee30241d18e4f1c6631f40538d85199a19ba5b6cb6d183e391436581b71dea316c5998c3a96db2ddc1b78b6c9a0f3f442608be91a0e27c45b48d7516a230846138bc523ca32da8cfcc9322b22c8c8f38b4b0cae0f046508ca50b3633dc64891d119be457c7e58d5f233e303c32b83c122be45648f38d5f23a22c8c5a58ca1194a337c2cd8cf71922324c8cf8d81142e3f2c5308a5b14be29746558dc91b02285c5308a2914ba32845bb8b61217e46fc64f8cb719f6305c4dd8c849b933f446928c210c82259c65b8f5719f608746e44c0f9a7e32ac5148ca1181e3f447ac84c11b02296c52f8e5f1b6a016c1f98a171942409c4558a0d157a341447090e522d9467e663915ea28f2e7c8a34c93a3ce195c1e08ca122b22c8c5a58ca50b3628a45138c93233e474466f8d8122be30147e08bc3156e166c67b8a171f96322c52d8a5f1abe0f043cf8e43195600440db8b6918b644ec563909118fa34fc5d08f791cbe42c48b651ad97522ecc5bb8b811a8246b47279105143a231c76c8eff1f42471474c4c05a2b22c8c8f38b4b1abe474432b83c1194232942cd8cf71f9630147ea915f19be32ac7e5859b156e360450b8a5b1452297c8f6879f1c8606dc62d84dd23163da47868c3707ce169c8aa9198a3db34fc8f68e5f23b636d4074916ca3b72ea45d98d4122f6476a8cfd15f22b2479c32b83c119422c8c5a58ca523a2337c2cd8a29144e324c5c38c75233e3f046c78cf71f96357c6558d8119423d6452d8a5f1cbe36d450b8a6114ba475460b88ab22623d4467d916d113e26ec418824701d232fc70c4d8f97862c8c5a5859b23a2195c1e08d3f17d233dc7e584dd1a9a27c45b48cab198e285c7e58c8b1942363c5f48d811a3645fc6da8ffb18fa2df48f44d8fa17e32da8cfc657078232848ac8b2323ce2d2c6058a27194a166c5c38c75233e3f5c8ac8b2323ce2d2c7e5865707823284652859b19ee457c6af91d119be32ac5bb8d81142e29845148a5d19422d8485f8d8f1a1a32dc8988c1719f626ec6428c0f1a7d32161f3889f1062091c26e8f69190a39428f3cd5d1b02456488191e7237231d466f913d22be2c7c89c8c771aba36042608cdf0ffe2fa484889f116d2369c5a88b7f179e445c6c59185028636146404c779aa6445c63b90d116f22e9c5d984c11b2e285c5c08e8723de29bc7cd84eb187a29ec78e80a5021a35848024f1d9e3a0bdc50b836f16e53c765378ba71e39434685f8cd0a27335746c091e719be44f48af8a31158a46f489c8d5318e2322c8a590d1222d31de5628c77229544e66ae8d81220646e463a8cdf22be479c89c8ac3222d44e66c08ac5229644e464551b99aba360466f915f2372354c5d991f116f20f84638907d203a445a8f8cd5d1b02479c562914b2272322a8dcd1e71aba36048dc8cdf23e2359a8dccd5d1b02479c56291b9229644e4645514d96d2399a88bcc71188d359e562914b2272322a8ded1bd1add479e6ae8d8119be45948ac8d5d1b02440c8f38c750f3e464466f8fdf156e457c6b38d5d1b02440c8f38c752322337c7ef915f175a445c6a98bb322f6368c6918c711915359e6df8bc32032390c00881b716d2316c89d90911902354c1ca8ba11fbe44f46cb8d85028e050c6b291cb0fb6364c0748d669b5343345f18da89e3b3db47b786d51e39359e7b791471e39405e5b4913a9b73106c8085019956e411a78eccc31f35479e6ae8d8119be45948af8d5d23ce42fc66851e79aba360466f91651aba36048c88cdf1fbe479c6df8bc3227a457c78e8d53203245fc6dc8c80a3cf457c8f38c8b202e348a8d8cbdf16a1305e60b81131b9233ea5b6ca171e221b6c7e65159a2be456432b83c1194232942cd8b6d1b0235748d88d6718ea2b445a58cf719223f2c51391d1146245348af8cc722b2195c1e08ca116da36046ae8ad11696298452d8a1716ee2b3c32b83c11942457c5b69159194a166c6c08d5d23622b445a58cf71f96359c63a91d121e232aa567ccb70a363c4436d8a790e3545368a68acf0982331c1f9859b19ee3f2c52d8a5f1b0235746af8e611942)) (q (ReplayFast.packedGroup 6 0x166c6cd8115194d2c366c18b0d1bf5450e57c8af705f638625a4cac9028e2bd45548b5915a22b2c6488cab1fea2eb47b94ca79abe33845918b211c6d385e5388ac91c2e166c6cd86c7022a329c5cb8f92994f29c4564814716b204547c98b931ee632ac6538d7d1592083457a8aa916b22b445658cab192a2d245af4ca799ee32a4653859a9c2f2b240a38b59191633dc63e8cab174241662408f7296933fd44f783871c6533568ac8af50b5a33546af919f14c62d240b88af519c22b245548d8916462c845688acb20b2385c6af9059233e298c5a4817119c22b245918b21228641845f590531f72397a70bcd9b1b4a166c50b836f19ee324470b906117d63ee47fa8b771cf133567a6919f14c62d2424b86f502e233548d68bed22dd33568d68b2316422be457b8e2322de2fa466a51ad95922bd45548d8915a22b2c72f90531b3636942cd8a1706de33dc73c8c9116ee3fd27dccbc51c11414e36381470c6e3dcc5c98b9122233e4c5298e789c2f2b245ac8bb922560b546554b4995f62bdc7578c5317ee325a8a1cd5f17722bd48ac8d091e9e3384564836316b2322c6c48b2316422bec57c87b90c32450c6c88f530b3632844e086c71f2629dc61e8c4111ea38c45a48b9b174a191c63e8c7f1c2e32a28a1c19b225541666af919f19c22b245918b2120b2366c6c8819b2286357c6708b23164242246af8bfd19c22b244c48afb15ee44448168d0720a62f148188e2508fa326470451119abe467c67090591b36364453c819b16b2285c8888caaa28741845dc912ca0b32b244c48af515522d646468b2316422b44565859b1a7e33dc82c8c911a72450c7bb4e5f9afa2bd45548ad11596325472f8ff4a0bb020c8114e5f95922d646558cf71cbe166a829cb031592262457a8aa915a22b2c7fa8c91205a414c82e905b1f71414e5818ad1159608a48294e5f9b3641e46c84d0782c24212829c2a51f71467e8ac919f1abe034c57a8ce11a122b247a782d320a630545e68e0b084a315c83a519f9abe2bd48ac8ce11592211c2d68d8916462c847a6919f183e12cc1e5908914e214f487e80ed14ce31043758c3d16823a843248f52a33f2b248ac8af51a12467c60a901b1e9e0b4c5e68e0b084a315c83a4d5998922bd45548ad11596418a564cd5f16462c8468a8ce09fe729c45dc8ff2979b2c8c5908c2f0b9a41845dc8a711f25467e8ac8d0915ea414c1698f4ea0db221c836505395f62bdc8298c969f930b548034d9797d619dc6bf4d5d98923c246458d1e9a63366465885ac99672ae455b8f531603464466f8fde9abf357c580915919663422581c7a119222c0c6be8d309abf357c6ae8d811b2e44f67e4913c99db32c4554caa919da45628b2d1651e8e3284652859b1a4633dc655504d9dc61a1a8b2d1651e8e31d46ca8a0f13622ddc7648ca1222e337c3638cb6a2cb45947a38ca1194a166c6918cf7195545967a38ca1194a459463a8ca1194a166c67b8a2322b241346c0919f141e2ddc6ca89b11d921be45e685ad00b23cf4275853b159636645658d5d16ee288c6848ac91e9e350c6ac81b320362e6c5d888351b6a34f47ab91b50b9a11cc5fe85750a4238aa8cfccab2295459669f9164a09b337c8b24f4799423d1c650904d1942467c6c08d071916397c8d68f08a09b35bc6df8d81194a46f42cd8d3f209a3af463a8f611ade347c6458ca1194a166c8ac8a2323762d5451e8783141e2e240a388b902863bfc5e68ed50de616b48998e731e992e2655d8acb1a12361463f8c7d17c6433419686c313e2340462d91b51b4e12bc6da8b89175e33e45be8a0f036639e267cc4eb179a16b47a688bb0efe3e2c5e78dab19f2126c69e901a99f333e475d83e7167244825c4c4811ee53d1e7a38ca1171231246ff8c491942440c68f8ca51b0232dc645859b209a31cc7b04dff9e12322c68f4f479ade36fc65b8ca50b36413475e8c751e8e283c6658c789e8f32f467b8c9098e72ddc5d68a2318e62aec7a388b902863bfc76a88f71a861e3c6da8bc712623e6436190cd18fa18dc363851511fe37fc8f48b8b14a63e727a3cbad0c6e3dca85dd0bb16cd2e265028c75140e3f845c48bad16ee283c8e88d2322163dcc645873723ae373c7408c711e8e337c0e78cb697132eb450791d71b2939ce3bf8e730d86433463e88ff17122b2c60a81b3218236825c4cba11bfe2e2473d4e73957646d47cc8db516fe39ca8ddc11b141e38e437989b11dfe475c5c68b911d9233765248a6914da3e0c0ec8d689e1331c46528d3e9ef73dec7b051ad98922eb4650915916ee32942cd91ad028e3bfc2758bcd1ec223dc5118d4319ee3c246488ac9200146b65d684811ee52b2655d8ac9184e16b46848cb319c246b46da8bc7052e24c48da8f8b1f0e3e243618f231e5233748dd8e27163a2f6469d8b24a35b2aec61380f5055a3d3469e88bb0efe19dc6284a2b9c2223247054f61997a33dc6484a51940e100c2e4873914ce29a47cf8b7314a23b4272fca0518ea3f8450391d118ea3f845d68f731cbe2ddc5078d95136229a47644e5f96ee283c5028a071cfe29a45b94dff8f3a37fa8e8c8b91dfe1bcc6ca8ee29a0f2eb468f8d23189231d429d8a0f22f22ddc80a86f31d923bfc5348f72a33f337c8cf8bad1a0e45dc6918c75141e45e45bb90150de63b2477f8a691ee5) (q (ReplayFast.packedGroup 6 0x2b245fe8cb916fa06cc73c4feb8f5217346a24a939abe33845918b21152641847f58ff916062e445688acb175a36246488cf70b3641746c6864f2046366a82ecca51c6e2b2463a8a0f1cf206cc65c85750d8e366a6c4ce3722b22b2457a8aa91b122b445658d5920ba3fd463a812d141e335c73c4ff99abe35f47f58b9116462c846708a9320c22d646558c9519ee166c6ac8e3718ea283c57a8ca522b22b242d68e791ff2456457a85ad06b6455c6cd849b1e993fe665c86e322ae3d32811d05315913fae7f590231592051c7b950239afa2d646558c9519ee408c2cd4feb9afa38dc7f58d5f16462c8457a915919c22a4c83085ad1ff23d3424d8e370c6e366c2cd8cf71922356470b8c749fd732546ac8e1718e93fe66af8d7d16062c8c5908ce11526418471b8ac9041a2b445658ff91c2e357c6be8b231642338454990611592324464a8cf70b36329453486371b3615d465c8a0f1fd53fe663a8d591922325467b859b194a328431b8d9b0aea193c33d8cb91b1a32a45be8ff92209385e5ac8e17141e2b245348a651cf22e548914e17995633dc811859a952735f46138e3722b22bd455485ad15a22b2c5498cf70b36385c5d78bb1192a3fd46ac8c7522ba455c7a64e179afa309c5498cf70b36385c6af8c271bd2338270bcc95204738dc6ac8c75184e4564564820d15ea2aa42d68ad11596455c7a6915d1fea2ddc8118df4a2bb283c6528ac90fa207b46cd915d1971408e56486f915ea2aa45688acb0c2a3654811515795ea356471b8c7515522b44565869722ae283c56486f91bad2a4e6af8ce116b232ac6f4cbaf15920d8c5918b2117720b547188de91526310461e8a8b15f141766138ac9041a2bd455485ad15a22b2c24d864f1e9a3fd45bb8bad1bea350c82e4b4996ee39e257ccb81028e3dcc7c18b93171a07647c98a0b1d2538de6af8e3715ea45646708ac90b5a2d645918b2115f232ac5a490611c2e3d3484491ac9693051c5d78f729c2f2be471b8e1705d22d2257cce3716b212046554e379abe385c57a915919c216b45918b2119ee166c71b8d9114ea2be408a8d9b22de418424d857519592be66af8af522b233dc2cd8e371b2229d46528e1719c22b2442385ad16462c8457e8af915ee3fbc61b90891e9a33646af915915ea16b45908b2319c242247a68c371c6e33dc2cd8d91194a2be457b8c1f110e39645a085890136351c7224cd9889e30c43758b41040e026c72c8cd91b3932b66568f4c9fdf357c57a91591b2229d46708ac9108e16b45918b210a7a1cb42df8d9b1e9a45bc24d90609c6f357c57a8cf70b36329471b8fef19722ae48ac8e17184e33845648847051616b45918b2115fa2be45388bc118b2366c0d98ff320c2126c7a68b7d1a061f3c3cf8c3d1b86310436590fd18be18ac7298b4098b32f04538883b1cbf04547c94e379abe2bd48ac8cf70b3633842d68b2316420bec2598f4d1b36045471b4fef9abe2bd48ac8cf70b36385c6708ac90b5a2c8c5908fef1abe397c6708b231642316467b859b1c2e15d46cd8115194d316662c90609fdf3d3437183b720c2366c646c6c71fe5316655c8ac915fa2bdc7f9836f18b1397e6af8af522b233dc2cd8ca51942385c6138ce11592246c2d68b23164230540a88d9b14e23fcc08a90611f261b8c09688db177a3d346548c3d2112139c62080e71cbe37da66ac36f16fa12545e08d02989f1e7c7058c4f1b85385e70b8a7119aa2b240a38b591b1232345388cd5159232e47f78e1716b2120408a8d9b0b3633dc6554fef83663fba646cca5196e166c08a8cf719ae3e4c5c98f731955385e70b8af522b234247a785cd191a12cc1698e0b084a315c55c91a2991b357c70b8af522b233546708ac90b5a2d646458c8d14e2450c7a68e15186e41c46368d3f1e12364465c89f51fde12047114e15a2b22bd42d691431e9a385466a8ac9206a166c67b91ad19562d6281aca71159232946c88d9b1972244c81a51439abe29c466a8ce115922d645918b21211232b42cd8cf7195646b65388847028e12043c282571f0532b66af8b21164633848448ac9108e32946c88cb90b7e41a487e90569c2b034c57c8af71c3216246a390749c47357c70b8ce116b230dc6369071205a32aa838cb23164241c2636caf915ee365c6368e229c2f357c6708b23164241848b7cd5f19c22b244238b2316422e0c5388ff3112645bc5648847176a1a843c282cd14163a4a8b7cc3d1882325e2e3919f87761e1262cc79f18b2339266acd5f15ea45646708ac9108e16b45918b2115fa2bec57b8cd5233e41845388ff3112630541b78c97111e3c8c6728c1f05f614f443c8f4ca33f2ff457a91591a123d3c8cf8afb15f22bdc8b78bd717ce2fb47128e17073e11cc2028cad1c2945be8b78c5315ea45648cf85ad16b246b466a8ab905f6450c2c48d4716b546b67a691ad090204546cd859b19ee32aa8b7c6f515ea456466a919f0b5a2be457b916f185e3d840b88fb89ec32d2467b859b1b36329c7a682fb1c3145be290817115ea45645fe8d091e9e467c71584730f523ee470b51ad95f62ff457b8e25178a467c8d68d5f19c22c8c5908e36a35b366c2cd8cf71691397e57a8aa915a22b2c72f8d5f15ea33845548b2316422b44565808301d62d5c65e8c9119ee166c6cd81151c6d397e7fa8c9119ee) (ReplayFast.packedGroup 6 0x3d7c72a4a9b950e34546704a8f97961b2c0db8ef917e22ffc6794b75828e3384661814709d633845ba8d650fb62b2c69e8103010a30e47ba8b9b151e2a8c8ac8b75020635943ed8f7518722ea45cd814719ce33845438d1509d62b2c69e8bf91abe3f541e08ca1194a166c67b8a9b1eae33b40428f0d14620a945218f4d046a0eec7568c33152230bc5388784951f2a3c61783bb14e21e12547caa322b2051c6738ce116ea2a1c68a8f57149a08a47a6823517f233b46af8fd507823284652859b19ee2a6c5498a8f195640a2547c2e91bf6001464c8d74a1ab460c6da4a919bfa001464c8a9105d23f1c7fc4a919ade32ac68f4b75828e357c45c8d0b16ea2a445468ce11aca1f6c0a18bb321aa2a8c8ac8d650fb6051c6738d5f1172342c5ba8a8d205e2a445478ced15363fc47ea83c1194232942cd8cf722be39fc6708ceb1eae02147868a23146221fc82d8c6b089a3d348e78aa3055e30a4652859b19da0ba45208c2f0a7a307c7cb8ff9222e20bc8678f5319bd473e6b78cab1a3d43565268a3914763dd486a8b8f239d29065208c75149e452c55b90c8949f33dc6554a4199ee324462490011a3e322c63e81091a8a001464c8fc696eb051c6af88b91a1633846b287db1e922dd4526887f1482330c5398ea49da3347c6248c7496eb051c6af88b91a162dd40a38ce11da2330c5274b75828e33846b287db1e1a330c5398b7521a9398e7318d1e949f35943ed81471abe22e46858a411e1a29cc7544a4197262a247b74ed1828e28d46af88b91a162ecc3468325072a3e7c5de8f0d1da2050a8afc1471abe22e46858ce11aca1f6c2758f0d02862ecc8d28d3d205e2eac5db915f1f3e3dbc5208a4d146a28e4768ced1149e3aa2526c1471abe281445c8a071dc52dd65c98ea89cff2fb46b78cab1a3d3fc60a38d5f1172342c7f88bbd028e357c45c8d0b1cfe2dd45d48d650fb6050c45c8bb322c242147cf8a8d1da229347454e7f828e28146af8d650fb63d246d18e7e9fe3051c5028d5f1e92219c49a8e7f940e39fa54dc14719c235943ed8a9b174e435254dc14719c22a6c0a38ff1147233842758f49163e30f453b8bbd19863a9254dcceb028e2e9c6708d65010a1f6c6618a7109023dbc54d87849fe3051c5028d5f140e2e9c6708d650fb622e47718a4119863dba509c23517f22fb41748b0c99632c7c6758ce0956b352c63a4ac194b6298426550579c6e2a0653f8a8120ad3efe16a8baf1ee538be44782931c5d406e52e8a5b1bdd4186830901b16863efc7ea4b7b8ea62dec6814e07852e381a674cd451bf611cc5eb8ce89f4f27041698f30a38b2e4c8e251ab941e46aa628ca2f18a1478e23491e29aaf304c6ab4db994fe36e26d4c2431b51433e61690cea02329fc808512d9772066c8964f8d970a3e3250fca1f1f4d3e7e50f8f9e9c032b047004f5f956a3d7a579cab515e5288652f8a209e9f41846588f4e9eaf32c42d64d939eae364a845ca0f211542b625790aca31f2fc48c74d29978634a284fcc2d213d411e55b90469fff2c747ff501997864062812cabb20493cee5bb8f3aa30b2f948c2514188d245028d1cab92345435e31590d69ab316946ac512796f6449a898ca13226129ee53d8ff0a11b0e2c8464fe594e63f927feca0f1ff93fde5508ff69c3b18ac6a7511fa23e3872831d0631891400e5e183dd20052bee59085ad188a32c27fcca93229633dc6554a93944633dc6558d22a0c334248accaa322b145be56a85ae997b27c46518dfa95972eac0c28c3895a322243208e76a15b218c8568e1aa1ef34ec87b4aa9856e37ba84cd0991f2140e655c9038959305dc55c8629234d2bd65d58f6e992b35ac6e251c997064722887c4951bdd34c60be853ca0cb2f946d38b690fde387c5e78dad181a3e0a71bce3720ca34c26ccce371b3234c481f910f19cd3f5671b8d30a16b38dc85a4c3f9c6e36642d68a571962339c0cd8c3f177a04547c94b459c6e195c5a2903d1e99357e7ea8d5e95a738dc5694ef39c6e3bca6becd7d19292c9671b8b249cdf38dc7374ef99c6e3be275dce371d753ad671b8eb4964338dc6cc4ce199c2357a824ca1720912bf65d38f72a2132ebc8844e37954638da88cc9f5223135665078ba9212536266c48107058636926c4cb41196e09347a94b59941e0cac6eb4e379afa38dc8ac8b591b1232ac64a8cf71ab2166c63a8ca515fa2c846be8afd183e38dc6c48c951ab231d457a9159141e2d646558cf70b36329456486f9155216b45688acb18f2375c65e8b5714321c5c6c88f4d226e200c5a04b219b36307c5078ac90df22bd455485ad15a22b2c6e78dd7147e32f45ab87171e9a26ec591c7c116812bf66be8af51b1232546ac8e3718ea283c5ac8cab19ee166c56486f915522b445658afd1afa357c5918b2122b233848b7906116b236246558cf70b36329464a8d591c6e31d45498ff895fb366c57e8c791cf232f45bc8b569ff3357c5078ff915ea33846848afb15ee3d3c2e68bcd182a06cc6a88cb9224a0bba5e6ca0f159239e45e68c551605428e53990a295fb36245ac8cab19ee166c6528a9315fa2bec57b8c150a360d6c6c88cb919de33925e6c2d315922f347054d899592362482eca6914da2be26c4cac9028e12046c48b931ee536265648a711f252c0e57d8af716fe2df47128cb89ff3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38d488f87a9232634f47df8baf1e923a6a64acf1f19ce320464a8c75146233b46458cbb237a3f846234c9587462afc1e08ca11ea60fcc6738ced203e46f464a8a3119ce33b46458cbb16f228543638ec90286311c31b8a40992b32dc50486cb22a23d3a80fcbe5203d3c7e5188ce719da322c65d8b79142a2afc1e08ca11ea6360478f8cb7188e1b1c8f4516f93f2319436b4f1f99ce33b478f91bd188e36142408d65010a050c8b78ce71e9e0b4c5188ced191632ec50a8a5907e62e045388d69059a113c60f8c4716f228547f091e918ea305455c8c94a0ff339c6768fc31c7145be6738f4f13820b4c5188ced191632ec50a8a5907e62e046178b0b188e29047f08a71028631d46b48a0914961b2c647916f1de13c7e5188ce719da322c65d8a1507e62afc1e08ce109d6130478f8c2f188e401c0a18d6500b23d3c16991510b9a1b2c3ea8d3d14122ee45388c751f3a44cc60a81b320fe383278fc4c11462339c6768c8b19762de450a83f3157e0f047a782d322a21b2c3ea8a09188e31d45d091d723d244cc60a8dc4a307040c8c14e4d95462afc1e08ca1194a166c6738ced17522e7c731ce631add37065d9810d030643d43c24ad195a235146e08dfd09162f7c5fe8b511c9943d65c08a07140a357c30b89371dc628546b45125954628c46738ced224a43d48e18cbb1e3e2afc1e08ca1022a32da78fccdf1e3e445a87acaa319ce2afc1e08ca1194a166c67b8ced21ea312468f8afd195543d6551912521ea28c46738abf07823284652859b19ee33b45818cdf196e2bf46558c471a3e32ec50a8a5517362ea45cf8d6f18fa407c63a83e11eba28444d88e3911e636c47ba4a559462339c6768cbb1a3e295454c8c75157245048ac8ce71eae33848e68aa316f228541f98abf07823284652859b1572390c36580111a3a2da486f8db118fa40bc17b86c716e5473663a83e11eba3ddc82891a505d23d3252acd6f205229543ed8f3d239a291a581cb75222e2e9c7b951c395462afc1e08ca1194a166c67b8c8b195631c431b8cb719bd407e196832309822ae480f903894772ae48a04a559b623dda54cca1507c23d745088f6d13622a6286fc32322762f3c8c24afd96ea2bf280fcfb50d962f3c80f50f595462dd455f83c119423d4c66f911715fb2e9c7b95125a24a2bf2842c235218d280e26091b695fb2a8c8ac8b751462339c55f83c1194232942cd8cf71eae33b457e8cab188e347c65d8c711892337c6c08f53140636c450a8c49210a2afc1e08c1f096631d455390f5226542166248ce109d6421486f8a1517662e0471c87af11e63dd417b8a7114a9421663a8ab9141227e4632908516f2285467084eb05ee12b451d8b731d9630f460a8c29163a1b5a842cf77210a2eac6b78d3d0c9e4502501c3e1045240a463a8f4d098247ba86fca1521bd44965518a3119ce2afc1e08ca1194a166c67b8ce119da12046558c471a3e32ec6388c49142a337c6c08f53224a12cc63a8cc307c2437c89951259462339c8928b79142a280c5d4893514d23b2425687390e0245848e151259ade44947a750df8de63c0486f512585a630bc1f98ce109d613048a887d51c16193c4498d3c9e3f2de450a8ba716ea2ecc5c08f7103b229945348f1e979b2a8c6738abf07823284652859b19da3fdc6458f091ff212045ba8ba71ee53a565c18bbd14ee3e740428bb507161e141668a0b1d292bde1dd8a7109ee1e12527c08911ea2ee47184a41975a3dca8e0cbad23823dca859cce10c3616c468a4cf394e22ee43c28e031e8a02127becf291e4607a436b85e915e5464e55f83c119c213ac5dc8bc11a7a04b46da4f979e263e5a8c1ca711aad467653b8bbd174e33846618481233928465bc83e114223384763918323263b2c86f8a8d20a23df2873c5511a29437e4d886871766357c7bb8f7521ce437a7aec2f71aaa464c2564db19986338251dc2f71e9612b46708cc3176629cc3c282cd17062ef452a8a3b1d992b7e152905a954f29c429e4add99ce33b438b8783197542a65ba8afc95b713048be505f96f208a482f4abf99ce357c7ea4ab38ffe3da2634caa31942034c3e8919f18d23c246a98c8b1b023fdc67d8aa515b304847104c698fa2034c6348db715b22acc36189f11d6a2da455f8abc95b32a947108ad915b642a47224aa58b123fc66a39074a33f2adc1508e1b0b12351c5ad51cf954630dc6178b1f17e22fe42e6849f0d463d3c68c8c41152a13dc40791cf1fc6467c0698beb22be35fc7f880090d8627c462d88631e5e22dc5528add154e2b7c7108eb517c22b646d88bc8a33f2a8c7a78ead078232846738847028e2fe453a8bf11e12322c6238d53194a113c6c08d3f183e221c67d809b200e32045f3919f0542218c7fb81211b6238842c484af116e3cbc7ae8add15be33ca8cfd19f15d6386c8598fe6a33f431c37a8e1a9fc73f8c8ac51cf8b9a3d3c75683c11942339c4238c2f152217347a78b1f1a323104673884714ea30bc5b185cd1e9e127c6178c1f02fa16fc8e78a85163e339c4238c43185e2c846698c411912173453c90610b8e467a8e7c3c11e9e339c6449159154631d47a69119154245dc66f8d811b6a218c7f84c6b98ea2a84831515f85423fc670d84af1a02365a548caa314ea113c0be8c7515423572756cc8918862c8272ac6bb02f6) (ReplayFast.packedGroup 6 0x30dc8598ceb1a7a224c1dd896d174a33ca87bcaa318922aec6e18c1319ce2afc1e08ce119da357c3bf90bb1ade45943cf82fb1c8e27e40db8f9918b62f5c87b8d7ea177370c6708be9178642ec7cc84dd0d8634542698d7e9b9b37342014dc3954633846e18d53179a330c8104bcd9546370c6a98b7519ce33b48818cdf179a2b1455f83c1194231d43cf8cb322e62dfc5bb8dbf222e390c6c28011202e32028b9caa319ce370c66f8ced1aa62f345629117174e45cc5ba8bb3170236c47b78d85027a1f6c7cf91c517313dee5e380e9208d43ae7008be09c9b18dc57e4dc3954645645e68abf078232846528ce71eae36047a98dc31a7e39345518abf078232845628ce719c233b482890eb1a3e3dec152905b05ee3d2c7358aa316ea2afc1e08ca1194a166c67b8257200a32aa726cf4d1c9a45646738f571e9a34ac780915919ce3d5c7a68d2b185e28bc67084eb1a7a46945d58a71230632c46e084eb19c234f45dc91a505ee12b478f8fdd1baa3b1c4218f7e9b833dbc43f8dc09c9b32dc5178a0719c228146af84eb0d8e393469e91a50f722eac5dc8a711b0e3e8c7b7887f1cf939363bf8abb0d8e338408a8cc314e239341dd91830f0a2e4c8ef4e4d8d8e04546738ce11986361c5388a2f140e33b45028d5f09d632c461e8bbd1f4639f472691771a3d361e5388d5f027a0bdc7a58dd50f0a2ef41dd8d0a9c9b21fc7b78da3173635bc17490c89e0317347a74d2b91761dfc55d8ac519ce338467684eb198629c46958d1f1a46312443f8f0119ce33b455d877f1a56347c6248ac51a46338466188bb157e0f042758c3107761bac6758cfb1e9e091c089889f138239440bd824b1b66315c79085891c5a255459785511cb631d46308d3d184e113472688931e3e3dda780d04d1a7a126c78082f71aaa361c6b78d9518ea313c1698f4e9b0f126c5f68d869e0321fc6d18f6f1ade2e6c6c34d2b954622ec5388ce719c2330c55f83c1194232942cd84eb191634ac5518ce119862afc1e08ca1194a166c67b887f1b8212046554d2b9a5630c41dd86eb19d633ec7a782470226227c4e08e51049636cc790858912aa2cbc2a88e5b18fa34f4613902f11263c7a695caa319c2330c55f83c1194232942cd8cf719562e9c2408d2aa09b33846618bab112634ae7b78d2b0f0939ae5518abf07823284652859b19ee29c43c28481195543ae55190eb19ce33848288abf078232847a98abb1b0228bc67684eb189239ac2648a0f145e4134780869720953c062648a0f145e41346709051140e28146af8ecf095a3dd447986971ba539ae63a879f096638b40088c5716d233147358011198a1b2c62f8abf078232847a984b30f3e339c67090511b02281c5028d5f16ee2ea40b08d07027a0bdc3ed8f011db63b747718f4b1e7a344c43f90d719f6044c6978d81157e0f045028edb1a263b7486b8cfb19c2357c6178af719d6342c4188a731ca21e1461587c909ea44547474d2f9c16309c6f98d2f1e9d39ae80c8d6f18520f744988c3d1b6a2efc7358d3d175621cc88dca731126446c7535115906a367a875caa3145e41346738ce120a22afc1e08ca11ea636045628a0719da28146af8cb721d6338482882a520b6045417b8f4b19c2414488a50eb9ef63b3c51684ad00da341c8438acd141e201c8754acd989231d43cf9018a22b139c5534f1f8fb63d145d58bb91c6145de5518abf07823284652859b19ee32ac8e18afca03331246b7901918e9421e55f83c119c213ac61483dd126230f46da8bbf06b62df4843504d99c241445038a051abe1bcc8268f0115bd370e88b8abf078232846e18cb719ce33b48bb8f1f18ea2b146388c8b1a46283c6658c789e3f456455f83c11942370c65b8ce719da2b146388c8b1a463d4c55d8d811eae1e7c78f9115157e0f04650879f1b8632dc6738ced158a31c46458d23159a360455f83c119423d4c3cf8f1f1b8632dc67084eb18520f744988c3d1b6a2efc1ad853f1846247c2ff91170c6e2dcc5298fa2959b40648de80eb159a445a88acf4d0efe0bec80c8b5b237a27e48da8db50f1e311c5d691152219370e88b8ce71e9e0b4c6768ac518e2322c6919177157e0f046508f531576360467084eb1b862a8c6738ced158a31c46458d23157e0f046508f531b02357c6038d2d1e8e47a45be8c6f1b6947a6551915919ce2b1455f83c119423d4c6af8ced18e2322c6918d2d180e3d1c5078d811eae33746a58f4d18de40946da866b036647a46404dc398ea1e7c2598dc313f23c7c8928aa322b212cc55d8dc3002233145b48c5713f2339c7ab8abf0782338467684eb203231bc8018e6b18521dfc6da8c3d1a7a3d340d98bc114ee272416a8fa91d4d44968de8bad236a36d40d98bc1224a294c64a8b8111ee3bfc7d18d8514a132566a18c27055a313c2e68d3ca24b2eb43cf8ce71e9e270455f83c119423d4c6c081b323d23b2464087391f5a350c4058d9e9e3f2afc1e08ce719da2ddc5be91bd1b6a24c480c4cdd941e1bcc4d891d71dfe3b245c68cdc979b2a8c5c08ce719da2afc1e08ca1194a33842758bcd14620fcc78f912517993c7e6a98f091a7e35746c08c8b197629645bc8f1f19020c8c19683a3192a2f945c28a3119ce33b46458cbb142a1b1c623863714e22d1a5c2ccb7188e3d3c16991511cca46544708f33170a)) (q (ReplayFast.packedGroup 6 0x446a6aad08f14622b1488d8c75141e475c6aa914b149a3b54645506389d6338461e911b09023dcc0a18d651d29423e55190fb2236339c55f83c1194232942cd8cf71922338467684eb211e312488190631a3e3d4c6458bcd0d86400c68a8c3d090240047b9911b0902050c6b28e94a11f43ec88d8a07140a357c63a8a0f211e322c80a8a0f2236475c5c88cdca02b2ad480a8aa31b86446c55f83c1194232942cd8ce109d62ebc5d08d3d18fe31f43358f6aa02b35547678a4d202a3dc41909134a11f283c88d8ce719da348c56e908f23ae2e4466e50019546446c6e18abf07823284652859b19c213ac5d78ba11a7a31f4196866b021236a26aaca0f0e2e1a5c6eb50fb9546446c6e18c13157e0f046508ce719da357c87d8aa319ce33b455f83c1194232942cd8cf71922320c5628d55154628c4562911b140e339c55f83c1194232942cd8cf7192233b45028d5f20022a8c5bb8dc302ee28c488d8abf0782328467084eb142a3f84041913f1e763d4c7458c29018230f458e908322362ddc04482d52381420e69e8beb2166431c8415001a0023a0463a88d51e7535565aa8d6f1d7a285468f8c7519161c5c76a8d6500b21a5c6eb50fb9e8e3d4c66f91031b7e31c463a8bad1916283c8eb8ab51a453b565518dc302ee446c55f83c1194232942cd8ce109d6361463e83a31ed63efc69e4f6b865a370c5f18ce721663dac4f88da71c6a1ea47a7511b954645646e18ce7157e0f046508ca50b3633dc7ab8ce119da13ac88d8ac514623b545cd8be917d632ac69e8d1f197631246b78b7921f631d47e18d55154643ec55f83c11942370c76a8c4718e2337c7a98d8117d2446c0bb90f91ed20024361835518b63c8c79488b7211535567a680891aaa37d287cd0f919c143ee5519159157e0f046508ce71b86311c6388cdf1ea6446c0bb83f31eae338487d8aa309d6339c6708dc31daa2fac69e8abf0782328488d8a3119da32942cd8cf7195632ec5f48d1f1ade020c8378f02a1f73d3464981b718b643ea76acaa322b2446c5628ce7157e0f046508ca50b3633dc7ab8ed51e9a41fc83980831956452a839caa319ce41cc6768abf07823284652859b19ee35bc6558d1ea0ff2a8c83f83551dda002462d86c316ce339c76a9073223628c455f83c1194232942cd8cf719da32ac6238d1f197631246b7915919ce2de450a8d471eae3d3481c8c751aaa44144e08f4ea20b45645518ce718e2337c6c08f571e9a370c0bb83f3157e0f046508ca50b363384275910517622e8c69e8c7d21660e8c6d48e69058a04246158d9f1a2a3d8c4e28b1d230e431c65b8c291be144166c083c1194237d48828e4f1276367c6048cb70f6e39926aaca150b92355434b8dd6a0ff370c88d81771a993c0e5d8808916ee224c6fa88f71e062ee47184b6795462afc1e08ca11ea6337c88b4ed595463b546e1911b02ee2d9c62d88b700123ca47918d4706aa1b0c83983f3157e0f046508d811ea6324c8454ed599be445a845caa3157e370c88d817707e6404c6cf8a31158a339c1e08ca1194a166c67b8ce119da13ac6558c471a3e32ec6248d6f142a2de463a8fc321163bd460483a318fa2e8c88284030b921ce476a8d551d9641fc71d8c290e6e23cc72c8b4d21661d2c69e508b9b863384275848b024234545798b1d0892134c863908b1a7a172478b5073954645646e1911b02ee0fcc5188ce7157e0f046508ca50b3633dc7ab8ce119da34946dd8cab188e00244f883551a3e32ec6388d4716d2312450a8cdf1ea647747a6848b19d6360461583c11942280c6499013024232dc63a8d9f19f6087489b82c30f8204cc83951dd99ce33b468f8c49146232ec50a91dd22b22afc1e08ca11ea636046e18dbb13e22da40048d4706aa3494615817707e6339c7ab8ce122ca33ac54a84f71e9a280c6499013024232dc63a8d9f19f6087489b82c30f8241ca8eecabf078232847a98d8123ba28c46738ced19762de450a8d1f1892370c6dd89f116d234946158177157e0f048d48d1b18ea44046da8add184e0b946bb8deca3bb32dc6e18dbb13e22da455f91dd1462339c6768cbb142a347c6248dc31a4a30ac55f83c115922b6c63a8bc515ba36d41728df0a0e741cc6ef5165a2b2339c7ab8ce109d62c7c2458c3d07163d3288dcaa322b2370c6738abf07823284652859b19ee3d5c6708ced1abe13ac88b8cdf1b023d4c7fc8cab188e2aec68f8d23189243dc7a6911b15462afc1e08ca11ea62aec6c08dc3182632942cd8ce719c233b46af84eb18162ddc8b280eb0f3e37343cf8abf078232847a98abb0012351c7214dcda19a373463e8bd717362fac28a879d1a7a02246f984030e723cf476b8dd11d8a1e6467d86931c8e27e48da8f991b6a30a41ee8bbb1bd630f451089c9201d373655180eb16ee370c55f83c1194232942cd8ce109d635fc6a68d3b186e42cc6088c7f19d634f45d185150c160eec4b680891b9a37ca88dcd6f17d22f0c5e686c313e246d48018f9916d236d461e8c291f8e2efc88d864f196e421c21b891f21fe29cc63d511b95462afc1e08ca11ea62f346e18be913e22da47e38c2715762f0c3618f99185213ac6709003187a36048da8db5194a166c69e89c922362e9489d8c7ca2372efc88d4bcd9546370c55f83c1194232942cd8ce109d643346db909118fa) (ReplayFast.packedGroup 6 0x3384396817d183e13ac88d8d3d142e3dcc0a191cb18d22ddc1b78ec898d32a8c6738ced157e0f046508ca50b3633dc6488c83237a3af466f8c751b0232dc6da849b10c6386c2c48d4720e92a465518dc3157e0f046508d53152231a465b50ff810a35947b9511b8776370c53a85c70f0a02146b28f729b8745645518ce71eae338455f84eb1b86446c87f8f4d21f23d5477983f302ee35247b488bb05c21b0c4f8835518b6369c78c9013116e12047a38e7719622c7485d83bb218e2f646008d3d1e9e39745d785c719e627048908c3312da191c56b8e351902367c6c08cde9cef446c7798481146233842758c3d176a29cc73b808521ea35940ec8f829cef45646738f551eae43fc7a68ef309d6338461e8a731a2a122c88d84811b8643e40bb8f691a02307c553844f0d4230c469e8e770aa23d3a85dcb1d195d3d1e8ac8dc319ce3d5c87f8f4d1de643e40bb8f6913e22da43618f551a920b846708be91a4a130424588811a2a387c58e919197be32ba779caa31eaa307c7798ce72236370c6768abf078232848c8915915463d547798dc319ce3d5c87f8f4d21f2446c6098a9f153a2afc1e08ced1abe0b847a38db70d863ad455d90baa3233d4c66f9103160246446388c751916283c65d8a3f23ae2eb45d08dbf19022f0c8bf4f55a2b22a8c7798dc319ce3d5c87f8f4d21f2446c6098a9f153a2afc1e08ced1abe3d5487b91591eaa370c6738f5721fe3d3487c911b07e605dc7b4835518b622dc6858f2716ee2eb45208f490b9238cc8ac911b1e4e370c6738f5721fe3d3487c81771ed200246858a4102862ddc5188a4d142a3b2460a8f291e463d5484d8ce09c673bd48908c09184e38ca87bcf471b6e1b0c75a8abb0efe42ea793caa319ce33b455f83c1194232942cd8cf71922320c7938ac516aa28545bc90f71ade347c6458ed502863b246c090ad22b22a8c7798ce719da2afc1e08ca1194a166c67b8c9119063c9c75e8ac516aa28545bc90f718ea35bc68f8c8b1daa050c7648c151aca01646e18f5721fe3d3487c81771ed2316c45b80091e523c8c6c08f550a6e402c72c50ad836636d284dc48b02423454579909a9e4f45646e18ce71eae43fc7a690f902ee3da44f88b6900123ca47938f231a021b0c7aa8ce11a4a280c85650f7a2b22a8c7aa8ef31b86339c7ab90ff1e9a43e488d8ce119da337c8818c7118ea322c87b8ac502ee3b2c8a58f691fc200243618d01237a3c8c7938f29215a349287bd1591546339c6768cdf18e2322c68f8f5721fe3d3487b8b00a15b122c0908d1515e6112458e8ce5215a32bc5848af09eab45645518ef31b86339c7ab90ff1e9a43e488d8abf078232846768f5319be440c6388c751916283c7aa848122353d566a48b012322348c7aa911b140e28146af91d114813d568de8be91b6e27c45b48fc70fa23d546658c789a9345645518ef319ce33b455f83c119423d4c8818c75141e337c6388c8b223635247ab90ff1e9a370c5628ecb22963d547f08ccb237a44dc69a8d249e1b05dc7b44d0b8902446a765d1591546339c66f8c7119163bcc676910318ea370c7ab90ff1e9a43e488d8ac502ee452c7b48fe113e246f45b48a029de7446c24091591546339c55f83c119423bcc7a98f5721fe3d346e1879f21f233b47658b0102ee3da40048d471c8a2a8c8ac8abf1de635246738f5721fe3d346e18ced078232847a98ecb160205dc3cf90f91ed20d548098d9f19be307c06982071eaa33ec10e8d0b223629041c38f0c9a1746f46f2cd2511024402786cf0d077a3792765c79f156e390c8ac8ab719ce3d5c87f8f4d1b8643e467089f9036e316c6bf8f6917ae13747cc82a11a293bce8ac8ce71eae43fc7a68dc30f3e43e454f8a9d19c22ae417d8e470d9606dc62d8d7f1ed22f545eb84dd02ee13bc68a918f1de543fe88d8abf078232846738ced21fe3594765848122353a566388c8b197543fe88d848122362afc1e08ca119ce33b476580851abe22e40a190ff1d2a342c1dd8a710f093b2e52090071d963d4c7fa90191a3e322c551911b200e339c55f83c1194233b487d8a1b1966370c652859b219631f280ccaa319ce2afc1e08ca119da43ec50d8cb30f3e301c6e18ce11ade40641ee91a709ba34527facaa319ce2afc1e08ca119da43ec50d8cb30f3e370c652859b19ee32447fb8ff5191631fc8d34ecb9546286c6e18ce719da337c5808dbf19022f0c8bf4a1ba236339c6768d5f143612047658d6f1a3e322c7b588b90286359487f8e951da602141dd8a710f093dae551911b1b86338455f83c1194212040bb8ca50b3613ac8038c7d07463dac8848d3c9d97446c2408a311abe2ddc5d68a411172050c6b28f49149a43fc04285c9142a020c5538df5016e3b2a50dcaa31b8605dc51890fb0f3e339c6768abf078232842608dbb15922b6c88091a706aa3d4c6a48bc5184e286c66f8db518e2322c65d82e51ce23d548a88f4ea1f72a8c88d8dc319ce338427590fb211e13046aa8baf174234f46d48aa31b8613ac670911b1aaa2ebc69e8ba121f6423c260817717d22afc1e08ca1194a166c8ee8c8b1ed631f26d4ccdf19020cb46d487a91e9d355687d8dc3211e36ec6738ced1aaa418c5e68cb109ee312468f835509820fcc8e18d65010a0eec5388784a387446c6738f73238645447a74bcd8902))) (q (q (ReplayFast.packedGroup 6 0x30bc6e18a75032616a457a8abf0782328488b8cdf1b0232dc67d8db5093622ec169889f2082338c7034ff981da05f46558ff9222e347c66f8c491b0231d467d8a251b69467655f83c119c2370c2758b9d17fa2fe46da8c3d08363b32516caf5157e0f046508c4718e2337c6c08cb719f6126c089889f1c16338c7104a25857a3dea783cdc314ea36fc5de8f9c9b7f2dd455f83c11942339c7ab8ce11b8613ac49b8dbf14ea330c5538f071b8624dc6708cc320da29d45128a07095a28146af8adf0b7e43f4516853d1d3e285c36d865514d2192466084ca9e0f3d3457a8f07185e3c043c28cb70776337c658911706de30f45d38d5b12ba4672783c4ad19ce3384661902f1b7e33b455f83c1194232942cd8cf71eae3c1c5188da310fe2b7c7318f6f1e9a2e9c6b882e921ce001464c8fc719ce2afc1e08ca1194a166c6768ff89ae335bc6558d1e9e0f339c55f83c1194228946768cbb194a166c67b8dc319c2330c2568a17170228145038d5f1cfa28b47838d711edd2bd667082af046a3452873cce721ce3d3a6dfca25140e12b46e18a051abe469443f8a2d1cfa2e0450b8f069cc72afc1e08ca1194a166c6738ced17da2f9c7315177957e0f0465082e9093645dc65b8dbe9e0f2ecc6e18d5f020604347838e9ea34b33842758d3d234a2bd2512cce119862892873c2e919c2284c8738d44944b289449b84ad1766339c55f83c1194232942cd8f5719c233b46e184eb205e438c7a68a7b147228d47798f6f187230446588ceb187a2a4c7798a35147228945d98ce11b8613ac8a68d3d176e43847d28b831e292a4e5498a49177a43847d28f14a29b122c1f08a23157e0f046508ca50b3645346458c6918f945366738ced1a3e40a462482e918ea13048a64c69855e122c1f089351446304c6738ced157e0f046508ca50b3633dc6488c83021231a46458cab18e2337c5548abf078232841748e4d196e3c04501913f1a892aa68bb8ebd196e31d424d80d3154a3882634cce719da347c8148c4905d21fbc63a914d88d245346ba4ef387c2288c55f83c1194232942cd8ce719c233b42758bab174e34f477984eb19ce33845d58d3d174e2e6c5118abf07823284652859b19da370c6588bf9046a29d48368aa707761e140768c2f183e2a4c6348c8b18e2337c6c08cb719f62aa40908dfb1eaa3882779cd151de6347c69190291892122c1748c7508d235d426088e1188e3bd44d98c7c9de72afc1e08ca1194a166c67b8caa9eab3cdc45b4c6989d633845d58d3d173640a41748dfb1aea44fe64c80049da332ac7684a7b99c2370c2758f771eea29ec0818cb11879438e6e18d5f12e208a48714d1d8d96004468e8b6921bd2a9e6708dc30e5a04546618aa6a2bf1e7c55b8e429f5f42fc6e14de397d640da66aca7919a945de60c8ce7157e0f046508ca519da35bc8de8d1f22ee34fa548cc0110c632ba782cabf07823284652859b19ce33b45f48be31cc543fe65884eb19c2355c69e8dc314ea0eec2e3878521fe24da66acbb922b3066c7ce50ff97720dbc7ce511b9b8629d465883bb09d633846ab8d3d0b8e1e1449b8bb906de3e726abccb11b8629d46ab911b157e0f0465090ff21663c2462350ffa23632c487f8e7b223632c46e18a751aae43fc1b78bf919ce32c455f83c1194232942cd8cf719da32ac6238d1f1e1235bc6738c4718e2337c6c08abf07820eec6e18a751eae3d3c1699159184e126c2ba8f4d1b6a16fc87e8cd51d8a24da73dcdc314ea339c55f83c1194232942cd8cf719da32ac6238d1f18e2285c6b78cdf16ee32dc396851b16c63c1473d510f957e0f046508beb1e12311a554cdc314ea2afc1e08ce71eae309c24d85750cf63d346da8d9f09ee16fc87e849501ce3d2c554515996ee2fac6e18a171e0229d46fd86d1196a3c442d3844f183e382a780cce71e0143fe6738cb11b8629d46ab911b157e0f0465090ff160245646238f091e023cfa8acd11b21fe32c46e18a751aae45645f68bf91962370c53a8d57157e0f04650864f1bf600146808c471b6e3c228accc471b8629d46738cb1157e0f046508f5718e23c2466f8d81196e1cb45b18f4b056e456461382e9009a04b47a68d9f1b6a13dc073910e9e7f339c55f83c1194232942cd8c4718e2337c6768bed1b8629d465b872d16c6021479f8db713e22da45488dc3157e0f046508cb70e5a378a548cd751f8e3fe26f1cc27157e0f046508de3196d45665f68bf91bf600146808db69aaf040c6ab4b0186de370a551caa3160135765518d5c9e132a8c78451039546440a6dfcaa31b7d36465518d909e9b3d348ac4ca59546329275ccaa31d713cbe5518f2e960b2a8c5824d9b9546366a66fcaa319bd354e5518d52a1ff32c41dd8dc314ea30dc3c280850b4e370c50b836f1f522e5c788511ba2b22a8c2758ce719c232c488d8d3d0776370c53a8abf078232847ab90ff152245642758ce719c232c488d8d3d0776370c53a8f571abe08d47a685bf1f5e3e02548ca910776370c53a8d5f0b7e3ebc7b94a919e9a0ba454880851aca3dca548c44f0f0a307c0be88870e5a330c54e8a9f1522457c6cb80090d8627c46a38eb516d241d489f8a03196d43fe8ac84eb19ce3384658911b1a7a0eec6e18a751eae43fc22785bf1e9a08d48ac8ce71eae370c53a8cb1077643fc22785bf1e9a) (ReplayFast.packedGroup 6 0x2fac87c8dc314ea36048ce8c9d000a340481b4f9d99be445a87fcce71eae2cbc7a68ba119c213ac87f8d3d1f3a30f46af8ecf2396370a767cabf078240345fc8beb21f2339c7678b0d1e9d357e6af8ce71f3a3b4c2758ce121fe34f47ab8b2f1e9a2e8487c8c191f5e39ea7cecbbd1b8629d41b78f9ca1ff338427590ff1b862edc53a836f1f3943fe61e90ff1726370c53a8dc306de3e7266acd011cd92e866758b2f1b8629d46df8abf0782328467084eb1e122e0450b8ba11a7a224c66a8c47175e43fc61e8bb5176e35a4766841b1d8602146b28f431e8a29047018e310c5e38f2761ca75059a1e1266ac4eb19c22e8469e889319aa370a5d0cdbf1aa62afc1e08ca11e1233845d08dbf15363b0c0028c991aae339c7ab8b2f1e9a370c6df8a17157e0f046508f091916354c6528d3f19da43fc7a58cb7093645645d690d523792e8668a8ba119ce36fc55f83c119423c246458d53194a34fc7ab8b2f1e9a33b43688005196a2a6c85f8dbf157e0f046508f091f5e311a85fccb709363c048ac90bf1b86285c6758a7514822ddc6b28ec9010a305429e8c1f1aa142fe8de8bed1932370c50b90d497432e846738f57165e3d3457a849b1e0235142a88f4e974332dc7d78c46953712048ac50d5a1aa3f1c7fb4ec39aae339c6df8d531b023b0c7ab8b2f1e9a2bd455f83c119423d2c65b849b1e0237ea64ecaf5157e0f046508c2f022a32746fd4d579b7e2e6c88784811aad33ae6738f57165e3d346df8abf0782328467084eb186e33ac54d85c71a7a2e846178481022a2c047848c46974313ac6708ceb0b8e34f461b8dc3174230647a590bf1cf52e866758a9b21fe13ac6738ce10b8e34f461b8f57165e3d346df8ba121ce3aac8ac4b019b7e443c5fc8abf0782370c7558dfb2396403273dce7b16023cfa7a5cdbf157e0f046508dc31e1242fc62350e794862a6c87f8b9b17f2439c6fd849b1cf53aae0028d011b2d2e865cd8c37157e0f046508ce719da2e845d69163196e337c6a991bd1d9e284c7a7516397f230dc55f83c1194232946738ced1b86473c24d8dfb000a32647678d3f190246f43358abc9d9f00146808d7e99d730dc6738f57165e3d346df8ce11b86357c2758ceb1da61a8469e8ecf22c6339c7a78551157e0f046508c2f09023aac65b849b1e963512755ccdf222d458e1b791629e9700148ac8aa79a02378a8accabf078232847848c4694872afc1e08ca11485403624d86e320193b3e6af8ed31b8604540cd9162965f357c59784f707163b4a597cdc314ea33842758b2f0c9230f4767811521fe2e4c8ac4ecf9b8616fc5978d5f0c923b4c5028a0712e23b3c1dd8a7521fa185c553860b1e96253c7558c33056e3b842758ce1187a12547608ebf1b7e2afc1e08ca11e1603ac6fb8089138a34f488d8a05140e357c6e189711d9e03ac2df86491da629d487e8617154e2e3c5c686651ad21ebc889511ba23612048878bf114d214548c08dd11b6a367c66085a91ffe42cc7848c46a303360466f911697e330cc40e4f0b9b8616fc5028a071abe2cbc4b88ecf14ea192476990fd0b4e3c2c5538bf1140e28146af918120952fc651884eb19c230f45f88495185236fc55f83c119422b746c08cb71b6a30047ef4add9b8616fc6af8ce70c923b4c5028a0712e23b3c53a90fd154e169c7858a31185233b466f8aa318e2322c68f8add15993f7e6738ced157e0f046508ca50b3633dc6488c831fbe31ac63a8bc71d7a35745f488ab1a3643240b88ae722fe43aa7efcabf078232846528ce719da3f7c54f8a9d19ce33b455f83c1194232942cd8cf71922320c8238b551d6a2fa40b88d1a9fbf3c2469f8c8b1fbe347c5665047978e1e7c8234add95ba412a553ca171b852cbe6e18a171b8629d459784eb19c230f455390ff17260dbc7ce4aa79b8616fc53a8ec114d2331c1f24b2f9b8629d45de8ecc94873c0465b8c4719be31c26edcddb148637ba715cdfb165e38aa6dfcce11b86357c6df8aa720a2438c17b8f0f1e9629d42df90fd0a7a3b4c53390c4a1c7338455390511b7e281c5028d5f15be438c7674aa799ce3d5c7a68ce119862a9a86acc991b022afc1e08ca10982280c70f8cb7178a4352762ca910a413b0e7618ec5157e0f046708dc309d62ff45fc8db5187a00345be8db8954f36fc6708dc3140a357c2758a75154e169c7a58f0f234a2a9c2d38f0f205e370c53a8dbf1766304c6738abf07823284652859b19ee33b45c08a171ba635a47888b75174e12048538f6e9e2332ac6238f111a3e31f45118da318922d5c6b78be70cd645dc63a8bc31c3e41343fd4f11954e169c6df8a05140e357c7678b791b86285c5808f10a34b34f48d28acb10fe3b4c5db8ea50bc2281c767504d9a8e457a783c4492175374e6df8b811b8629d45d98a171ad2281c5028d5f02fa374c1f0844d1d9d374e7878f0b1ba6156c7ba4aa7954e370c8368a7519ce2afc1e08ca1194a166c67b8ce119da13ac7838a9b02060eec826878501da34f42408c1f02fa2bd46558c471a3e31c46248cdf18ea360465b8cfb0936467c7fb8aa515b13c1e6e1836f1b7e357c7698aa71b8641b47838ce719c212046af8ed319d6370c50b8a07140a3afc6608a751d822afc1e08ca1194a166c67b8ced1e9e299c76685e108363b3c5188ff909d633844498d3d0902)) (q (ReplayFast.packedGroup 6 0x28e46f74d93968a30dc4e48d2915f53e966c08ca11b6a3fec7a98bbb16f53f5e0048d7e983b0cc42e18ef09d1b331c50b8dc308660dbc53c8e8d07c93a7e53a888707c9288e6e189891a322d0c5658c409d1b15f438d4a979542285c6e18a971d1a21fc65d8b790bc23a0a746caa1152e458468f8a171b8626247ba90dd1eda2a346b78b9b17222e9c741914b197602cc5e1915f0022311c5b48b51227630244ca8c7d1d1a166c03d8ca51952328254bcaa11a3e370c4c48a97154245845c08a171b862ecc5038fcb1312288c82f8b792102348c7418e9f1542347c6148c1d1f962e6c5d58ba717523f5c6b74e9f9b5e3a7c7d28e97110e299c82a4a97a29632ec8e7905b1ade2a5c5e18ab718523e1c6a3915e952f1e445508dc3131232ec43f8f6d1736452c68f91cf1ade2f0c54b8c0916a21fec6a3915e952f370c4c4887f1eda2eac5cd80b320b6285c2198a971d1a3ef403d8a75110e331c8af83e5002200345b48fc705d204b40268b451b253f5e26084691fae130468e4fd7a0ea390c5718aeb1fae1fec0b8831f1e4a3cb47998c47210a0f046508ca50b3631f419683231c6a38142d78b37162e3d92842cb4520c2421457d4fd7898211a46ba8b51179e2f147eb84c1065a0c8c86f919504be3bec6d38f2513ae399c2d78881167a1ec47b14fd79902337c6c08db507822d1417490609a3b004468e8b6916a22f146238cb918fa2a06652859a988b2c7c62250559b86211c82a4ce19502338282bd05719c134266848afb08662b02684c6571a1213ac7eb8cd2a0df41bc6704cf599ea33827decfbd19c141ee041907a9f1f2fe458e84491f1d479e5d58f7695672acc24591e69d87378c5f589f1194638aa755cdc30df22a8468f8d2318923aac6b74ea39b86285c82e8b48993b2d146cf4a9b92623e1a755cd9518e9458e5fe85751bf529065e18e0896232c445878ef0a2b315441578d4495572f0c55b8d7f001227c46a38b691556390a8e7cdc31312368a5a3cdc3028e3dc2855cc8b1b86051c67b90aa9db7370c4c48ba9126a3a0c5468f769aaf2ddc0608083142a3a0a6dfcbe7021237f2673c4dd1ed131463bf8abb18a12afe65083c10fee08dc65c9061157e06cc7f94f4f9d5a3d3a5aecabf108e33845ae8a711faa34645a18c411126325a5aecb7d16b92d565e38bc516a92ffe5ff8449195d44b655f912d20c134f66c88d3e9f6f32ac6c88fb69963139c27b8868987b17347568f4e96a733dc6e18147191632ac8038c7ca2c3370c4c49160973f2e7c0ea8b52965f2c4c6fe4c4f85a6313a6e1cce11b8613ac53a8b2f126e30f46588d3d19ce30f465883bb165e24dc0a18dc314ea36fc55f83c119423d5c5fc8d571db62d8c3c285bf0e5a30dc7a68b47196e473c24d8dfb22b229048039162a2b336fc7559158968f370c61e8cb114ea2cbc49b8edb16c60eec3c28c3702fa307c6ab8dbf168d34f669e8893192d3b6e61e8d5717f2339c6588f5709023b6c27b8f4d1536327466f91169db7120461e8d5717f2339c65883bb165e24dc6e18f571d223d3454d8c9d19be445a54dcdbf1d562a6a61ecdc314ea339c7ab8ce109d630f476d841b177e3a8c35088931d853a8e69e8ea319ce338468a8b2f028636fc6768af519d63e5457a8ce11a2a2cbc49b8dc314ea36fc55f83c11942360465b849b1e02419460f89bb19f61bac2278ea9000a2a9c54d5065957e0f046508f95196e3c0424d8d8115ea338468a8b2f126e370c53a8dbf20ca2afc1e08ca11f2a32dc780849b15ea339c6708d1518f6338468a889f09362bd479b88b71c4131ee6a285511e9d419667d88870dd6113c7548005153634046f14ceb99be354c5f58d7f13e22da467584811482401c8de8c8105d2239c8328fc715453a8e7a6838b1d863a8c63d8ed7123e29a45be8db89d532bd46738ea91a893e562758ce1187a3b6c5df8dc3083629d408a89131f2a375476b85ff16fa404276dc4eb19ce338461e8d15165e24dc6e18a751eae281476d8c3707162a2454686a11e9a34f46688c37157e0f046738c2f022a40347538dbf0902443c0028a9b1a0240da668ccd10e5a113c375819b1f5226742508cc1142e132a668cb2f126e370c53a8cd1089e307c4438a431b862cbc49b8a7519a2113c443817d183e2afc1e0900d028636fc6508a41200e398c5a38d81196e36d467d8f0117fa227c6fd8f37116e3882521ca4314593b6e2758ce1187a3b0c6e18b2f126e41b42758ce719c230f468a8a751b7e3d5c5028edb090213ac67088931a7a443c54d84eb19c2224c69e8af509022afc1e08ceb1b0236d45fe8c9d000a340481b4edb9e9a16fc3248bbd14d23a8c63d8edb0762330450b84ca968f339c6768d53220631d46bf8c4d20e9334655f83c1201a2cbc0a18dc314ea339c61886eb1e9e154466886d11e6e3ca46d988b7168e32846c08cb71b6a33ec44f89bb1122395c8208f5e968f33ac6e18a1706de2d1a668cdbf157e0f046508d451e02290c6688cb71482401c6da8d531e0a2ff45864ea79a8a3aa62a88f4e9d872ed459789371b8629d429e878517062ef47618ea91d4e3ea435f82cd1e253b0e5c18a750a7a3b0c1be882f1f2d33ae66f9116965f339c7ab8ce109d62cbc7a68ceb174243fc6178481022a224c69e8f9d21f22c027cecd151f3a13ac67088931a7a) (ReplayFast.packedGroup 6 0x307c70d4d959f862d6c60f8e7914d2113a78ccaf51aa6370c5628aeb14ae3aac6b78b5b16ee307c227909714d2369450b8e789d3b3ccc5508af91e9e2c7c8de8d1918822cac5938b2d15d6295c61e849b1d3a30e467b8cab1a3e312463a8f191b2a302c89e8d229e332a8424d8a9f153a39fc6b78b0d000a3c6464c8fc715a544f65628fc29873399c61c8a57000a3cdc68088b7227a33fc5f58d7e98732c345cd8beb19fe203c61c4aa79aa6370c7a786d1163a2cac5938aa716322f5c5bf8b0d0dc6401466b8a171cf12c666a98b1913f22a9c3688589111e0a4c7a78b1f237a34646208b1d16562c9c5968aeb14ae413c3718ce91c4a2c3489e8c2f19922f9c5f58cff152a2d4c60f8e5b15a20eac6c44b19954e223c5958b2d16322c747578bf71aa6370c5508e671e9e1b4450991bd18862c745958b2717ae2c347eb849b0dc640145fa8c3f145e366c65b859b197233dc88c8481222e32ac69f8d1f1976368c6b74bf797ee413c3718e26954f3d3c3688a130b122c7c8de8d1918822cac5938b2d15d6295c61e849b161a44f47f58beb205a33fc74e8f2f1d562a9c5a94e9d81a6313a827cd531b8646f46218b1d200a30fc65b904f197144f657a83bb101e03b460f8e1aa37b2c7452b8fd51f6f3f2c7548af91f6d3aa659e8a6114b63aa2802cd531b863d4c8028da499172bd41dd880f0f0931c63fd86d11c122f7c5864ba7a1be12045d38f80a00b316465c51119b862ee45bb86c70f72444257ccdc314e2120457c4a9595ea14f454a844e97b734fc88b51039a22370a6fccaa10b9a1a8c5824d819b02354a8b3cdc3142e0dbc73c8b7922cd337e57a8c3701d9354e6a98cdf1bf2337c881911721be23fc7b851b197b246c25e9cbd317b528de51b8f56a207337c6a9910321be02948029116a207399c5508d5319be32048818c71191646f47338cdf1aa63dbc5d9913d16f2285488b8e9d1b862ecc54591229d3b203c74e51bd9976452c6d191bd202f457c5e190170021287e6508b410782081c5a24e9da1be370c5c08e9d143e3a5c5338d5b03b229ac7494df9974e445a8a4ce672291354e86f8d5319be445c6fc8cdf1546440c88b910b13e2369c0048f2d1e4a316c0bb8e390f3e0cb41d18be31c6a39a459c8dad15c616bc58a8e049b5b437c550832d15460e8c5f1817719be440c88b910b13e2369c6d68bcf1f6a46f45d684811ee537e66c28c80a23b193c35c84c11b764474880800906aa26946fc4b15962a24047b24aa39542440c3cf8cdf15462adc86680091a8e390a866d0df222e43346c28c809c73440c66f9117221600246a39074a217437c8668d851901440e66f911715423ccc86f8dc3220631d48858a0f1bae38e439b87af1ee23e0c4f590e89edb399c7b68f7517562d0c7a683350a823ef2885ccdf222e437c550910b2206337c8088d531b0a3204866824313e22da46d39185179e44ea808caa118ea0f842268cbb18e2322a885ccdf222e437c7998aa12206337c63a91bd141e442c6388c8b21de1cdc71c4dd59e66285438b86971bad371e5a18f4c94bb2a845f68d7d1f9d3d8e7b18ca116820f045908a5d14c2371a5a1cb431ead3b5e68a8c231a062eec7de50bd9542289c5148fb09a13370c53c8c3720ae0abc5a285bf1a122ef485e4c7b9fe6370a553c48119552a6e799817d147d2f1e55d8bc71535416650c8dc2946f28dc68c4e959a2a09ac6114a37988a310273eca831cf93c0652c916695832cf456050659eae419459b8aa11b863d5c61386e305d23c0466f91bd16ee445c82e8bad1692350c6fa8a371d2936ae3d48daa9cbf370c53886c71cbd4196368915920ca08d47375065a0ca1b448ac9059154e0f046508cb71542370c652859b0da239bc5fc8f8f1bf63d4c83c8cf71cfd2a9e59e8b2120ae296c5308fcb046a32ac7c78cf70b36364453c8ea9942e0dbc38d50599b861b448ac90531b3632dc2cd8ca107822c8482b8fcb17f208d46fd8be72155419666f911715421b448ac906521be2eb482c50659cde284c8de4f019b86360466b8f95194a32dc2cd90531e0231646e14f019b6a0f045908cf719563f2a7caccb916fa34546508cb907822f045908a5b1a0533ae1b18dc295eb211c6e14ced9236370a68ac28b1b853d8e3b48dc2967b10cc6e14e679312370a8cac65f1b85437e0a38dc2966f08346e14f338df2370a68ec4b31a392b465508d1f18922d6c63a51539a0236da68ecab91c5930961ee8abb1afe426461286c2a1332c7455d83dd2131372e5f585b11afd40de30d90369be72ec404480eb1be52ab65568e0ca1df2a8429d8615197545c65be8a0f22e1409655d8bc3229e40943bf90ef23352c465f48fc7157a13047fb4f2b97d235fa698ca751a613e2655d8f889e33001464c84c1157945f663e8f0907c24582797cac521563f0e5508b811b861be48a58d1f14b228546248c751f863a4c3d78e389bf32a841f98df922a2298c797501b9b86246c1f98dbb0012351c69289f116d235d47228881183e309c6038a07140a30ac5188c0b18262d1480d8dbb13e22da46ba90610c9e34941f980091a8e39144408ac91c862bac260917d19463c647958d0106aa2fa461b8d29162233844b38dca962330dc0bb8b2107e62c4280dcdf7203634748a983ac9623322482b81950aa22c445684d1d9bee)))) (q (q (q (ReplayFast.packedGroup 6 0x310c7e78b5f1b0a35f2648caa1205a33fc6488fcf17ca42aa621cc9117d237547e7504b8f06412a5accb4d1e120f845ac4f01976634fc7804f8f9f1e1b442c48f4f1f96310c8328c3d174e35f46558cf70b3632946cd86c71cbe31645ce8cb90a6e1b8c6c18bed173e0bec70d50658da2419424d8d449447288c0108c449f1f3d3c7c7855120ad437e0e6880f146d2e7e7e890bd1ffa31d259bd02d205e2d7a505ca7117023fcc4498a0b18620b347494df3966e37ca733ce67173d45c68b88dc29a632bd46985109a1be44227d2cd531b862f147e5891b05163e941e08b451b262d1448d90b912e22bec6f78c371a51364e7a98cb905ca364c6f74e9f967a3a7a835caf520d5376e6768ddaa3cf399c8f34d579aae370a8f0cf3323c136066c08db501ea202c64e4db59b6a0f0465489c5168941ee83d8dc299632bd46584f73a1be3dca64bcaf5192d40be733902ea13b425484e4d9f9b3e360255acf331569428e8518dc295432a8465d4e7f954239fa565ce6715952b7e7338ade99d733ac527505fa0be370a7dfd0df1f7d47268e48dc2a0d341a46e14d159a2a36e25a4cb491b85414e8298dc2a25744ac6e15119a232370a646cc8d1b853fce7f98dc29d232bd47484c5998b2370a50cca191b853f2686f8fc89adb2cf46b6505da0ba370a688cd111b852d667998b589ab335646e15007a1be401a897cf3315ea44ba836caf520d9449e8938dc29b0b437c6c24a47966e291a64dcc9b1aa541268248dc29ac7399c6b150c39e66430a898cf33226144ce6c08f3322653ff67fe8dc2a35333c46e14fb195423ec28bccf3322f146ae8d58dc2a127424c6e150e9a126370a53fd0df1b09437673390dca2b7456c6e1510da1be4432891d1231b8541de83b8dc29c6b41e46e14fd395ea43f2818ce67206142de85b8dc2a12f2bd484b50a1a142370a81dd03b1b85416e733905aa11b42346e1504b9e66412a840d0811b8540ce5509032a0cf419c6e14d07a1be361273cce791b853fb67f68dc29f273e4c6e14fe59fca370a741ce831b85335e66b8d52999f333c6c051479b6a36026d7ce671b5d321e7a98d529b4b36946a94d239542348a75ccaa11d712c165508b0499f733ec6c04b4d996e354a68fcaa11a3d320e5508c829f9f2a847e74fcd967a3f3261acceb1869402659b90089a872cdc6a14fe9967a3fa2750cea11b853a4e7498dc29ff73fec6a94d4b9e66352a51fcf33147d2d3e7338b4e9a9f2bd46a74b6395ea2d8a6add0df1ab5308e68a8c22a32b46545a64f83a1be3e0a7c0d0df1f012d967338b649eef399c7bb4f759cce3dd28a4d0df1ee53dc686f8f709c6333ac7184f6f9cce3dba572cb3d0459387659e871a9c0733ac7014d039a2a340a6fbcced1bed37d659b8df49bd734546f54dbd9a2a36f26f3cceb1bcd38ae57a80ec9da32bd429e4dd999da37626ebcf331bad335659e83e498632bd43c24d3995ea113a6e7cf331b9d31e67998c789b332bd47338dc317662e0c3c28183059a3dbc7498b9314163e4a8decdc31aa62bd458e8f4f20ae2be44e08195237a2bec1c58bbd1cbe42346cc8c2f112641842a88d391b8630c47a78b1d20ae46f457d838b1b32224c8308bbd1fca1f3c614908d032a270457c82d319aa311c7688cb9052e30bc44990610aa22ff42ba8ef71e6238bc0d08bd71c553b467338aa1194a3c242cd8adf1da232ea69ccd9b196e34e477b80a916821bac70e4d399542399c2cd8355222e3b4465d8adf1a7e2fac81b4d9995ea370c58e8afb177a2e0452b87851f260b345058d98a37b399c58e8c3120ae3d3c0ca89c115f2295c7e591bd1afa32ac7688d391b862bd47e58ed1237a329458e90571e9e06544e08ae514ae323472f811509ce425c8308b930a7a060c3759149186e2d0467f8247190d34e66cd82d31a7230bc44990610aa233547988cff04be1e448a38d0716be3f447e986891c6934e657a8e6715420b4c85e89c11a722bd46e18ceb217a29fc26e8cd519ea41bc5dc8ff30a7a1e145058697059a31d487491a91c6202247e84d3999fe1e448a38d070a7a1e145af8fd10d2e060c63a8f75203e405c69c4e358cd638d266ac1950aa230f45f58cd5206d321e26e8c871bc546f67e5859b1da130c66c8859b18623b447e54c319b22166c6188aa119ee31248de8d1e98632c7471b8c310d2e31d46a9879f1ea62bac60f84e70c5636945a08e2d1062044c62b8e549863354c57a8b1d15f60e2c71b8b211ea6295c6a7853d18621bac6178c891682298c6b989c11c813b4667b91bd95f232aa720c0a91c8241842a887bb022d334e73387911a0d2c7652b8b1f150a2c746698af51aa62a8457c91bd168a3d3c58e8aeb14ae43f460f85bf09ce1a5c3158d911ea636945a0859b05a6143c1238cf71caa315c7168ed099a731047db8cd2a37b2bd45428b1f163a46f4830889314ae325c6208fb719a546f66a98d1515422c7458f91bd1886346462083bb154e351c57c8e9d1656309c17486e3200a335c61f8d9b196e166c65c8cf717822dec655914b1a3e3c62595caa11b862bd474e8af9154e351c7a78b1f237a346462083bb17062cac5938b2d15d6295c61c8cf71956347c6248d951a8e2c7478c8bed142644fc7e34d959fee452c52c8a1516f236546e18b27165a2bac52b8a1322823cdc63a88b72076) (ReplayFast.packedGroup 6 0x19ac19691871e6e33ec7f589531fc52f9668f8c4918ea283c5e191171a0e28fc6408be50cd60cb4693809d19f5430e5a690c31a7e414c88b4f8d990e347c6248c75141e2a6a8f3c44d23ce36bc0108a36953f32946918bef185e2a7c5cd8bdb1a3e312463a8b911f1a2d3455a8171194a348c5f78c2f153e2f6c5cd8b931a3e312463a8a7f1fee2aec5e18f99200646d4614877f1b0a0f048a39171169a37e4507864f1686352c7a64df99c120c7c6fc8b4319ea3f947a64f8d941e1b1c73c4ab59a46347c6248bef18ea283c7fb8a7f229e3f1c3278b43156a3d3254fcd1f189231d46b18d3f2292445a5f7cff714fe2f0c6058bef153e347c6038ab722be2b3480b86cb13f200440db8d4718523e345b48f1b20aa29fc7fb915f0022328c5b489f91d661b2c7738c8f153e351c80b8f8d1816301c68f8acd0f3e2f0c5f78cc715ca2fb45a88a41155e04b41748c1b163e2fe45948f67151e2f847e28ae10b5e2c2c5974ae5998e29fc7fb8c0b180e347c566879f194a2b9282acc8707ba1dfc49890551982392c77c8a871d3e317c7748c8f0f3e3f2c2598b470782451c5be8c1d15622abc4ca8d9f1bc22ac45e58605160e2dc42a290ea9bc3378476b8c650a8a237c5f08ae115d216bc4518b3f15953b5e5b88c151dae13c44778dc69983302c7fb8c071a3e2b341ee915f0d962fbc5e18ab70f3e405c4fc8c8f00223be482a81b71d3e24c46608ff722be1b2c6058c071a3e2b341ee89310efe30a47e58ef9150e42ac1e0914706b62df476b84590a7e371a660cb4d096633046628ab1155e466c6e286051bc23f148758f2115c22cec2d74cc1a2a2298c75c4acb9ca22bca60ed151157a3ae44a08c1d1d2141567fb915f1816301c68f8acd12621dfc0088b6918522fb45208c270c9e2d347e590ab0782451c1ad8b7d1782340a855cb2121562d1274fc69d1df2065475c8e9197962c6c5764ae5942e30a47e58ae51d223a7c82a83c101d23fea572cfcb1d220f0453a8a17185228145728b4321462b2c51b4ae595ca330417884a11e8238747e58e91078229d407482a1228e3fec5be8d1519ea2b2c5414e1d9e9a16fc1b78cd495cb29d450b8ae51c3a16fc7fd8f7b1e992b2e5658c971a7e02ac88b4e9198522c8483090a315f628dc15085c707763a445a25055910e4154836833720de371a725ce4b15fe30bc07f4b47a0c2428c57d5097910e4152556c4b31c121fec6a38cb5155a3922646cf09188d29fe6918d1f1ade29fc62391cf1e1129fe7fb8ca51d562adc68f8d6f1a46473c69f8a7f190232346179097175a2d1c6068b771a863f9c3cf8c19184e3f2c2598d1d1f5a313c4fc8011191233145908d5119360a5c6c04fe7990e285c1b78b48a12f414c5a64c8da39e34fc6469116a00b347c6248c75194a166c56284c10746452c6b78fe122fa311a646cbad1ee52dc62598b711a392f6e5d78bab17b53b7e76f8beb19193b7e76f8b211faa42ac5a290951afe27c46518edf1faa2c848558b45212a2be48548cab19ee166c6528ead18b232345868cb8991b32348304edf9dbe40141958a0f1b9e13d484b500598ea42f457c8d7c9d6b134c1f38ce09dbf306476f8eb51faa2c8480d8beb1eb642ac5a28d97001227c46a38ca31d5a3164586900515720bec7f38ccf0dd61e9c84b4b0d97fa1b8c58650ab822a139c53890939fa63b44658c38b146d406e64690609d6b3ad464690609d6b42a475a901b13e2328c0048d471e562fac08a8ca51b222ae47a78a7118b232e45fe8b0d0dc62d142738d390dd62d043498fe69d6b166c67b8af91955406e7958beb1afd3cae30d85b119c13b7e83b8b971cbd2d8e53a8b631da228dc59e8ede953b2a7c54e8be920c23d6c7958aab0d86406c75a4a5d98f2416455050a9a152323483050a99a3e31247e58fd517d63d6c8548a5d1ade35fc55589f118ea2da46c282e91f8d42a68a58a1516f21b1c73c4a5d9c6a2ddc08a8a5d1f963f547ad8beb164242a457d8a37163a0eec6588b451afe1b0c54890c7054211248494a5da2224182849d14b190e285465c835b1cf142a65de8e5e95a3347c6248c7515722b4273fcb9b141e39fc6b190a914ba424a73fcbeb17ce2fb45cd8c0719fe39fc8558f731d5629947974e7f97d633fc8168be717da301c6558e7f1d563ff45368f2e94bb0f842d28a5ca1532ecc50790a914ca448a7ddca291f752b7e7e58aa11f773f547dd8ade9b0b2d146c2879119221a5c6ea8a0f209640b45508af9195532465a28697141e32446178a711a7213d46e74c91968a36141c584f7146e2c8434b8b5f0f2232448978b9f173a2fe47a78ce11cbe270481b8551032a00247d38f311b062d325cfcb451b0a0e2c27b8a3716421a5c5af8791192230dc8978d7f13e2328c6fe8b9f1d86309c6bf8d0114c2296c52f8b1d1f223c941ee807f1ada321c65c81b31b793c9658e8d7f1a023e444f88ca31bfa00243618f2506aa2bbc54f8a9d1d6a0fcc0bb8f4f14e23edc4e08b1716261ea430785af1c022b845f0906517912e7e67085511e9d360e0548f62a0cb13047784ec39bf63b0c0d08cbd1df136165078b450d2e29c471584f51b9d3b0e30d8ec2997b16c465e8dca96bf283c46a8dd6a25f2d14830869720de224c8974c4386de44aa5f1cbaf05aa3dca648cdd5141e412c6488be317d2)) (q (ReplayFast.packedGroup 6 0x17341698fd5215e3846708864f17da17341698a2b196a31c2708cf37063e0e840638e111a362fca79bcf3722b2284c59251ef86de3fca772cee52296285452c8ff708d2347c5f78ca107823d3c8f78d6f1f963f5468c8b211702270476d8cff1be639143658c8f22a230241d181e115aa32a457c8a71188e3a4c63e8a4b021a07642d79195032a240c6204df3983e034c5a28d5714e23f4c51b4b4994f22ef43248ea09dcb2fbc65083c11dca3d3c1b78d1f23de35bc50b8b489dcb2adc5f78ca1078228bc5508ac51a3e3d3c8f78d6f16ee0b4c7e58b210f3e270476d8e430d9627e40088ee51dd245446328cc5181237cc5a185cd15f2445c69f8d91096646d45158dc51972309c24d867b182a2f046818b451a6630a48de87a90ad63bdc2878af29be72ddc65083c11be62d147bd8cb903663fca8f7cc071f9632841e08b211a3e302c8f7915f159a00446148b691c122d0c53890a31126291a8f7cfcb19420f045908ff722962964260846922a247bc4708b451aea193c5a18879141534762598ab922de3472704cbc317da193c7044a47992e28da57fcfcb17de32841e08b2115fe32228e7cd8518e9310e5dc8c429db7347c6b78edb239e348a7c6c3e1089a2a825f7cca50b362fbc562914b142a2de47c68a471e02309c6468f0917de2b148a58b79142a417473c4f09988e3c2473c902f158a452c5bc8d1f045240248b08b591add40be5a28f4d078232942cd8edb203e31f48178f57144604b4327914706b62d325acd01f18f9288e5118b42991b347c6248c7517de2b148a58b79142a39e482e8c4717de2b148a58d1f1e120f845238dd51e9a32346b78f01142a32945ac864f21d22f6c5a14f0197de2b148a58b79142a3c045a686c71cf13c065238f8d17de2b148a58a15194a3c0468f917d09662dac6b7914917de3e348be8a47096611a4562914b16f2285468f8e79182a39240088b69198a35d46a88e0d1ade2c3c83d8fe2a29328248a48d1f1ade28c48148edb17523ddc3c88f4ca29334fc88b914916912dae2348d7516d639228bed17d148e2fbc562914b1a3e312463a8dd5168a0f047c68a1522662fbc562914b1a3e312463a9005148e2de450a8e791baa30547f182d300ca383421283f31df945f668f8c4918ea2fbc562914b16f22854652859b22fa311c82e8e78948f2fbc1f98a47098231ec501831f11c245445318b0498f72fbc52384c118f60fcc7c68ac5229632942cd8d1f18922d3460c8d3f15fa311c7578ca517de2b148a58b4d1f1a291c60c8d3f15fa311c68f8c49203e2d6463a4eaf98fa45f48178c75186e2ae417d8a3b15a20ba418c81ed0d9627e400881b71a8e3ba47578c6516d22f4c7778aff13822bc477880a915e63394633802d1dea40aa777ceef1d723e1458d8bff1d2240ac74f84ef091639d277ac05b1de92bf62038afc9833414c88b4a4798f62fbc6528d1f1ade291c68f8c491ade323463a8f8d1412347c6248d6f191a31d45f78ac5229628545a489f91f1a22ec60c8d1f1ade31ec5f78ac522962de450a8ca51e0228c47e59149188e3c248148edb175243746fa8b211822478c64d4a47969a291c69f910d222d291e68f8d6f158a452c5188a4720520e5486e4c8d97de2b148a58d591fc232328a4cab9182a004466289f918ca1b2c7748bad2292448c6178a571b8a228c0898af298f72fbc562914b142a347c63d8bef158a452c5bc8ca51a2234fc88b9049169a3e3482c8a150fa2280c3fd8171196a3ac46298b6f1fda39e48ad9147182a2f6c1e08e0f187a418263dcd6f06de2d22688cbef158a452c7c690591a3e31246888ac52296416468f8c4918f62b1450c914a98f72d3463d849b158a452c5bc8a1514623f2c2348ab91c9235ac55286cb13f200447758c5316d22dbc6ba90291d06420461491471c360f048578fd498f7440c63a4d119a2231d463d8a19169931ee55c8469158a452c5bc8a15146239246b586cb13f200447758c5316d22dbc50190291d0642043c39147078231ec8304d1197de2b14688914aa0b322ec82c8b4c9f1b2fbc562914b190e3e3450c8b4c9f1b321c5f78ac52296329468f8c491f1a35bc8d48c7522ce034c68f8c4917de2b148a58c871f1a35bc8d48c7507e628c47e590750d963ba462f8f5f208a3a8c6238f0920523b6c54b8b211b5d459e562914b1a3e35bc83d8f4d1db634fc8b34daf878233ea76dcd1f1ade2b148a58b79142a28c45d490291db636bc51b4f8d97de13041f98f8d140623848a88f2901a626ec64491309e532fbc7c68a030ff63ca47af84c107e623848a88db31a8e41d48228c892263347c6248c75190e3f2c59083c1226233ea822c12120893e366438bef194a347c6248f8d190e32945f78ac52296459c6888d3e9f1b31d47c684c107e62b148a5905f168a3d341e08b3d158a452c1e58cfb152e28e47464b3da0ea1b2c8a88c889f1b34fc88b8f8d14622cf457a8a71140e28146638a1706de16fc1f28ac121fa19244b88e7c9f1b2d147a683c11f1a41d41e58cfb0902425a7c6c4c107e61b2c8a88c8897df348c5f78f8d1a3e31245f78c751a4632948618a9f14fe3fdc5f288bb20492f9653f8d1f18922fbc63a8a0f1fee348c652859b1b0a0f045f28d3f089a358c7338d2d23c221fc82d8b9b17b6311c7b68c37156a31f432787fb063e) (ReplayFast.packedGroup 6 0x2fbc00489f11a02351c5b4915f162244747fb4a6d9b7642447fb8e3716522b328a9cbef17d22aac8a98ff7223a44026cbc1b718b6339c6cb8c4116863fcc5368a69192d34865f790950fa236dc6908b109ffb2fbc7e58fd51a3e31247fe8bef1f963f5468f8c491f8e31d48908d6f1fae347c7728c491f8e31d48908d6f15721e7c5f78fcb1faa34645908b1f1882372c58e8d1f224235bc55c8c1518ca33ac58e8c15236a0f7468e8cd699d7452c0418b4505f6112436b4dcb93f21b0c7238dcb05f62d0c5a28bb1112633aa7ebcafb1c6e13746268b451aae03ac5504ffd9ffa2fbc7e58fd51a3e301c8908d6f1a9e2d1484a82fb189a2b4426e81771a8e38dc7fb8fd717b242627fecc75141e3ff46c28d6f212a2e548a58bc315761dfc8764d4f81d6353a626cd1f189231d45f7909505f63da46268ad0a2432ae43cf8bef1f96469c5f68ac909ba27e47fb90031c6d3f1e5f78fcb1faa347c8778d851ade42545f48d7f22a61b0c4f884af16d23f1c0f687d119ad3f1e5f78be91f963f5484a8fc722423fdc56b848b1c3e38dc5ef8f069dcb0dbc68f8c491dca31d450b8b9515362a82772cd1f147235bc7e58fd517de2a744498c4294732ddc50b836f1cf1335683a8c1f142e33545f68a39156e452a658c4f719612fbe7e58bef19420f045908ee51db62bfc8888d9b1a7e445c68f8ee51ade2eb42408f72a2232fbc65083c11f962c847728d1f1ade444468f8ee51ade38d45f78ca107823cdc5a28fcb16423b6c7ea8c49215e42ac8d58c751a8632e43718d3d05f62ae485a909f1fed34f669e9053222d44468888b429a872ddc3c7835b1a8639e450a8aa0a3572ddc87791aaa1572e4c72f4f379f962fbc65083c116423b9476d8aff185a3cdc69f90ab1b353cde57c911694bb2ddc6fa8d431a9f020c5504fd3983e1a4c7e98b41146e1bac6a74ee595fe3f2c5f78ca107822c847728a5d1b363cdc5a28b6314f216fc240909296c72d8c82f8ade96c734fc88b4bed8f3e390a638ca750b7e3f4a79bcee51f962fbc65083c116423cdc6388bed18862d0a638cf3717de32841e08fcb1faa2c847728d1f189231c463a8b6319120dbc895911917722ef465c8b4315f62c3458e8ec49e6f3f2c5f78ca107822c8479b8b431dca0dbc68f8c4918e231d457f8a5d1b36285c73c8b791f7e2a825cacb791cf13cde7728a1706de3cdc73c8b95172247240ec8f709e6f2fbc65083c105d230bc7e58b211dca347c6248c7118ea322479b831f17da2bfc52e8d9b0b36445c6238d3f1f1a440c8b0914b18fa2f0c3358e1e96c730dc8578b43112634c2638cee517de32841e08a75180e285c6058fcb16423f5468f8ead06de3fcc5a18bed05d242bc6388d4720ea307c17d8cd516c630a45668c2f1fee3cdc18f8d7494bb3b945f78d1f1892297463a851b142e3f2c65083c1164244b45f6872d18b2045465c8b63025a2ae48a08a331fed297652e8ee595fe347c6248ee51b4a36448038c75141e414c36391171cf234fc5c88f8d21d1401e57f8ee51b4a3f2c5f78ca107823f543cf9007185a3dec7fb8a4103da35d48a087fb02e22bac6a38e45183e287c375901b022a34e48578a73184529065f78aff1dca36948038f7b22962de450a8cb906b639e2611ca9115f53dee603879f18163f2c65083c11642347c8af8acd1ef6004461482a119722da457d8b7d06b6308c613845914822fb45a150079f962fbc65083c115fe3b948558da49dcb2bfc5f78ee51b363f2c65083c11642347c6249007145e2f0c55d8aa11a0e1dfc7c48f9916d227e48af8c751f7e2d0c1748e7f1f8d341e8038a2f15fe2fbc7728d9b19420f0468f8c49168a361456f8c751a7e405c88b8d0719013efe7e58bef19420f045908fbf17b6381488b500795fe2fbc7728d9b1f9632841e08b211a3e31247fb914b142a401c8a58b791fee0fcc2608aff17de3b946cd8fcb19420f045908d1f189228ec8a58b79142a2bfc73c8dcf03da335a6e7cbef22963fdc1f984c119420f047e58dcf1fee13045b48abc9b9f02f428682011b9e112471b805b170d373e50a8dcf1c3246240908af2a3132de450a8e791b9e462251dcc751476324c61382e903da2afc4fc8011168632e46548b6917b62eec8d88cd71d2a340c51b8afb1852191c85d8c371bcd401e5a28d8518ea28ec80f9007169e34fc88b8fc91901401e5a1812d1972449c1148d3f222e320424090069b9f307c4018b231b9d3b967728fcb19420f048558a2f15422aec5e18d1f18921dfc7cc89f922be31e463a4ee5a29628545bc86c71cf12bfe7e58bef19420f045908d1f18922bfc7a782d31dca31d48f789c11b0a3f0c3e88e1116863efc5dc90db1a463fdc5e1913b17de32841e08aff1dca347c6248c7523de3f0c7a782d3138236143e890db1fee2f0c5b48bf31426364289dcabd1f8e44ec4ca8b9b1952479c6238bf319fe31f46c8874b1176433c8128c37185e380a509c77f1f112fce68f8c491dca31d45f78ca107822bfc7e58b211f8638445a18fbf222e3d3c16989c11b0a1f4486d8d2317b638168f38d3ea1b713041f98e0521b53f0e68f8c4918ea35bc7558ffd158a29b47e14e1199420f046c28fcb1faa42bc73f849b1e9e17341698e10a3df32841e08d851a3e32841e0836f1ffa35bc7e58b211e9e47bc5a1864f17da))) (q (q (ReplayFast.packedGroup 6 0x2d5463a903111562ab26adc2d51ab52ebe5d782d51ee53e065d782d51f01414e8298e5f172e41da829d053022a29c476f8b83205a33dc5d98c8b0b3636445d590611a063dbc3c881cd168a28dc5908a2714523e3c6a38ba71afa3ec45ad8c75141e0cac81d4f6f9dbe40b453881151b312eae5d580f91ede060c6184d03822a29c461b8d031da2415c27382af168936fe34c8dbf17ce1a245e88daa96b72ae417d8b5a9783040c51b5053980e414c6554d03986e08d45a28a71022a139c7684b7d96fa06cc5e08d02a2b3126c8ac4c07980e452c5628eab17de3f2c1e08ca11a3e31246038c75229628bc5508c79169a45fc51f8a8714fa29cc61b8a8d1b6e27c45b48b111c121f448514a7394e6283c5c08bb51d2632846438bc3157631bc7cc914718522efc7504c87990e0b3468d4a87947e45fc7e583c11942347c6248c0718ea452c5438a3f1f960f046508d1f1892301c63a914b145e2a8463c8b4d17de30dc6db89f116d22c4470487d11e9a2d0c2e38a36950f2a1c7e583c11942347c6248c0718ea452c5178aa118f22d345f78be9229e1f446438b1120da34c43fd8cfb185e32d44dd81131c152a1e7a68a37150e42448018ebaa123321c1dd8a751a3705f47154a3fa29628bc5508d1f1892301c63a8a0f0d2e28fa8bfcbef1f960f046508d1f1892301c63a914b145e2a8463c8b4d178645fc5f481710d86125c5888d1b1c1235fc8488c27134a1f448a38c371bba367c5428cf51f960f046508ca50b3644245dd8c47174a31f267accf50d2e1e0c2228df6974b2e943a58de6a297452c68f8c49180e31d45078fcb078232846b78c0718163f0a6b7cd6f172a3fdc3638b4c9fef3fdc5f78dbb13e22da41aa8d1f1892301c63a914b1baa13041f98a0322a232247a64cf5968633d42698f4c980f3f2c1e08ca117de2e0468f879f180e35bc55b8ff72296296450a8e791c92321c53a907b1d260b3485b8fcb078232847248c871cf22fbc55b8ff702ee1e7c06990750d9606dc7748c5f18b63d7c61d9045186e2aaa85bd0b717d6318c00489f11a8e328c7228c1f19be41ac61791631fd142de53a8f4d168642dc51b8893192d3fa66508c87228e3fec7f44e499cf22adc8a58a1517de3fdc0bb8d1f180e35bc3cf8fcb0782392436589f9002206dc6a38eeb198a316c61d8c6317ae2f645f58f8718a628545bb8b6f052e38bc6148b291d063aec0418bec9f0f451c7c38ff30106449a7f9c1b31fe53e1e26983e71d752fb654390a29cf32adc8a58a151a3e301c6b78b771f960f046508b4d0d8e39e255bcab717de2fb44fc81b71a8e316c7c38ab717da315c55b8bed036e316c4fc879f17de2bbc5648b2d183e30a43658c5f036e3f2c1e08ca117de2ca45928a8716662cc430d90a30c5633ec72884e702262d3262bcc2918ae351c0db8a2f1542347c6038d6f0f3e3f2c1e08ca117de2b245768c3716522c945438b310c36428c0758ddb1bb224ec07a829f169a451c67d8113178e0f2c72a4f879f0e2f5c5ee8d7f1a763aec5938c5c9fe73d347f98b42955741b467d4aed836e316c4fc8ab717de2bbc596cd7f1ed2339c5ea84ef1d762cb457650a39e9a2d0c8518a369593316c1508b2507ce339a603c79f17de301c68f8c0b17d22b245558ab722be2b348d389f916522cd475d4ac99f960f046508bef1fee452c5648dbb15b6321c0048bc514ea351c8a38ffb19aa42027e5cbef1a3e3f2c7ea90951ade3b9454e879f224234945f78fcb1faa347c84a8d6f1dca2a746038be915562b346148b2921462bea692cff7229636ec692817722022b6c0048d011856469c6138d4715d6391460f8de51f493b9668f8c4918ea283c5f78d1f212a35bc77290a91f963f546eb8697013a2d148bc8d211a462d346928121168142566058fc3212a2fbc5af8b45213a301c17d8ad1036e316c6bf8b9b1f963f546268b771dca37d4613817718a23fda5afcfcb16422fbc68f8c4916be31d48de8b9b17d629740448b42a37b425484e8b771dca2fbc55c91bd213a2ae45f7909521523f2c5908c251afe2bec0048a731a8e1e7c8d18e471fa62d328ded14b142a41ec7418d7f1cf246f46148009182a3df25afc69716bd42565bb8ee51f962c847ea8bef1eb642545a18bb1168942765bb8ee51f962c847ea8bef213a2d146ab8f5b17622d0a6abcd1f189242746c28c75168a355c51c8ab717de1e7c57791bd1c8627e40db8c5b1ed235fc2778eb69aaf42745a28b771dca2fbc7e58ff7229605dc61d8a1520f63a0c1728d570d86321c8de8c29197243cc57d4bb1976202246fa509d98163f0c84e8bef1f963f5484a8d191b2e2c8284ecbef1f963f5484a8ee521522c8484e903f20ce2adc5f6506797de2ddc7fb914b142a3a0c8338c291b4a034c559509da13a316c3618bef1f963f5484a8c2d16ee3b9468c8d1f189238dc6208a85163a2a448428ab7054246447c550859fee452c50a8e831852421465788930b8e2f6461a8cb91aa6370c7a9817720f233c46a68cb718ea00240698ff0a13b2fbc7e58fd5212a2bbc6738f69213a35fc71b84ef1fee2f545eb8b1d156e0a848c64ee59f963f5468c8bef21522c8468f8c491dca3ff46d2915321de353c63a8b450f3e42540698d971c89454e7728bef21523ff46d28fcb1faa347c6248d6f1a42361463a915314da) (ReplayFast.packedGroup 5 0x301c79590611f0232aa795cc071e563d6c8168cab1f763e0c5a24f5b980e414c7ad8d9b0b3633dc6558fbb1f062d127adcf5b17d635143618d7e9a8b351461e8f5b1e9e312c5fc820b20ae378c0ca8fa70011312e61e8f4f1a8a15d46138f5b1896415c58e90c7185242826a2cc3d1eb62fac6a280051a0235fa7ddcc071e562be4655902d17d63d6c7dd905319ee166c6cd8c3d1a8a00146808d7e9f77301c24d90531b36166c67b8af919553cae6038f2b168a334c3c88fbb172629a47a79053090232ac67b859b1b3632946be8c2f1ee636146098ab90966313c613864f0aea3f3c5b28f9498272d143c88fbb18ea473c7d88b6516413cae6038b931e9e414c2408cab19ee166c6cd8c2f1ee6126c7958c1321be2c847c782d3196a28aa609cc071e56414c5c98481195633dc2cd8d9b09363d3c6178c131ee62cdc7f586d1196a0b4c5154b93980e2be45c98b2120a632ac67b859b1b3630f47b98a711e9e36641698c370f222d147c7849b196a28aa5c9d0df14e236625b2cb6504522e4c7ba908d1781473e85e91ce9ee7301c7b9905314ea366c2cd8cf7195529d66038a751faa34647b98cab19ee166c6c88dfb188641845f58c3d1eb63ab46208c0714ea2c847b98cab19ee166c6c88ca51886418461e8dfb1eb62fe45fe8e3715f632e46f1906913e232c46519159168931066258e37188231c45a2849b1979312e5f58de30aa2312a53acc071ee632ac67b859b1b2229d47544c43980e3dcc6558cf70b36310c6c84dfb94e2301c7b98dfb20ba33fc5d5906120ba33fc71590df1d522c82715d05320ba166c6cd8c3d1e9e3294715906d16823e4c2878891166e1ea434c8be71dee39b479881a11bfa3bec5fc8dbf1cdd37ee6c8859b19ee32aa5d5c893175541766038f7319ee32aa7c9cc0719563dce5388f731726120482e8f929a8b3d3c6a28dfb0aa22fe482b4f7389023dca850d0a116fa2a02850cc0719ee2be46554c439126310a625cc4b1bf93e0e2408f8314e2095c85088bd18612a0665c8a809c573cac7158b449e57297c11a82af20ad3d6e52f8f5b1e563f52715cc370b7e29d47158b49142e2c841dd8a36942f285c52f836f1f9a34242df82351689297e6038a5f194a166c67b9061175e32aa52fd06114be29c45908893186e325c51b8bb51415297e6038a5f168a3ad45c69061186e2ecc5054b8da05a2be46554a5fa0c2297c67b859b171a30dc4498a5b19722ee45388e311da230c404485bf0d2e095c6c88d5b1afa320a52fcc0720c22ebc6554b8d986e2e345054a5b94b6297c5dd88731bd62e447184c83a0a633dc2cd8d9b052e289c64190bd1fa2)) (q (ReplayFast.packedGroup 3 0x31d48e78f63117631840898fd11ab240b46288c85184e0edc5ae8cb8944f3cac52f90611ee63e045908a2714522be46be9033217a282436589f9002206dc7758c53198a316c61d902d01f22cdc669901f1f9d42f65908af91afa40cc85e903d1f0233dc2cd8ca51e56297c7b98f0d239e130463a88bb0fa246dc7b18c99024212bc7104f0d964240f47c08cf70b3632947958a5f1ee642f48e790331fa231d445d8f631ab2044c090902d1e1a32143618c5b1d7622dc5a54cd39e56418407c8f8119ee166c65288931ee6334c5a28c3516de32e261dc17718752c86795906111262c845388c97146e2ed43508a0a9f03) (q (ReplayFast.packedGroup 2 0x3dcc6cd859b19ee3cac8308be319553dce7b98a2715763cac8308b2115f23e046be8a29096638b436589f9002206dc7758c53198a316c8168f2b14be3dcc6bf8f6919ce2f545eb84ef231e3382816d02d01f2334c59b90171fa128a67c08cf70b3632945908a29144e28bc57c8d7d1f6240f47958a5f1ee6) (ReplayFast.packedGroup 0 0x2be4652859b19ee301a652cca11949301e6558c06994332841e08c0720a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x5040000000000040181010000018000060460000000040401800400000120 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x5040000000000040181010000018000060460000000040401800400000120 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have b2 : plus l z d 2 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 2 = true ↔ _s 1 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 1 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j18.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun a => (j17.mp) (eq.mp a))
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
  have b50 : plus l z d 50 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 50 = true ↔ _s 49 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 49 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j20.mpr trivial)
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
  have b67 : plus l z d 67 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 67 = true ↔ _s 2 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j16.mpr trivial)
  have b68 : plus l z d 68 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 68 = true ↔ _s 3 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 3 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j19.mp) (eq.mp a))
  have b80 : plus l z d 80 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ _s 15 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j10.mp) (eq.mp a))
  have b84 : plus l z d 84 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 84 = true ↔ _s 19 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 19 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j21.mp) (eq.mp a))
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
  exact peel_all [5,8,34,47,48,58,66,101,102,106,113,114,135,136,160,168,175,176,186,234,240,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b4,b17,b23,b24,b29,b33,b50,b51,b53,b56,b57,b67,b68,b80,b84,b87,b88,b93,b117,b120,b121]) rfl
