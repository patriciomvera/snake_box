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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 55531042054213)) (leaf 827006209981051255601953816590)) (.fork (leaf 54663675) (leaf 123709890961617))) (.fork (.fork (.fork (leaf 54139323) (leaf 812149115899509319876720754696)) (leaf 599)) (.fork (leaf 4538777) (leaf 476665144109)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 4358445)) (leaf 45631544647683)) (.fork (leaf 70926889607261) (leaf 112711552966797))) (.fork (.fork (.fork (leaf 53926305) (leaf 53332287348761)) (leaf 119311441764553)) (.fork (leaf 35738356211759) (leaf 118210990497927))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 35738356146207)) (leaf 123710025179351)) (.fork (leaf 100617059377319) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 55450203) (leaf 137997098901595)) (leaf 67626341195803)) (.fork (leaf 4424105) (leaf 124808731320451)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 577)) (leaf 58383297)) (.fork (leaf 641) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 4407791) (leaf 57731139264581)) (.fork (leaf 139103053652125) (leaf 673482904471784551806394269704))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 4588003)) (leaf 4227413)) (.fork (leaf 53330676293661) (leaf 4555265))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 140202699514015)) (leaf 473980461859)) (.fork (leaf 53959077) (leaf 4440499)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 461630923525)) (leaf 53330676293649)) (.fork (leaf 56187573) (leaf 451160662759))) (.fork (.fork (.fork (leaf 122) (leaf 138003542139035)) (leaf 4325657)) (.fork (leaf 86322065793051) (leaf 4292929))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 66524279136309)) (leaf 4407783)) (.fork (leaf 4440475) (leaf 54483429))) (.fork (.fork (.fork (leaf 4587983) (leaf 119311441666201)) (leaf 4268551)) (.fork (leaf 138003407855771) (leaf 70926084087873)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 58384737)) (leaf 131407143362735)) (.fork (leaf 130303739076653) (leaf 41743278143))) (.fork (.fork (leaf 53332690051161) (leaf 69825498701855)) (.fork (leaf 53331750395977) (leaf 441898509007))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 26)) (leaf 1015176725534081272640691126410)) (.fork (leaf 134704738771141) (leaf 4211015))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 140204310323383)) (leaf 70926889394241)) (.fork (leaf 58399683) (leaf 43354087511)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 1178586625400023222798062420060)) (leaf 1158785629363639204299945443412)) (.fork (leaf 53330676293663) (leaf 4587979))) (.fork (.fork (.fork (leaf 48453926946) (leaf 657)) (leaf 54335955)) (.fork (leaf 713101822022495500225963294736) (leaf 66524816023605))))) (.fork (.fork (.fork (.fork (.fork (leaf 1267728283010415679234809266304) (leaf 1257824460501553204927940493436)) (leaf 1143928535060736335292688089166)) (.fork (leaf 4587981) (leaf 18143888236557))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 633)) (leaf 125909315919971)) (.fork (leaf 4555201) (leaf 4407687)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 64328745918563)) (leaf 53332287299617)) (.fork (leaf 4374813) (leaf 4227453))) (.fork (.fork (leaf 35738356211743) (leaf 4325717)) (.fork (leaf 68726792233005) (leaf 48934106603545))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 32, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 4440477)) (leaf 965653078595662189055595044870)) (.fork (leaf 1010214688548219814063071363096) (leaf 4358465))) (.fork (.fork (.fork (leaf 54696447) (leaf 18144022454287)) (leaf 1084509830362490931463398277174)) (.fork (leaf 4210975) (leaf 47782756376)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 4342041)) (leaf 461765157637)) (.fork (leaf 4235779) (leaf 64328208916533))) (.fork (.fork (.fork (leaf 49796268086) (leaf 4456849)) (leaf 136905641074869)) (.fork (leaf 4227373) (leaf 135805324288227))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 4243741)) (leaf 4530727)) (.fork (leaf 4243795) (leaf 135804653068439))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 140200551833759)) (leaf 35736342700049)) (.fork (leaf 4432411) (leaf 1143923699357457876775989264462)))) (.fork (.fork (.fork (.fork (leaf 4489629) (leaf 5021876)) (leaf 4456953)) (.fork (leaf 437334549187) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 66526963769417)) (.fork (leaf 127008023044231) (leaf 708149458509379421723259224078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 51133264076869)) (leaf 99509627953173)) (.fork (leaf 58384665) (leaf 66528440164439))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 46173003905)) (leaf 911196409186092209084383756336)) (.fork (leaf 931005867408065628105368862776) (leaf 54628696190)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 454113813233)) (leaf 4588001)) (.fork (leaf 1079557465668652625655670014100) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 62129856913489) (leaf 136904835899561)) (leaf 673482905652448238364382052360)) (.fork (leaf 100615985488007) (leaf 455858856691))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 62127843434573)) (leaf 4260193)) (.fork (leaf 4276505) (leaf 141303956119745))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 141304224768237)) (leaf 1129071441495734758279361364040)) (.fork (leaf 841863304062539150880236142612) (leaf 452637237995)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 4407755)) (leaf 70927023743073)) (.fork (leaf 4522497) (leaf 58384657))) (.fork (.fork (leaf 70926889525313) (leaf 55024167)) (.fork (leaf 822053845287203943693542785036) (leaf 931005867666333557035696324664))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨(endC h 11 true (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 139103322218709)) (leaf 98416693764227)) (.fork (leaf 469013799703) (leaf 4473289))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 53332555702301)) (leaf 34637770743823)) (.fork (leaf 861672762837928402911926845516) (leaf 1168690358751333830316596068440)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 58219437)) (leaf 141304224555201)) (.fork (leaf 443643552467) (leaf 4456873))) (.fork (.fork (.fork (leaf 4292987) (leaf 4489665)) (leaf 43488321625)) (.fork (leaf 4424161) (leaf 141303956283609))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 67626072694811)) (leaf 140202833862815)) (.fork (leaf 48051224604) (leaf 127005875364007))) (.fork (.fork (.fork (leaf 476933612333) (leaf 4309321)) (leaf 24740957888517)) (.fork (leaf 1223161534459014884902752075886) (leaf 679)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 48934106112023)) (leaf 1109271653573455062324326301760)) (.fork (leaf 52212482138) (leaf 822053845287203942044074016780))) (.fork (.fork (leaf 67626206978075) (leaf 4473223)) (.fork (leaf 141304358985975) (leaf 861672761804897222335639683100))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(incC true 25 50 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 124, 76, 44] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 4358523)) (leaf 48934106603603)) (.fork (leaf 47834058006599) (leaf 140202699579551))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 118211393151111)) (leaf 871577492225609516479488393296)) (.fork (leaf 458543538941) (leaf 4538829)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 136903762043093)) (leaf 87421443301511)) (.fork (leaf 66526426865689) (leaf 4243813))) (.fork (.fork (.fork (leaf 1148880899717676649354309533776) (leaf 473711993635)) (leaf 96218610196615)) (.fork (leaf 4243763) (leaf 4342045))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 53286355050)) (leaf 4440573)) (.fork (leaf 575) (leaf 4227345))) (.fork (.fork (.fork (leaf 56367819) (leaf 4489631)) (leaf 4301323)) (.fork (leaf 4506001) (leaf 4538781)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 1148880900271092483464258256976)) (leaf 134705544077493)) (.fork (leaf 4522431) (leaf 4440469))) (.fork (.fork (leaf 53017886822) (leaf 130307497681093)) (.fork (leaf 5014110) (leaf 55974555))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 120, 72, 40] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112, 120, 72, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131406606491847) (leaf 1163730740281207899548793618518)) (leaf 57088803)) (.fork (leaf 70927023349823) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 29139004465157)) (leaf 53582199)) (.fork (leaf 46734143692805) (leaf 58384719)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 649)) (leaf 114912858317001)) (.fork (leaf 693292364427837485998026178580) (leaf 136904298930389))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 4555257)) (leaf 1168690358751333830316596461656)) (.fork (leaf 55401045) (leaf 713101823203226734181090525200))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 14844950634499)) (leaf 4325661)) (.fork (leaf 44) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 931005867666333557036501762104)) (leaf 122606218076311)) (.fork (leaf 458812007165) (leaf 4465183)))) (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 4260209)) (leaf 4596271)) (.fork (leaf 123709622509721) (leaf 54319569))) (.fork (.fork (leaf 4374801) (leaf 62129722466349)) (.fork (leaf 4456887) (leaf 466060649233))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 119] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8, 32, 48, 80] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 451026428647)) (leaf 4407731)) (.fork (leaf 4276601) (leaf 62128917192783))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 106115557138605)) (leaf 91819355463811)) (.fork (leaf 105015642808479) (leaf 96210421866511)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 114912724066501)) (leaf 46843117578)) (.fork (leaf 50601672770) (leaf 4440565))) (.fork (.fork (.fork (leaf 99513654485029) (leaf 70926889590881)) (leaf 812149115899509319876720771140)) (.fork (leaf 1059748007188411278803332268172) (leaf 4456935))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 443375084243)) (leaf 128106595147973)) (.fork (leaf 141304358985951) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 42145980485) (leaf 58384705)) (leaf 136903762026697)) (.fork (leaf 130) (leaf 128108474425541)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 141303956119769)) (leaf 140204578889919)) (.fork (leaf 57613155) (leaf 4342033))) (.fork (.fork (leaf 57056031) (leaf 127008828055651)) (.fork (leaf 35736342732817) (leaf 1188499817268455151218130681952))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 40266702889)) (leaf 70926889607285)) (.fork (leaf 822053845287203943693542834188) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 4292893) (leaf 4440525)) (leaf 4440493)) (.fork (leaf 473577759523) (leaf 38521659407)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 53331750395921)) (leaf 469282267927)) (.fork (leaf 45636067449) (leaf 139105066262651))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 56924943)) (leaf 55827081)) (.fork (leaf 4309265) (leaf 54712833))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 438945358537)) (leaf 639)) (.fork (leaf 99515801968661) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 51129505521691)) (leaf 4522389)) (.fork (leaf 4342047) (leaf 62129722662957)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 4342101)) (leaf 56892171)) (.fork (leaf 1158785629363652716749034520660) (leaf 53328528777233))) (.fork (.fork (leaf 53565813) (leaf 65424633258007)) (.fork (leaf 99517413531813) (leaf 62129856716879))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(monoC true 17 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 139105067032699)) (leaf 46732801122309)) (.fork (leaf 1119166711812874212685653246020) (leaf 55777923))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 4268551)) (leaf 56138415)) (.fork (leaf 70926621089897) (leaf 440556167885)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 822053844696854088489839919116)) (leaf 51944013910)) (.fork (leaf 57105189) (leaf 466194883345))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 980510172086854270676569718796)) (leaf 62128917192781)) (.fork (leaf 4342093) (leaf 68725987057749))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 127007486189767)) (leaf 58006419)) (.fork (leaf 57662313) (leaf 4571545))) (.fork (.fork (.fork (leaf 4325659) (leaf 66528305913909)) (leaf 4522465)) (.fork (leaf 55530505150469) (leaf 911196409186092210184164016176)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 990414902064898750246649167888)) (leaf 111610833232003)) (.fork (leaf 464449839883) (leaf 1119166712108022117865006071876))) (.fork (.fork (leaf 96210421899303) (leaf 18144022437911)) (.fork (leaf 1010224360840251973481320841240) (leaf 70927023743041))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(monoC true 27 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 4243717)) (leaf 911196408632676376074215096368)) (.fork (leaf 673482905652448238364382035976) (leaf 103915459813421))) (.fork (.fork (.fork (leaf 4489723) (leaf 120406926254107)) (leaf 31339772813337)) (.fork (leaf 4424129) (leaf 4211027)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 457335431929)) (leaf 2431034422976244434814670925645829369170640906)) (.fork (leaf 96214716899371) (leaf 470624609051))) (.fork (.fork (.fork (leaf 4506083) (leaf 140204577906811)) (leaf 38655893521)) (.fork (leaf 4210967) (leaf 4260151))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 4211019)) (leaf 4456961)) (.fork (leaf 1049843277800734667185862017064) (leaf 4407751))) (.fork (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 54499815)) (leaf 4391281)) (.fork (leaf 70926889525345) (leaf 136905775440055)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 4505991)) (leaf 250)) (.fork (leaf 4227405) (leaf 5014111))) (.fork (.fork (leaf 120407060602907) (leaf 4456919)) (.fork (leaf 4407703) (leaf 51132727140421))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (leavePort h 12 (sub (by decide)) [14, 15, 9, 5, 29, 45, 78, 79, 73, 69, 93, 109] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 1049828770395719859609753681960)) (leaf 52229017165851)) (.fork (leaf 1252872095844639916863203786938) (leaf 4235779))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 443777786579)) (leaf 96218475782191)) (.fork (leaf 4473335) (leaf 55810695)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 625)) (leaf 58384685)) (.fork (leaf 139103322218653) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 4538779) (leaf 106115288703129)) (leaf 141302345441489)) (.fork (leaf 635) (leaf 1084492905179650891422031331382))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522399) (leaf 57990033)) (leaf 87420906365063)) (.fork (leaf 647) (leaf 136903762043081))) (.fork (.fork (.fork (leaf 57285435) (leaf 135805726941411)) (leaf 139104127393965)) (.fork (leaf 4587985) (leaf 69825498701903)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 56875785)) (leaf 55958169)) (.fork (leaf 136904298930329) (leaf 4243757))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 1247920940039705221737177612408)) (.fork (leaf 141304358772929) (leaf 127004935774343))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 104, 128] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 3 (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(monoC true 23 6 (by decide))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 35736342749209)) (leaf 40669405231)) (.fork (leaf 4210971) (leaf 56711925))) (.fork (.fork (.fork (leaf 4227393) (leaf 99509896421429)) (leaf 118211393167559)) (.fork (leaf 101716972740661) (leaf 4407707)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 96211495673871)) (leaf 4342043)) (.fork (leaf 136905775308983) (leaf 70925010083873))) (.fork (.fork (.fork (leaf 4571585) (leaf 55531042086981)) (leaf 440690401997)) (.fork (leaf 114912858284177) (leaf 4555259))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 4374835)) (leaf 4342049)) (.fork (leaf 990414902064898750246514917392) (leaf 131403384971311))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 56515293)) (leaf 767577834835439091427274276886)) (.fork (leaf 105015105871919) (leaf 96216999387271)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 117110136348821)) (leaf 990414901474535384244131266576)) (.fork (leaf 95117218521101) (leaf 4587991))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 18143888220177)) (.fork (leaf 4325759) (leaf 762606125262424593148619816980))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926084186193) (leaf 124807791796355)) (leaf 58384717)) (.fork (leaf 42334217707533) (leaf 69827109511255))) (.fork (.fork (.fork (leaf 470893077275) (leaf 643)) (leaf 1143928535577245169356555534414)) (.fork (leaf 655) (leaf 827006209981051255601953849358)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 128107668906181)) (leaf 629)) (.fork (leaf 4407767) (leaf 1193447346517305449837751713954))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 4243805)) (leaf 141304358985919)) (.fork (leaf 1129071441495703231432567619656) (leaf 56695539))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 55630449)) (leaf 693292364427837485998026178568)) (.fork (leaf 4530727) (leaf 133))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 4276569)) (leaf 4407803)) (.fork (leaf 4325725) (leaf 131404458745903)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 1247920940039705221737177874552)) (leaf 99513654485013)) (.fork (leaf 123709085556881) (leaf 24740957921293))) (.fork (.fork (leaf 135805190037703) (leaf 452771472107)) (.fork (leaf 54303183) (leaf 43891023967))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 136904835670185)) (leaf 105015105675311)) (.fork (leaf 4489679) (leaf 4440517))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 4374849)) (leaf 1138976170883411369896696709196)) (.fork (leaf 935920755438411884356153589818) (leaf 4243797)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 827006209981051255601953849414)) (leaf 62128917192777)) (.fork (leaf 53823291506) (leaf 1129071441200555326253214793800))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 58384767)) (leaf 114912858317003)) (.fork (leaf 4522421) (leaf 4374811))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 123709085556937)) (leaf 4440557)) (.fork (leaf 95115071037453) (leaf 44025258081))) (.fork (.fork (.fork (leaf 43756789853) (leaf 7129)) (leaf 1064700371882249584611865968782)) (.fork (leaf 871577492225609516479488393248) (leaf 945862961526514563876414799934)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 86322064891931)) (leaf 4571537)) (.fork (leaf 18143888236565) (leaf 62127843418185))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 460288582399)) (.fork (leaf 53778831) (leaf 1109252612881106658073752371264))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 990405230067978467210733617168)) (leaf 57645927)) (.fork (leaf 123709085573265) (leaf 96217938927759))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 1010224360840251973481320742936)) (leaf 123709890928845)) (.fork (leaf 53331750035473) (leaf 141304358985967)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 4292989)) (leaf 4407743)) (.fork (leaf 117111747322053) (leaf 442032743119))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 1262776220732490710621275799678)) (leaf 4243739)) (.fork (leaf 473846227747) (leaf 66527500738633))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 123710025179345)) (leaf 70926620958785)) (.fork (leaf 58203051) (leaf 42414448713))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 836910939368709853920291733522)) (leaf 1267728283084220674327277207680)) (.fork (leaf 58384761) (leaf 50467438656)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 99509359386645)) (leaf 105015105904687)) (.fork (leaf 123709890896077) (leaf 463107498759))) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 48185458718)) (.fork (leaf 4571527) (leaf 140200686117023))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 85222151577731)) (leaf 4440531)) (.fork (leaf 4358513) (leaf 99513654485043))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 53762445)) (leaf 74225826193411)) (.fork (leaf 4211023) (leaf 51132995575837)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 673482905652448238364382052364)) (leaf 822024830477183337389646970892)) (.fork (leaf 4325729) (leaf 95110776053773))) (.fork (.fork (.fork (leaf 4571561) (leaf 112705378295877)) (leaf 136904835915977)) (.fork (leaf 56531679) (leaf 127008962797667))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 140202833862863)) (leaf 1084509830362490931464203714614)) (.fork (leaf 464852542219) (leaf 114912858316945))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 89619258433539)) (leaf 4325655)) (.fork (leaf 91818818592899) (leaf 119311039013063)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 72018481422339)) (leaf 4571547)) (.fork (leaf 4588027) (leaf 53188935))) (.fork (.fork (leaf 42682916941) (leaf 5021748)) (.fork (leaf 135805189939383) (leaf 926053502751125314043747418166))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 51, 43, 27, 123] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 841863304062557166928214507588)) (leaf 464718308107)) (.fork (leaf 4243837) (leaf 4506087))) (.fork (.fork (.fork (leaf 455724622579) (leaf 58039191)) (leaf 85218258313243)) (.fork (leaf 70927023611969) (leaf 1183547452611514839356069363806)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 53328528744465)) (leaf 4358525)) (.fork (leaf 4571549) (leaf 44535388872717))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 33538661785629)) (leaf 4506063)) (.fork (leaf 68727329169461) (leaf 140202699579599))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 4522453)) (leaf 136905775440087)) (.fork (leaf 136905641205941) (leaf 4276553))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 437468783299)) (leaf 792339655980340863884071403552)) (.fork (leaf 4358501) (leaf 53328528793617)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 46734412161093)) (leaf 653)) (.fork (leaf 4456905) (leaf 4260119))) (.fork (.fork (leaf 4489613) (leaf 742796666782183246296282071052)) (.fork (leaf 812149115899509316028228730888) (leaf 140204578824415))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 57072417)) (leaf 35736342749201)) (.fork (leaf 461496689413) (leaf 58384695))) (.fork (.fork (.fork (leaf 4358521) (leaf 4506057)) (leaf 53332690051153)) (.fork (leaf 56908557) (leaf 54893079)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 136904835915945)) (leaf 140200686117039)) (.fork (leaf 4489725) (leaf 4391245))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 4506065)) (leaf 68725718491165)) (.fork (leaf 940910596906454227163330347068) (leaf 42280214599))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 123709622460617)) (leaf 53332555767885)) (.fork (leaf 1247920940039705221736103870584) (leaf 70926889590897))) (.fork (.fork (.fork (leaf 4374809) (leaf 1188490447982663666200514658400)) (leaf 121510062301261)) (.fork (leaf 1163737994057491022556762914902) (leaf 62127843434569)))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 121510330736797)) (leaf 1049843277800734667185996464168)) (.fork (leaf 68727597867061) (leaf 56335047))) (.fork (.fork (leaf 130307497500845) (leaf 141304358969537)) (.fork (leaf 54494462076) (leaf 4506059))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(monoC true 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 108, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4473337)) (leaf 4497955)) (.fork (leaf 130303739125805) (leaf 4522493))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 69823216607263)) (leaf 4227333)) (.fork (leaf 62127843385361) (leaf 4456855)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 42334217674757)) (leaf 114912724066449)) (.fork (leaf 53332689936415) (leaf 39192829977))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 458677773053)) (leaf 5218911)) (.fork (leaf 455456154355) (leaf 43433863553039))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 140204444672215)) (leaf 45501833335)) (.fork (leaf 457201197817) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 1158785629363652716749034913876)) (leaf 44535523156043)) (.fork (leaf 140204713140347) (leaf 134702322327605)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 4522395)) (leaf 85214231765019)) (.fork (leaf 99509359501333) (leaf 95119232573485))) (.fork (.fork (leaf 136901614280873) (leaf 4276563)) (.fork (leaf 66526426767385) (leaf 53331750363153))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 109411541508227)) (leaf 53332690001951)) (.fork (leaf 141304224751841) (leaf 4391243))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 4588033)) (leaf 4473301)) (.fork (leaf 583) (leaf 1134023806189564056888371396682)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 53332287348821)) (leaf 123709622509769)) (.fork (leaf 44535523123217) (leaf 58384765))) (.fork (.fork (.fork (leaf 47832447049751) (leaf 4276581)) (leaf 85221614641283)) (.fork (leaf 54532587) (leaf 95118829920301))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 1267728283084220674327277469824)) (leaf 439079592649)) (.fork (leaf 127008828317795) (leaf 478410187567))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 87421711769627)) (leaf 41877512257)) (.fork (leaf 121506572230797) (leaf 34638307647519)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 125908377215173)) (leaf 42336097181701)) (.fork (leaf 128108608643271) (leaf 57252663))) (.fork (.fork (leaf 123709622493337) (leaf 53002939)) (.fork (leaf 135804250415255) (leaf 39058595863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 123, 75] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 688339999733990172990103502854)) (leaf 1247920940039705215139034103928)) (.fork (leaf 453979579121) (leaf 53746059))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 66528037642313)) (leaf 671)) (.fork (leaf 136901614297269) (leaf 66528440148023)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 4292891)) (leaf 454248047345)) (.fork (leaf 141304358969569) (leaf 55530236715013))) (.fork (.fork (.fork (leaf 4342099) (leaf 103916265447477)) (leaf 476799378221)) (.fork (leaf 123709622493385) (leaf 4489709))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 118209782145159)) (leaf 4587989)) (.fork (leaf 1168683104938148213610415063128) (leaf 140200551833775))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 4571567)) (leaf 58384669)) (.fork (leaf 101716973494325) (leaf 4342021)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 4325715)) (leaf 103915996995637)) (.fork (leaf 4325697) (leaf 55417431))) (.fork (.fork (leaf 807196751205662003570263212038) (leaf 117110136316053)) (.fork (leaf 96217938911367) (leaf 101717107974297))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211063) (leaf 70926621089889)) (leaf 4309253)) (.fork (leaf 113811198697607) (leaf 48932092846103))) (.fork (.fork (.fork (leaf 4325757) (leaf 47380054034)) (leaf 4260129)) (.fork (leaf 55073325) (leaf 226)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 85221748859011)) (leaf 931005867666333555936184696888)) (.fork (leaf 127007083520135) (leaf 51129237069837))) (.fork (.fork (.fork (leaf 40132468775) (leaf 4473257)) (leaf 52228882915351)) (.fork (leaf 24740152582149) (leaf 1025081454921766890906921844766))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 4538849)) (leaf 4292939)) (.fork (leaf 140204578660475) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 127005338427527)) (leaf 57269049)) (.fork (leaf 101716973658265) (leaf 96210421899279)))) (.fork (.fork (.fork (.fork (leaf 119310502125765) (leaf 53332287234073)) (leaf 4555235)) (.fork (leaf 76425118900227) (leaf 4456911))) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 1010224360840251973481186525208)) (.fork (leaf 645) (leaf 47830836387863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 28, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 1148880900271092483464258715728)) (leaf 68725718556749)) (.fork (leaf 136905775554777) (leaf 475322802985))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 4366867)) (leaf 18144022437905)) (.fork (leaf 1188499817268455153417153937504) (leaf 4260121)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 4538773)) (leaf 4260161)) (.fork (leaf 99516339658901) (leaf 57826173))) (.fork (.fork (.fork (leaf 4440523) (leaf 85218258296859)) (leaf 56351433)) (.fork (leaf 139105067245805) (leaf 1005271996146404661023355322390))))) (.fork (.fork (.fork (.fork (.fork (leaf 4587997) (leaf 1143928535577249675704961974350)) (leaf 56171187)) (.fork (leaf 4391295) (leaf 4243789))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 130304812884013)) (leaf 4227357)) (.fork (leaf 4555177) (leaf 116008879808643)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 4563499)) (leaf 96214716899343)) (.fork (leaf 53332555767837) (leaf 4456929))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 990414902064898750246649135120)) (.fork (leaf 4309361) (leaf 123709085573325))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 120, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 91, 107, 11] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 4374837)) (leaf 124808194449539)) (.fork (leaf 105014032031895) (leaf 18144022454295))) (.fork (.fork (.fork (leaf 4243787) (leaf 57629541)) (leaf 139105067180253)) (.fork (leaf 99517816021045) (leaf 99513654517813)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 127005338443943)) (leaf 851768033450251791294591041608)) (.fork (leaf 113809185431687) (leaf 4522489))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 47832447000599)) (leaf 4555191)) (.fork (leaf 792339658304644129070137081888) (leaf 137997233135739))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 1138976170440675999679115264076)) (leaf 35737953542169)) (.fork (leaf 64328477483107) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 1129071441495734758279226654792)) (leaf 55433817)) (.fork (leaf 51132727140365) (leaf 460154348287)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 68727732084829)) (leaf 30238650343447)) (.fork (leaf 70927023825015) (leaf 4334095))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 139103053717709)) (.fork (leaf 58186665) (leaf 1238016210762704572061983604852))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 60, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 6] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 119311441764563)) (leaf 54876693)) (.fork (leaf 51407077454) (leaf 43085619283))) (.fork (.fork (.fork (leaf 42817151055) (leaf 693292363247137775041065943048)) (leaf 136901614280857)) (.fork (leaf 119307280507029) (leaf 29140078338053)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 469148033815)) (leaf 131407277777123)) (.fork (leaf 4374789) (leaf 4456897))) (.fork (.fork (.fork (leaf 450892194535) (leaf 53975463)) (leaf 1242968575382764907674482425974)) (.fork (leaf 1267728283084202655529647472768) (leaf 123709622395033))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 66528037642341)) (leaf 4555181)) (.fork (leaf 4473267) (leaf 56498907))) (.fork (.fork (.fork (leaf 4456857) (leaf 4292941)) (leaf 54680061)) (.fork (leaf 4473315) (leaf 112706183602245)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 55040553)) (leaf 53942691)) (.fork (leaf 29138736029701) (leaf 51272843340))) (.fork (.fork (leaf 4440533) (leaf 125907840344261)) (.fork (leaf 139100905971885) (leaf 85214097530899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 107, 91, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 66526963769429)) (leaf 4522397)) (.fork (leaf 106115691372719) (leaf 141304224768245))) (.fork (.fork (.fork (leaf 4374829) (leaf 464584073995)) (leaf 123710025162911)) (.fork (leaf 4227429) (leaf 1247918824308831417896466317432)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 4571575)) (leaf 1188499817268446144018875940960)) (.fork (leaf 4211071) (leaf 4276531))) (.fork (.fork (.fork (leaf 4538769) (leaf 841863304062557166928214392852)) (leaf 99513654550581)) (.fork (leaf 1119166712108040132263515553860) (leaf 4440541))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 1218209169838954549289179250796)) (leaf 136904298930377)) (.fork (leaf 58384725) (leaf 55990941))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 123709085573321)) (leaf 822053845287149898848545570828)) (.fork (leaf 48933703852101) (leaf 475188568873)))) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 35736342732825)) (leaf 841863303177095435342177665044)) (.fork (leaf 4407711) (leaf 113810124955783))) (.fork (.fork (leaf 56548065) (leaf 698225385127853240133640929290)) (.fork (leaf 457066963705) (leaf 140203773255855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 58384753)) (leaf 4587977)) (.fork (leaf 4292909) (leaf 693292364427729395758477246472))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 53331750412305)) (leaf 53332287332425)) (.fork (leaf 100617059360903) (leaf 4473271)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 767577834835439091427274276902)) (leaf 4522491)) (.fork (leaf 4456839) (leaf 4587993))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 871577492225609516479219892256)) (leaf 113811198828687)) (.fork (leaf 35737953558581) (leaf 42951385169))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 4489645)) (leaf 443509318355)) (.fork (leaf 55528894341157) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 4407727) (leaf 118207768879239)) (leaf 463241732871)) (.fork (leaf 4243835) (leaf 123709890863261)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 1109271653573455062323789299776)) (leaf 101717107974313)) (.fork (leaf 4432411) (leaf 121510599237781))) (.fork (.fork (leaf 44964896879) (leaf 172)) (.fork (leaf 4538839) (leaf 478275953455))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 74] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 4 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 911196409186092210183895384112)) (leaf 139103322218701)) (.fork (leaf 128107132035269) (leaf 47245819920))) (.fork (.fork (.fork (leaf 4563499) (leaf 4465183)) (leaf 455590388467)) (.fork (leaf 4522457) (leaf 59930430972003)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 70927023808609)) (leaf 4473241)) (.fork (leaf 58022805) (leaf 1138976170883411369896294056012))) (.fork (.fork (.fork (leaf 4391269) (leaf 4407779)) (leaf 827006209390692394298373619726)) (.fork (leaf 72019286728707) (leaf 4391293))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 119311307448473)) (leaf 1138976170883411369896697167948)) (.fork (leaf 137997233119323) (leaf 66526963769431))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 4260113)) (leaf 435857973953)) (.fork (leaf 48934106505241) (leaf 54155709)))) (.fork (.fork (.fork (.fork (leaf 59929625468997) (leaf 4440501)) (leaf 55056939)) (.fork (leaf 631) (leaf 120406925860891))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 4227441)) (.fork (leaf 4227353) (leaf 4473305))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 116] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 54] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 50064736314)) (leaf 98)) (.fork (leaf 623) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 66524279119897)) (leaf 140204444672231)) (.fork (leaf 112711552868493) (leaf 139104933028021)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 4424089)) (leaf 4210999)) (.fork (leaf 68727060930605) (leaf 4424081))) (.fork (.fork (.fork (leaf 58384741) (leaf 585)) (leaf 70927023808625)) (.fork (leaf 69826572574767) (leaf 29139004497941))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 1084509830141125496230477217846)) (leaf 127008023060679)) (.fork (leaf 1134023806189555049689116655690) (leaf 1188499817268455153417690808416))) (.fork (.fork (.fork (leaf 54352341) (leaf 99517815234611)) (leaf 4309293)) (.fork (leaf 4276533) (leaf 48933972287513)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 1049843277800703140339202981928)) (leaf 4596271)) (.fork (leaf 58384693) (leaf 69825364353055))) (.fork (.fork (leaf 118208171532423) (leaf 14844413698051)) (.fork (leaf 4407759) (leaf 95118293082253))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 56154801)) (leaf 4588031)) (.fork (leaf 44535388905489) (leaf 128108608643239))) (.fork (.fork (.fork (leaf 51809779796) (leaf 54843921)) (leaf 470758843163)) (.fork (leaf 4497955) (leaf 70926889607277)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 861672762837914890463374573596)) (leaf 4407799)) (.fork (leaf 4473319) (leaf 62129856700463))) (.fork (.fork (leaf 112706183635021) (leaf 1109271653573446052925511303232)) (.fork (leaf 615) (leaf 4522393))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 4440571)) (leaf 120407194820635)) (.fork (leaf 4522451) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 4407775) (leaf 11545744547843)) (leaf 141304224751809)) (.fork (leaf 665) (leaf 693292364427837482149534138376)))) (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 68726792429613)) (leaf 452368769771)) (.fork (leaf 4260169) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 4489697) (leaf 681)) (.fork (leaf 4506061) (leaf 881482221023039860632889884708))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38, 62, 14, 110] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 10] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x21140c08afe97cf29340c84be587e60af45738be3855e0e0a5f0cbdb0e112f7e12182af0706100c29f885897bb11542cd83f297b725f43354ae795ce05a2574cae901452f663f08afe95fb02e457e4afb90ca2bea5ebc09912112f562ff82a497a71da42254bd18a36073a5e7c37f00652f364c8867c97970c743ee4bc989a605f25e3c8b90b512f16126871097870fec05a4bc1923a185a5dfc2c10f1d2ef6232811697770e340224bb992a2190a5dbc2ef0f652ed624e8144976722342b54bb1843e1b825d7c3bf00f92eb60738824975714040dd4ba9933e1a2a5d3c32b0fd52e9646085b4974709643924af189b22bc25d0c18315e12e7e2d88af0973b094c5784b9b8e3e2bc25ccc65d04292e5e32e86d4972b19741db4b9395e20f5c2e74b9195e202542e74a97952e2bc25c7c51715e12e360e58af097170dec5784b89805e2bc25c3c98d15e12e1633c8af097070c6c5784b818fb62bc25bfc4cf15e12df60bc8af096f70a245784af395e21d2c5794b7995e2038c5794b7795e206e45794b7595e20d6c5794b7395e200545794b7195e2266c5794b6f95e21a245794b6d95e20c9c5794b6b95e2136c5794b6995e20f942e74b678cba01e25b2c8ed15e12d8e2ed8af096c30a1c5784b5f8cba26525aec6b115e52d6e1c98af296b301245794b5792aa2bca5aac64515e52d4e1798af296a32bcc01a8278941f283c5794b4f95e619fc13c4b4d923e2bca5a5c79115e52d262338af2968f21845794b458a6a2bca5a1c38f15e52d06578868d15e52cfe578832d15e52cf63f68af296772bcc26e8af096732bcc0c28af0966f2bcc4618af0966b2bcc2db8af096672bcc3938af096632bc42048af2965f2bcc0608af0965b2bcc4968af096572bcc3118af096532bcc1658af0964f2bcc4af8af0964b2bcc127827896472bcc38b827896432bcc1328af0963f10545794b1d81922bca58dc93915e52c6616b8af2962f1e7c5794b158cba071a589c615099a14543798233107e04fc3ec886f07ee01da588c78905092c3e0098b0b867e12ba575caeb0a420af257ac76115e6283c57a4b0d90b218b42728b050a7e100c5868aeb15562c0c1748413057a0ccc290843904aa04745854b0d855e0e0c15e4b0b894a0762582c83315562c12584caad160f20cc582c89703b12c0e573897d146a28cc12181690cd62bb2580c8c10b6a09b257fc61b15fb079457dc9c3138229245258485127617ac17886e295f30abc1c1840295ef170c4f0826895eb08840304af191e22bc2579c5e315e31bd41ec4aef87e628c43844aed87e62b1c3844aeb92262ba64548ae792fa0c42572c7d309e92b8e26284f495c305b427a4adf8b3a13d256ec24509e92b6e38184f495b30fa427a4ad78a4e13d256ac38709e92b4e01f84f495a3252427a4acf8c6e13d2566c20d09e92b2e27a827b03412b2627a881503412b1e27a834b03412b162a685ce958707cc2e74ac183ba1cea55fc0430e752af64a6873a957718fc39d4ab985d61cea55bc7b10e752ad624b873a9567176439d4ab18e8a1cea557c69d0e752ab639d85c5083d2aae39d826b083d2aa639d87a3083d2a9e27a81bd01ad2a9627a836101ad2a8e27a801901ad2a8627a89a101ad2a7e39d874106892a7639d842706892a6e39d80dd06892a6639d881d06892a5e48285ce952b0e142e74a938b9e00f413c4a918b9e251c13c4a8f8b9e18d413c4a8d8b9e0b8413c4a8b8b9e1eac13c4a898b9e082c13c4a878b9e1b2c13c4a85868a028439d4a838af2035a540c22701ad29fe1b580d694fb007c06b4a7b8822035a53cc0d7126a204253bc0d708fe204253ac0d703ea2042539c0d707422042538c0d700b22042537c0d712d62042536c0d70e8e0d12535c0d708520d12534c0d701be0d12533c0d710460d12532c6810b9d298e18f85ce94c31f7c2e74a5f868a135406b4a5d868a22ec06b4a5b868a16ac06b4a5990560d1252bc505068929561b1834494a7006c1a24a51868a048c0004a4f868a01540004a4d868a258c0004a4b868a193c0004a49868a0bec0004a4785ce0682522c0730341290e47381a094830a040d04a3f8e7e068251ec425034128ee0d089b509e928e60d086a509e928de19e81a0946b068413784f4946706844a084f4946306843d384f4945f0f4413c4a2d811a09e2515c8ff04f128a62fc8278944f0a7c13c4a258eca09e2511c18f083d2886468841e943f170420f4a1d84ce107a50dc72f083d286620f85510e75285e0d0811f102128560d088691021284e0d08541102128460d081e91021283e4c98278941b09e403885ce9417174c13c4a0984f209f42e74a0784f21a8c2e74a0584f2033c2e74a038b762042500c40d102127fe061881093fb24c440849fb8c4e20424fcc6bb102127de4b2881093eb194440849f385fa20424f8c8110dde035a4f7c8110116035a4f6c81111fa035a4f5c5f7102127a6408851301ad279e408802901ad2796408898701ad278e40887d701ad278640884cb01ad277e40884810001277640881290001276e40888790001276613c82ed0b9d275e0a1827893ab222c13c49d38ad209e24e8c21d04f1273e36e8278939b0eec13c49cb8002177c40849c9804600024e3c97f0001271600085230689270e00083af06892706000806d068926fe00088e30689) (q (ReplayFast.packedGroup 6 0x7dc628cc51018e0ccc64082af15ce10e469a857a986330c440f4d3d8666104a61bc81f186e2bfa69dc6571a73024c69bc5151623133467ec6151a6334c41dc8cfc960b0504699cd33160a2c1c5884d35960e0ba2699ca9f160934c61c58a4f050934be52782849a5b2f541394d2b96ae0a6425d4d29976616fa693cbbd0a3934963b6859919f32eb45b48ba519f2200a691c5dd06752c1e51a8a33160d34864e189c10cb20ac411689ea9a3f2ebc4474afd95fa09a25eccba904612bde5a780ff03f9308e52782850a5e1b6c5d48a4d1846064257fca4d032229dc53a844f15fe2f6457b4b09873e10d2683cb4f0faa0e7c3aa81fd19b333641e34aad94a20a145568113146628d43868d07160e2c22683cd070ced2f9e0708be694db2f0440b8a6c9a3b27b40f64d1b8de22dd44814d19944e19cc42b85089a2f285c5088a2909d6128a68ac9530add344e48a86cd141534465d7856c9a1f1e744b64d0d8de620fa574cae90579342e22e8b310c1d34265d68c10960b15ec21c8333018e07dc0ac82a1005a169442e87890e1a0a1433b8b051a0f111c27285870c5a0e8a583cbdf195b2be45f04aad94a22ab465682850666044c3868677088e161c1d1862d082613941748a9f160d341637383a495db14bc10d4b0388aa284450a8a33146a2c0c576860704ee02a45ab81a4987b30f42c84d03944e0dd40764d01952e2ecc3fe4be396062f8c15e4aef952e2ecc4674bdb80ce2ccc3e44ae795962b241218ae717b62bba67fcba5022a1d4c3e04c3781c230da67ecc31103d2fe63a98bf899f711c41ac4cf997de203267bc05f0fee15f267ac41b16ee2372679cbad19d933be5d98b4f19dd33c63bf85d5021533be4168b490aa533b65b4880d17de2c02675c8890e8533a6121860699cf05dc3e688de99cb2a5c2df812b0ff9338e16789af155d33865d3878699bf057c4864c4d97662a5c3fe4b0d867e202a588c2e918a207dc0ac82a1005a169442e8b110e1a2c346264af9958e0fcc57c82bc99bb27045af4cdb874a336637382da99af0dc417b4cd582ba32c2669c44f17b2170a668cb0b1351333e01585d712cd33360ae8cb11352102c4dd85991821332e60581fe993705dc64d4a9f90b214fc54f840299931c340894cc786e202c254fcacb153d33165b1886f0bf52a7e54f8a310e120af45ed8cc38706090c1574cc196b626da65fc45507ce166c3e78aee997b2eec0f84cbb8f2e240a65cc6b5045132de37980fc996b0ac40048a36996720cc2724cb1952e2ecc3fe4caf97860d22656caad087230cc0ec4cab978626da654c4df0359329e24d8742994b2f4c37f4ca38b0e1d9c10b4c5b98b62162650c81f0e9213ba64fc0a907e62b9c3034c9d8b0e111c33b824b00ee02b44c586d70fb220fc4508c45027e14ac141840b0176324260acc1507bd326e15d805699332c242724c9788aa1c2464ac7cf07cd324e2608243055e0e0c15e4c81887232042bd4c7b97be15ec21c83330c5a104c27282e9106631ec3754c9188de2a4c08d4c3189fe30c25f3c19717cd2bae575802098a331441314c3398661292576c4c115d931d663a884c991f249c4cc82bc98ff31fc4b34c8d850a14bc36d4c8b867e14aa644cb8b0bf62034643c7bf190b11c40014c478cee11dc6234c8387be0dc41d44c81857a21641c18c5a98ff103c61788de98fb2f5c2a14c7b95920fcc15e88590b361ad422a8999124d31e63ec83f698ef12c43b34c758e121f3c3804c73818a31c6097834698df2f045364c6d885a162c0f14c6b867e18a2634c45515db0f9c2cd87cf15d92d7e5dd86c094b7296c5af4bdf97be0af2633c2a90d05319609f80770962092c2238676953f2a7c15e4c638962111a630c677188d308e6118afb18221cc262fc25d1265317635a86ea98b7100c29f4c199832235a62ccb9310a130465b48c1098af2fd43544c5586e20a72629c93712d931464d28aeb852a0534619cc3315d60952622c0ad0fb2311441f4c4f8cee1c3261fcc3f0b21313633b83a31897161c2234c49960e1fe40204c47849601da574c38315d202a2622c5871142111c09f86771882092c14180769887137c32a4c4192962bcc31c4c3f80ca207c098874909de105a61ec4170262019261dc371029d2a7e56483f315f321645738af90a7d29b65368a9f154a069a61ccb0b03fd30de46b8c358df203342ab89749867047442c4c318b922f9e49f82010cc20f745f34c2f89be068a600cbb3152e074c42789a916be3002616cb69033930ae11b8c29903e06c43a48804984f28e41d94c25939a2e9418589fd82b627f411a4c239246135c2278c218df2207c4ba80e10aae235c0664c1f97662a5c4d88359125e0974292800b180130765248484983714e438a82689833038440f4bef97de26ea60bcbc3050621bc5b18138981b0d1c6068194982b0dc41a04c1386a204bc43d4c1197162032603cbb3180d303e2cc880c981b231c0db4c0b867e26ea604c7791249301e0ae87fc980b070c418892f0d8e12da601c37107bd30063fe84c315292ffe463835097fb24943bc89b097f7137c27e4bf98cce08d25fbc2d317eb1de40eb4bf38d8e21ec49788c710620d440e18b750b7d2fc63148bef867e004a5f6c35908e2002a5f5c9bb067e26a25f4c9230a712bfe57e84d7089e29340c84be797ce) (ReplayFast.packedGroup 6 0x34ee69d82d505d131de09f8217190231da69bcd37046604fa631c13f1902318a573cae70bfa085a65bc217196e2c4269ac2850dae34d41bc8cc89a7f0a1403b8d3f116a044a576c2850e862bb46184c4f850a313c0894f078b8604043414f05806e170a781c3f30152166c3bb4c7598ea0fca64ac0a90e1232543bb4ce999d202a2628cc510a9e1252780c6c30929351e36b80771a6a351a77fc6d700ee34c44c583f69dfb1b5c4c580ac99fb33f418c86d698f301dc63c8d309973216465c81d898bb317442c4efb90b2013c0424ef9912e0762619cc3303b13bde02084390d2934ce02088330ff1329e6998ca694171b9c2af8a0a962b1b9c21d8b149deb1b9c1e34ef38dce012a778c6e712d12cf62ac835f16793bbe2ac80f316293bb62ac82049dd715644ae4ee98ab2172a773c5590ca53b962ac8248959b04bc3d68acc955f04bc27d8aae952b04bc22b8a949dc704bc3104ee1825e26e276fc12f0b4d3b76238861302213b6e23881b5155d36c623888f51b613b6623889b29daf11c43f94ed588e20ffa769c33f057e0442768c33f06ae2aba5bdc33f00f62dea767c33f0bd236c2766c33f06193b2e19f87ee9d93032c4138b3c9d8f032c09b8a0a93d7032c3de89ea9a3b032c1688d1c9d8b032c14b8b149d87032c49e4ec1819605ca75fc0cb03f128de4838819146d3af648388811415309e4838493184d3aee48382229d73241c0994eb7920e18c253dc4f909c629ea75ac4f9078636c2759c4f9116d3ac627c895a9ac70dc40128d629d5f0dc42ae8acc9d5b0dc423081109bc70dc417b8de29d570dc43968a7a9d530dc43a88db09d4f0dc425f4ea586e20702751c37102fd3a861b880d89d3f0dc44644e9d86e219d274dc37109053a661b883f49ae3183415b8d709aef18341988d769d2f183411689ea9d2b183401d4e938c1a0c8a748c60d10e93a3e30686109d1b18341da4e8b8c1a1cd2744c60d093d3a1e2b0834f146d3a162b0801716793a0e2b0858313d53a062b08213184d39fe2b088711a3939f62b08835162939ee2b0899c9cf3158439e4e778ac209c273ac5610c8d39ce2b081269ce31cc41fe846a9a2b1cc44918afa983b24ec3178d15183939be3bc887f159939b63bc8011155d39ae3bc88ef16f539a63bc85251529399e3bc826114f539963bc87b69cc71de42114e618ef2061a72fc7790c7939761238d709cb70fb46b84e59937a35c272bc7af184d39564418c269ca704ec6134e518da2309a727c6ab184d393606d8a369c9706a451b4e4985be2cf2723c20f141539161d88a0a9c8712345054e4186ca35da71fc1251a3938f623c8d1c9c771e6468e4e398a8e347271bc55b1a3938d644d89ea9c6705544f54e31895a27aa717c75b162938b62858b149c5701ac58a4e29887e358a713c135159938961718acc9c47123c5664e218156044270fc821155d38761de8b7a9c37213c54a4e1992b2378a70bc04d1bc538560c68a7a9c27232c53d4e1180fe36c2707c28f1b6138360e288cc9c171f640564e0982020c825efcbe117bd333e5dc8cce99772ea465d4cf1975233c2695cbd51a5527f65d289fc9c0f2f344b94cc597523312660cbc3198138165e180049c072f1c3944e01979a018a6ffcbcd060d2ef65de84509bfb2ef43b84dfb977a211a6fccba9122d37de5e3825a9beb2e942764df3974a23526f8cba50b8d37be5d288029bdb283443b4deb977e23626f4cbbf0331379e5e384a69bcb2f1c0a84de393de1eea6f0cba50f81377e5d7885e9bbb2ebc2984ddb97521dfa6eccbd50975375e5e184909bab2e440e14dd397aa1cda6e8cbc30271373e5e182e49b9b2f3432f4dcb979a1f126e4cba907a9371e5d480909b8b2f3425b4dc3979a25ca6e0cbc5107136fe5e283729b7b2f1407b4dbb97720e726dccbb903dd36de5dc80569b6b2ea42fd4db3977215226d8c9c5086136be5ea8978950b2a1405e4dad975e051a6d5cbd50b9936a65ea80d29b4f2f1c2dc4da5979a263a6d1cba9021536865d482b89b3f2f340e64d9d979a14626cdcbcd06f936665e181a49b2f2f541844d9597aa19926c9cbb9011d36465dc83d29b1f2ee44804d8d96821f9a6c5cbbd080136265eb83969b0f2f5c0284d8597ae21aa6c1cbcd0cf536065e680309aff2e9411a4d7d977216126bdca190ffd35e65d288a29aef27bc3f84d75974a16226b9cba502b535c651d877c9adf2efc4034d6d977a16ba6b5cbbd117935a65de871c9acf2ee435e4d65974a06526b1ca3b1305353e5a78d4e99af2a845e4889099ab27bc24c8b8707b6057466a87bb19ae0cd2694ca971a5135865518bcb0e252bde5d98af69a3b283c68e4b0397862c0a658cb87196133965d98ce498232eb46084af597662bd2620cbc3188133d65ea8cf49abf2ea468d4b6794ce2d9a58acb231629309e5a88c2697b72f545ed4d0b9752342a6aecbc310262cec27b4c07952e301a6adcb8719a935665e18a11142a0ce458f84f69aaf2a5c5c38d289aab04fc450883e9aa711c42c94d519452234c37e83c89a9f2ecc03082390aa535365d7878c9a972ebc2314d2f986e1b6c2978d2e981f2da45d68c0e9a930cfc3874d4786f2092a6a2c84119dd350e24a883f0d861bca6a0cbbd020530762f589c11839337e39987a50756337a69fc02d1a6b0a84573c1591903))) (q (q (ReplayFast.packedGroup 6 0x3c8c6a78a41146d40ae6e38af31b5140a6264837510763dd2813c6bf01d940965148434a04316cc8105023880e2d6c7275021962e275c71b501f945e393a808c94515962b248069010a03b330c80bd01717c9406e63389e11f6d406664f8ce9202f28c45f05015932e332473889e11e09404e4eb89291c6d4046790900d128a03fc7918be116662cc45ee80bf1c6e2824727500f90823c82806c5110626402e5f08bdc9b7328a435f843497ef2fdc6dc500998e21c62803c4c10a220c4c6345005801e3e7a801cb191ff140067848ca118793ffe2f98fe29ffb0a2c35f8d8a9ff704546bc4ff989d638aa7a8cb271ea13fde7a389b11bdd2aae7068aab19713fd66fc8ff39dca1e827f8c24117753fbe28187c71c013fb657c857a9fd72c1c2bd4fb59736179c44c8c591f693fa630f85111c9d3f9e5c68bba9fcb180c6f74fe389663c6a7f0c8a717753f7e0878fa09fbb27944f48c6715f93f6e1c08f1e9fb3329c6504fd794ee3aba542cb27067e095c5424fd5949a30c46698d1514de23dc57e4cad8faa07246564fd398f234343168c53074634bc7e8cc4b18c13f3e6338afc9f9b2fbc7864d318a0621f41418db918821e046374c659862334c5378afc990332040d9869b18c92c4e5898d309f9319040b38b8b1f8a0c147e44fcb991a2bb45268fcb183230d27e5cc31139a3f2c7c089cd16462d3c1e28b1b1f9a1b144b78eb71cfe3c8407f81091d7a291451b4fcd96360f144e68b23169e3784456877b1e420b6c58a8a2314153f2e57e8a6f19a610cc42081151e420b6c6828de09f9330445b683411f8f331c6a64fc58b322e2c7898c8717b13e167848f849f773eec6084fc3991e31727cccb5b1f313f066aa8c789b3717846cd4fbf9692368a7decc2309323eee75483409f7329947a34fb79e12306a7dac4f11a593ece6258e0b1dfa3ec47cf8d549f63312c7058efd001e35527d7cf0518353e9e7848fa69f5b2e347874fab99a630c44f08afc9f4f2bec7d38d149f532e346074fa793c2319a69dcd0f1a7634347058d2e9f4b215c7a04fa38b66309a7d0cb5d1e813e7e4ea8b1f1c553e7639189d7079132fe2608cbe9f3730cc77b4f999c0a330420c8bc09f2f306461a4f95928a13047618bdd19d2009c5a98e569f271e046e04f919d760e527c7cc5d1f1b3d746474f8b949a3c244f489e51f093e267388cc914de3c12578caf100ea140c6e84f87942e28447b38efc9b3f28445098d9f0d5a36727c2cd1515f629bc6334f83942e284451484a29f0327a47c089e514de2bf45268c309f0329346694f7f949e32327becb611b693dee5278a4d1cd93dce7b98be49ef3279457e89e9149e29346278c670ace30fa7b5c9e91a2a319c5278c3d189e3daa534cf6f13d227944f886a91816321400987bf1be22c0452e8a610c063c147338afb14ce29a45ec4f77946a28cc7bacce9193e3dce5638be09c13329c6508c3d13d227945f48e09186a30646758aad1ec33d846334c1d949630727b8cf0515f53dbe691876f19be30f47b6caad1ed7159c6504f07889a12647afcdef161e2f62679cb6114ca304467986a90ae63d1a704cbe913d227947048f5f1e0d3da65c28f129ecf052c50488949ecb2e1412082371ec73c4c5f58d009ec33c247afca6f18353d7651a8a33098231a266dca630cc62c0263fcbb916d231fa602c9ed17223012644cbad16d232225f9cbb3152e2fca677c571174a33bc66d87c099db2eb46764ccd975a2e146664cf3971633ca7adcb4f17660e042a94c9b9772326a6bdcb250dce00346bd4f59964a15644d58d7a9eaf2c9c2ac86b70c953d5659380cb10da192a7a9cb25120e0d4c6bd4dd593da13e41498dd49ea30dc42028a849e9f2c9c30680530c953d3659285610d3235ea7a5cb270ac20e643254c5994721de422c8c589b1b1de43428d8c9bdb1de423e8dec9e931de43908a849e8f27b43bc88311ba93d1659281af1af53d0e59283371af53d06592819f1af53cfe51c82b318b13cf651c80a518b13cee51c860b18b13ce63cd8dec9e6f27b43ac8dd49e6b27b40788dd49e6727b421b8dd49a372ea424c8d1a9a572d346954d178dfa275468b4c0d975a2e345318b69174a122c41e8c0d04e9339e5b48bad19cd33865348ce09e632f4c2cb4f2f97a6059254dcbb7153605d2796cbcb154602da5afca1716bd32f650b8cbc9e5728445e487e89e5328445e488be9e4f28445e483289e4b2edc0ed49db974e276c40d4f23969e2ecc0304f21969e2ecc1d34f1f969e2ecc0fe4f1d969e2ecc2a94f1b97662a5c2744f1997662a5c4674f17976207ea78acbd106d13c4e5b48bad101930b65d68c2c9e232da45d688de9e1f2eb45b482749e1b2eb45b4827497772eb45b484f2953b2a745dd8aa70e55277e54e8bbb154e097a5e0cbc113be250a5b3cb210ef21b645b34f0b9642221c5b34b97964215945b34a5b93b2074c52d4a99976a2a645cb4b95976a2a645ca4b99976a2a645cc4cdd942e3372582c81f03622c142ee86a097cf207c5f381b09a47207c5828d2298cf064463385c299a7334c0c84cdf99be0642784c19105520c82618c191089e135a664c2690e6216b42354afb84d21cc438a8afa9987330c15e4b11857a0c941624d3985d2125469c893700b52bae174804115d6104a69ec2e9087234f2629cc5305d1) (ReplayFast.packedGroup 6 0xc145bf8c0f0d520d046058cc71d3a3aa400990e91bba2b046b28b6b0cc63dec54d8ac3178a39a450291130e0e1b4c4ed8df8a28704246895141962e23dc4e990ed05b61a6c58a4f4b93a62c8c4f18a0f1cf639fc7938a431e963a1286dc97b21b544fe646913f16922d145768f6517cd44fe2f689d3164626fc8908a0f227e16640ae8b851ec544fe5768fcb224a37846bf88ad0ef6420416d801d1415379e6498c5aa24b1b148928eb721d93ae659188091dd639ec75c8f271486290459e85e50d36379c50f8daea24b2c5c4f0865900ba3a347729130a27b3234526913ca0e71d3c5808ced20e626c289ed13d14de2bf46188f89186944f687090fb227a44943b68b1921863e5c2cc8a6519f22dfc5f383812246334c60c8c34a24b2bb47cb876d218629946f78013181616647b4513da18e44f48928aed139a141c825805d1dca2c648938f6517cd44f66698c19186944ee6ed8d9122732e9c5db8ea89a630e6c6985137970a349289ac2dd0a0614dc6b2905f1b8544ce2cc8a630916359400981b7181644bc61651319b4637e447489daa25f05dc0158aaea25b03e478f512b970a33e2894c6af2252079a6dfcbf516fa37445b78ba11a9a39bc6638eb3013e0cd43768dbf15ba3c6a894c4b91539449e5a284e71bf144964e68cef19a6306461a4cef822a21046774ecf94ca2d944798f469a733b3c69c5123905a139c7fa4ecf89161e046b28ecf00253fce5a48d451fe633c27facb491fea3c727a4cff31f7d43868709121222a3d245268c8d21863e5c87d8a65219a431a88ed11d1bdd4486526910ea23f298c16e8b00a23b33ec5c3800b1a01446e5ee802719d144662458b00a22f39e45ae8caaa22b323452690f9a1f234527a4d0e11e9229348874f49a1c232347a490c31a5e44047cb49cf939e37846bf877b0f96444e58d8b23141e39ec73f90eb1a2629147935111987615f2887c9e1191a4392886ca951e6d442e5da8c90a21319048745107963e43aa882cb87046e1904680910399a22f62880ca6516c22e1c2cc8c110d52302c6428f4713520f046728e229e9332345768f9716c23d24526843319a6306461a4f499e921b145c585991d6e30448768c8517ce1efc3208bd89e932734526904b19a6306461a4b27964e3d22602ca650e9e21f460250ff821a08ec7544f979f2e435287ecc2121a943ee5f490f99f2e30c287bc599182143966108cd2a1bf2c7c87ac3391c55438664690e121ea306461a90df199a439287aca6f21aa3e2461a50f396c607ac6da50f18bce3cf2875c3391cf942fe3c590bea1cb323486290e51f962bb464683c521d643b47e48be6a1cb3f4c5d68a4d07b616647de82bb21c943be0b88c96a1db2d0c7ad50eb9636273c16d84871a0a2c5473d8e7f1afe0ce452087cb1e4d43a61878d4ca1cf273472150e598221aa450c8e6ca0ef12642cc90771abd436658f90d8a1c7372c1618dcca1c332348648c19186a437c8618a632199437e68a8a4d18614376649827719562d5c57450db85763aa26c6cd8d1cd5436619c8b150ba22d7465550d7949a3e1286acafd149a30c2869cb8b19f1434678e90cf8d5a3c7a866cb8b1a49432e59f8c0ea19332348638be9183230d45268c30a18f270c60e50c598423e02861c62d0746312c67e8efd1a1a34bc6298f81186a323460c4f89991a30627b7cf6f132e27a44f28f88a183011c5798b6319ae3cf285fc2ab1ae53e7e0078f9e980b2f343cb8b61180942f665190bb8f1635ca85cc4c71ae542de3c190b5945a3d02859ca2f080e0f22858c2c71c6d42be2448dfea15b2e1c6ad8cd1198942ae7768dd8a15328b47d050a798863312852c3ef11624264851cebb01d942864858d769e5b2d44721507196fa41c26e2cdc51e5a37fa84fce930d7e4224681874d1969427658a8e3ca1373d1c354509989920dd465a509789920e7c0765095879a12a465f50939b5a30a2848cba118b1411e5c29046a11f419c6ab508d9422285c112508b95422a8c6ff50898f161afc6b44d1d93ae3c8c7908b33166203fc68e8e39196a421e5178e56a10b2f1c62050839d6e38ea7d1c5b313ae2ccc5988fa31c7542065a48f1ca0ff1c8c58e8e7ea0fb1efc6af4f2d88823cb283dc28b0d7e02bc6b44c69898207243ea8c689fd328bc7f4507983921f5465a5077990e30427b9ccc3062614447b9507596c20b34602507396ea3d1a838c2371a01405e66185f30afe405a837cb0b1ef941b65cd8c589dd33ba423d506b9baa116a834c61f1c9d419e5ff8f36a0cb1e2c6bc50638c3e28bc4c29062a0bb4174661506396a6393a830ca290b66416e5a9905aa0bf2fec244505d853608ac80b503993ae40e259bc9d7141e25142d98a2f1c6e2cdc5988e4302123c7282dc6731c9d2fce5f98dc4a0a7414c661505982ba3c626bace0b177e1f1c651878b1ae9415e6548dd516ea34a282aca25021e10d2829c3cd0952405a828cf1d115a3782827c9d1047e35fa826cb851a51412e08a8de0a0931e5c7be5047995234a2822c0bf144e393a821cbbf19212ff65fe8d64a07f41042ca903ea08313241ba900aa07f36946c185e10c3e402a81ec2b5141540ee5a48f22a0732c743918e36a06f2c5c809503598e6359a819cb19206327547fc4c5798ae3c4a817c7d5205b07248054a379d6e279458b8b491cfe)) (q (ReplayFast.packedGroup 6 0x454a89ccc850f7e371a89dcb8b0b323c4c83b8c851ef21efc7be4d5996c6371a578cb611f8944ce61e91331efa1efc6428b6aa26741dc7ee4f0394ca1d3c8374f4b98962e1c51b8f7914ca3df4837830116160f045ff8ce51c4d2dae2cc8f129dbf328c32c8e93211128de24c8d5b19a2357a837cb6120de3cd264ecc4f20a233ac66691011ef13b366278566a2bf18b41d18c4b189e43847058d0d228e430c8af8a631d9a327447b913719d5327631690c321c2382c686914722be3b344f28c53193a0e8c4e98c4b189e2c6451b8a63226d28de6758fbf116228dc3834c5598d63244616889d22b545065f4904313ca27846508c53187a29dc6334c9d8746312c6278aa7154a2a8c5508a631c1634345e38c9d06de1d7c47d8f011aaa450447b913719d545062b38b192282274c62a8b450eda2a945508b19170a166460786a918e22fd476f8c4107e22ed47088e7d174e1c1c6fc514199d62d248a08b6b1e961c1a766d0c322be298c31683a31896313c2b38b1921c2382c68691471a1e3b347818a630746312c627856714ea29dc57e8ca1187a319c416913719d53c0e6298b071f0230d4524876d1e06298c89b4f0399d62d240a48f030eda0e8c6258c4f0ace328461e8a631c1634346878bc722660dbc1e5875f1e0235542cc8d251bde2dd45c6869f13623ddc5fa8ecf1fba077c75483f1191e39b462e8af11a6544ce1d18c4b22663182781d13318c216646928def16fe2e3434f89b1002630a474f8c0918160e046168bcf1e062c6419c8d590ba201bc7788ec122753c0e6aa8f03177e0b746998f8f041203546ed91391b253c0e781820901aa376c5d389a71d523c045db8ab91232364454e8bb51922140c6244f03979e383477d8b11192a1a6c5aa80f9144a3c0a766d0c322be298c31683a31896313c2b38b1921c2382c68691471a1e3b346758b491f26453458c8a7514ee2bfc57e8c35194230f4633884122464514614514d98a63e0461a876d229a328461e876d1f0230d45318d0d1a1e0e8c5e3836f0ebe23ec7808d55226a1db45318b6511e63fda89acfdd226a2dfc6925135985243b44a28f8f226a34ca8a6cfbf041222c47c78eb71eb63c8c6148b7f181e302c0098d6505ba1d846994f938c5a0e8c62590e122be430c8998c609e073c7c7618f44992b130451a8a33192a2b1c7815043a086314c4f48ca1187a3d82821ca75187e3eda8a2cb7f228944ce3b691329d9b430c8af8a63170a34928aec5991ed1315657f8c35154a2a8c6148c2b061e2df46e08edf0d2e313276fcaa515422fd473680751881370642d83f107c637046ee8edf079d32765e3876d14c6382c68683a3189631842458d65193a1a7c4d880130fa231546048c6b1e0214f43c08ac31b7a36dc55b8f7aa2bf18b41d18c4b189e159c58c89bf21c2382c68691472186457c4f289e113a632846298c3d14ee2a845518aa5154e319c5f490c70bda457431683a31896313c2b3915f194243847058d0d13ca314c57f89e1187a29dc6338be9218e16642f68c3515962b245538aa515462a844e98b19137e430c5c28ecd170a166458c8f690d520d046058c0918aa444c6158b45208616846d18df9178e2e9c4748f931e013b367e98ecd170a16642f689d31632382c1d18bc707961d7c47d8d55229a02ec889904318560d7471e8b451e4e28c45208a452256382c6868d0f1c1a3bec58881ff197e323c62e8c951a6619247038fef177e35d465186bf21461b12766c9cf1b46342c5a28ba7185230ac8898c0b1a92322c7668f0f21d237745b78b6d156e3b4455889891bae3cbc6aa8bc521d6276a8aecceb169244948ae8de11b4637e4456878b178e2e9c474908119463c0416d89191b82410c76a808893b71b4c4ed49cf8b421c1c68289cea29b302c7b450439a0a2c546bf8bb52085457e31683a31896313c2b38b19164626fc8708e0b1a1a451c8af862d0746312c627856721c2382c861914d0746312c6278567194230f48b085991ed230bc60589a914ca27c45b48a9722c612cc261914f1c49458e5c28d00a2c33f742cc815d170a31340058c851ed1457e6758b4f1692457c53a8a7715fa328461e8fb718ce431c4e68ceea2bf314c4f48ca1187a3d848638571139a45746d18df911d23a346f088ad0ef6420416d8b151446282a746c6590d8a3a3475b8f5b13b54146364894520a1457645885a11d6e3414828515b999e326c7bd5159970a05746809157801616646428f68a2ab16640ae8b851ed2302c4d48d00a2a70ce46ac91519d8a01ba8a7cac51c3545365c28b191a1a314c53a8a7715fe2bf461a8ca1187a3edc63390c7227e141c02e85991dca449c615911318163da28a5cbbf0f8e42f27b0cf6117d1452604e9088a28f43146298c2115fd45165318d24a22726a46804ffd8c0a3ff289fc9cd022a141c6f0513d939a412a870d0e1227a293489f4d3996ea2ddc4d88bf51ba12dae4df88f716922c5c4f08fbf1bf223a43af88fb13b63d2c369512b8d92082471591219afe0ddc6d1513fa186323460c8c3518622fa489f90c714c644841ed8b1713ca34bc2cc912b15da2d2447b8b6b0b32298c2458d650026302c6078b7f17ce0e047fa8ba7134e34e25b5cfd316d623ec7df88b11d6e2bd25b5c8f7169245045f383890b322da453183db13a626fc58b89e117ce) (ReplayFast.packedGroup 6 0x2be45178cad204d3e4e5838a9f18a63434705915f1a2a379c6468c19186a27bc8ac8f9297bf2c1c54f8c531a1a382c646915f1bce2f7c8b78aed0932379c13b894514de306461a90d516362c1c54f8c531f9241dc7e28be7178e2d8c8768d3713ee003c5ae8caa97bf379c4a28b07153e314c6868e0b191a306461a89ef1a2a45645768b491faa353c5ef514fa29e2c1c54f8c531a1a382c6f3910f22ce32347cb8a6121992b9624c805f07b62e2c8668599181e2a1c1a08c3b1bc62b942be50dd96362f1c58986250e46003c86e516da2be45a48b68d14a2df12648af8b871ab626a45858bd916c63e7c69b516d9636457c4eb8d0d1c163e7c7158ff91a6e3f4c8b183c5215a2bb28b1c6c913ae458a8b5cf2f1bb945a63648b1b13ae17b471591639c6e1fd46bf5167928a453c5838a9f18a63434705910f222a323460c8f97186a29846698d45226e2bb28a7cb07153e314c6868e0b229e459c6f3910f128a323487d8c191f2e431c61a8b61175a334c7e285990c82308c5f38c0b135245848b151679bce25148a78b07153e314c6868e0b1496443c64690fb18323e5c8638c3517222d846698bad16d22e2c2cc8c230d52302c4d48fc50c822f9c5938e6b1cde2b3c6ab9163a2c62bb28b2c9d1047e27f28a7cde70d922c1c54f8c531a1a382c88a8c8d21f630648638c35227e334a8b1c43321d9452e5c0914aa2c32e1c6724cad839232b45ee50eb94a62f62804c1711aeb009c805514b8c822f62536c9b117ea1a7c7508dd714da37427c9caed1faa408457c50a38d0e316a861cb851e1d457e526915f1716430a4edccbf101e410425e89daa17314244178a092171427e65f880f0cce41044edca250a1142265df84b92112328a67bc58f19ed438652c8dbaa29b16646088c0b135230bc495840f06823a9c3548c0915962a9c5508c9122b6175c44e80fb0f2e25843128e6d229a2b2c564843d1b0a3c6a8a6cea90c823cc4680875d1d59430e8af90c3229a298c866514da29a43847058d0d14ea29dc31683a31896313c2b39141194230f45538aa122be451c86190c713b643847058d0d0c5a0e8c625914d14ea29dc62785672282431c4e68ca1187a27c45538aa31542457c861859918221aa41a08c0b190a302460189a90f7e427c3648d01087a1d7485186c9139a18b41d18bbf217a27f46b98fd318ce1e2c57e8ca31636349c7158a5906723e4a851cc911a822ed46518e2b217e2c7c8518c60a13f382c6868599182232143df8c0b135230bc207834118061aa460489cd194230f45538aa30c5a0e8c625909f1a0210f43ae914b139a270c4e089f1154e2a847058d0d0c5a0e8c6258fef226643cc6aa8b1f220e39f46308bb510fa32428a5c96f22963504651878b217e35cc630830322b61e5c899509f8b323044617840f0d5227344f8909f1fa635d46868599182232143df89cd138627044f8862d074619644b791071aaa3224899869b1cfa2c6c7418f4b181626a457f8c35185631326bac30b1afd276e67590e913b635d42cc90091821276e86389cd15fe30d44f8862d0746166460886a9185e321420787bf213e3f4c4ed86c512de3adc88390ed1aaa30a45b1864117b1276e1858d7e978b08841488fce95633aec82a50e988660f147e750a3998a35526bac6c9139a44f46bf8c67177e2bf46488b1b176a38aa7f7c7530dca3a0a7a5cb63022a1dac7a58dc702a63c040d5842b1aed3d2e5d3894f1aee10ac7804c8996c62ea40f58c88a13f343460489cd138627044f88aa7154218b41d1909f1922456c5da8283178e1e5c6aa913316ba2c7c73e8b151c5a25bc2e8913d19560b1c74b514b94ee29d4686862d07462efc8a589fd1e9644ca85ecbbf097242f26a4caff186a30a46159071220a26a45b68d4922113ad65538aa317461e2c651810d1d6a05846fe509f939a27044f88d0d0c5a0e8c5df887d097235fc8998ca30cb21b147488ebb197a427a895c7531e971b947e7515f949a18b41d18c4b22be45346278a7514ee3d2a89ac0eb01023eba8abcac51cd132565a691459b4623a46fc4f4b8ace30fc7d3513395962b2465f8c9d9a1e34cc6478c5c9dbf1aa41a08bf5198e373c5b79108a29b43847058d0d0c5a0e8c6258c4f0ace45048af91472186314c1d18c4b189e159c6508c3d1f1645341d18e0b1dbe32741d18c4b189e159c6508c3d1f162f1c89d4c9d939a454c6aa8c4b189e159c6508c3d1f162d8c5c585991e263f1435484991d9e3de276fc3a31896313c2b38ca1187a3e2c7058d0d1a1e318476f8c9d0746312c627856719422e2c5e39132993b32746508c3d1f1634346878b871e961e5c43786251aaa2c7c5819145060628445098d0d1a1e383464a88e11b3a2f5c8ab8d28992b3bec58f8a11142a284c5888c9516ae366473c8449107636728a2cfc31a65327667584a1193a1e5c43786251a66355458f8b031f8532766258c4f0ace32845c591329dbf34346878edf178e1e5c43786251aaa327458f89cd142228545998d9904ee17447c78d051a66199c6bf4c9d939a312c6868d0f1c1a32747c78d331df62c7c4e68a11142a2c4464a8b571b32174468286671afd3b7e4e68a1714262e2c2cc8f130d5230bc207915b177e12e476f8d7ea29b431c53190cca19f0e048678f5a9f2735545b18bd89b2732545885153963e)))) (q (q (q (ReplayFast.packedGroup 6 0x351416d87a121ba3b94630919722be34346878e0d18a62b246a282db1dea20b44208efb1622424c8515197a266465c82fc0d11b86417c85351a19632275431683a30026429c5df80d104063f4c65184eb0d7e2ac47174e07a14e417c703518d8eda31b45308e0b1fee2d946aa8fb1231942962cc90a4a33f298489b519d9f0e3b14359519b945e3af2851ca290b2a428c15a80eca333187c84350a5a11a3bce6b2917d80262fec6058c2d02ee45f2846cbbf14521d848468ef32075437658c89d521b932e664781771971465658c89d50c5a46545df8d0d07460eb46518a290d7e42946fc9145174e3c043c08ea8a32f2f1c2558da10ff63c028cacfd309d623ec58a85a11b4545c65798f46a24b3f0c69949fb95f227ec8924d4d9eb2020a849c3130a2231d25d5ca290b2a03b24fdcc8d1f2e29848664f4b94c2433287ccd3318ba323c64b8a2918d2212435f8af719b203b28bccb8522f13a26057828b1aed464e3b68d64a323298489b5125a24a4452853c76d1be133760b38b7f1e25449657c8c8d1f2e2c648af89d5224a298489b512595da421416d8355162942166a28c2119a52be657c90851c16343431683a31896313c2b39141218e36b458d915f13ae449411f84eb1cfa3bbc4b7895708f642fc6bf8cdd13ee28a4251512593ca382c6868c530c5a0e8c6258c4f0ace328461e8aa7154a2a8c55091471636457c4eb89ed18c2449487486e519d644cc5c381630f2e429c4b790bb1ae6328c5d1810d12ee37f46418dc2a24b18b41d18c4b18c227947058d0d18a62a9c5528aa315422c6c8af89d70b322e2c608917b0682214c601912512de42ec6bf8de119462efc5d18eb4a10b443c57c50a7a2ea44946aa90a708b53ad60868dfca24b45d473e8d55176a21bc6204c179636275c4f2896f182e16cc73f4dad9a1a18b41d18c4b189e159c8a090c7194230f458d915f13ae27b44f28fa70bda36b48af89e11a1a18b41d18c4b189e159c8a090c7194230f44f68fa70bda27946298cd30b322a9c5528aa31542451c61a8b1b137e275c89285990c5a0e8c6258c4f0ace328461e8fa722be2e148c7915d22f630ac21e875d0682214c5a28c031d6a25bc02e91751cfa3b946aa8bb5210a368a75ad0bb2316328a892cceb169244946bf8de1177e22b475a8ba71fe936b67e9904f89d6413c8c4ceef00b9462e0868d26a30f1e5c6af518f970a3da46059112a13b2c6c4eb909d1afe25bc73e87571cfd427658d89d7037e268c84e4af995f2382c686862d0746312c62785672282431c8c7862d0746312c7bc89e9189e159c6508c3d18ce461c68a8b611f0230d48af89d5231608fc27591890f6a25bc6b98c6d1f0e22b43828fc512ae2e9c3208eef18522ca45988daca31727a4705862d0746312c6278567194230f463391871a2a457c8c58c60a31f2be47058d0d0c5a0e8c6258c4f0ace457c6298a7515fa328461e8c67231e382c686862d0746312c62785672282431c8af89d52322382c686862d0746312c62785672282431c6298ca1187a29d48af91470cb21b144b7805d1d6e45d46aa91931a1a314c31683a31896313c2b391411d122bfc61a90c722be275487c8fd309d63bbc5948b311e961d4c4ff89fb226632245d5816721253d2e5c58b631a1a2bfc61a8aa5154218b46368599182232243548341190a44cc72f8bf5198e1efc7a58c29185619046a68b6f143245c28c9cceb21d2210483c8f20a323058c4fe518f9c1634346298a7515fa159c6508c3d18ce3e9c7058d0d0ace45048638b1913aa44fc4b783551cf9454e8a98d54a31313ac50b8a1113aa39d463688949de73bcc16d518b942228544ea8c4b231635540078b1f162a17446ae8bc7227546364ea8b1f162a17445ae8e04a31721bc89d51879632382c31683a318963e3c51a8a3322be27548c3918b0c5a0e8c6868c4b189e451c6878e0d231a15c44498ceb231234ca8c6d15f13aa058c6bf518b98c208fc2758eef12ae31b47c35131a1da44c28c4d18918ea2c4477d5189970a12a48bd800b1a51461e58c89d512de0d5473e51858626144465a518390fa34863cb8dc2a3031e5c6e150f9971645ec3df8cc495f3292c57c90f9191a34bc863915f22e62bb48628c53171616647898c850f7e45dc7e9918109d62754362896f1d6e39f45988cad1a4146068b78cd3183230d28bfc40f1b6e326c8bec02b1c3d45ee6428ce71e1e00ac76d51799a023b4600589a9190a339c787802b1da1305e32c86c51d6e353c65a506b94ca2d84479906b182d45de8bb916f19a6306461a517792de45d46628d36a2eb27540078b1f1cf942ee08290baa2e73e5c5c38b6117222da42cc8f651e261aa46058c85164e26a470e8d57159e388a8b8cb991bad428e5a789d5164628a43b08d13090e3c828abc6a922ae428a8b3c7971e0545be219913c995b21042198f1c95f3323487d50f9991a43e48a790c715f230d46468c1895f3457c5ef8cd2a1bb13ac58a50a39816389a7c9cdd11bae1604637516d991a30625efc9d5163244fc4b783551cf9453e64690fa960f2c1c54f8c531a1a382c8a78a6f191a306461a8c3121aa2fa45ef8de722da431c7c9915f13ae379c62d8499101e428c02f8ac707b62c6c5838a9f18a634347058ff91fa6437468d8a370f7e227c5768cfb1bc637c44908bbf196e) (ReplayFast.packedGroup 6 0x312c6298f7914c234926bad01916963c8c6a78d749d3326244598e6ca1b32bf461f8c66a13b44f484e8fce966f116c6218dc69bd718b41d18c4b189e159c8cb9141218e451c646915f13aa27ec20e86c918da37ac8af8c6d0c5a0e8c8cb8dad228e32344fd8b8b0b32304464287bf198a3eca6f5cc61047e13ac8b28f871c56314c58d8a7515fa328461e8c669e733ce46f5802b156621cc870918695f330a461a4dada32e451c31683a3189627ec6d68af90c5a0e8c6259197228e32348af89fb14ea313c2b38ca1187a3e9c8198c6115922a945508dad128a31b459b8e9921b12cde31683a31896313c2b38ca115fe27ec8af9197228e32346d68a75186a30f47d3903318c22c645648945166e465c31683a31896313c2b38ca115fe27ec8af89d5228e32346d68a7515422a9461a8c3d1f4e40cc6308c6d0b321db48ae8b850d520d045fa9172966f33ac5a48d451eb6353c6338c2917c22bf466e8b372026302c5ee80132126327257ccc531ef23dac31683a3189632348af903318c2298457c4e9996d2292c54b915d170a3d943548341185e302c6428b2717ea3a6420780071256004c4d490a71a5203446c2883d2266397c5b38e1d0f522e745ca8ce3057636ea849c0d1214d44ce6448545173e33846208dd311d6114c6714f919452409a644c76d21b62864736516b8a8a2e7c6e751739d4e331c58c8209074638ac7d98bb5188245cc5e385810a8a2d146858c2918562e9c86d916aa1b333ac47b8d451f9d45ce6fc8da3228a2e9c5e38f0118821e045fa8e0e9b5b451c6468e0b0c5a0e8c6258c4f0ace450436490c71b5a45cc31683a31896457c4ea8a7518a63dac58c83551c5545ce57e8ca1187a3e9c89f8c66a32f34347058c8d221e3e5c8cb911522e62984866505f9d0614ea872c84121c945ce6868e0b221e453c8638c8d1f2e465c88a89fb22e62bb44a28b611f8a19045f390ed086630846694b11847e35fa8c8cb311e39421687f8341182141960829064a2e734347058d2f149645ca8cbcd0d1c16453c64689fb232e431c4a29085221e32348c88f96a10b42145764af98eda37bc00981b7181616648978c2ca32f34347058c8d0d9244fc6698c19186941e64f28e7f1c72121c83c8f2293f727ec8cb862d0746312c627915f15f2443c4f28e0b1a1a314c5518aa113c2334c61a8c1913aa18b41d18b1120be3f4c86c84eb18da27545c38599181e32246058d55002626a439190a71aae2efc1018bd71f22328a86ccceb21b213ac63689e513aa2efc1018ca31716303c64287bf21e635543918d511f2241e417a50d9a14e2fec2448dc3178e07ac6aa872321b12c464f28e0b1a1a314c69d8e0d1df62c445648567194230f44f08cd3186a306458d89ed13aa44cc49490931c16343462991330eda31b431683a3170e303c7b186a9068230bc6058c850eba300c1a6801313521efc8538d5717ae3d74693509399d62f148498e7f090e34724fdd1970c5a0e8c6258c4f0ace27b457c89fb221e328461e8fa70c5a0e8c625915f13ca34ec6298c4f1c1a3bec5888ac9197e451c58d89d51646270c63a8081207931d68998c751c1616647b48c0b234131d667588f718ea0b6c2cc90dd18c2034465c8b3c93f7465c6868e0b221d2cf68538bef185940f68af89e51636283c4ea8b23125238f481e8e389c7f2dcc7344f638b322e147b14c759692283c6a7903b21da31d42d98a3d1c7e3d5c59e503d9dea28a42ca9099207a03b270fc6251432357c70f8a590b4636da8cbcaf90c5a0e8c625919713f63de453090cc93f7465c4fd8e0b1a1a18b41d18c4b189e159c8af8af918a629d457e8ca1187a319c8518d0d18a6159c5648aa3154218b41d1919f1a1a314c5648aa3154218b41d18b871a92367c3cb80d11c0d367e7e98d9f09d61dac5c38bb318da2f346868d0f1c1a3bec5888ba913aa2e945df8203194602bc35f8a290b32303c6448c0b190a35544d487bf1aae2f5c2c68f91156203b46af840708da17bc5d38c750f721b7c6bb4d9fa14e004c6058c0ea33f417c7e9919f177e080c6518b8b181e32143df90f31aaa2c7c35f84eb13aa2ac4717519fa14e06dc5fd8ee30912370c84582cd18f9428e4fd8e0b1a1a314c53a8afd0c5a0e8c6258c4f0ace328461e8c671a1e383477d8b111592451c8af9133214627ec57c9197170e382c6868c53226618b41d1915f18da1db460786a9068230bc6058c8518060d3400989a90f7e429c6ab8d0117ae1d747ae8d26a14733ac5e29093201e0b6c77a88412145417e3cb905ea31b2d8c7e24d27954e2a8c6b78d27014e28647bd4f5d977e382c4ea8cc5075a35547d88ca308e63e4651486bf07923e44076519793f6382c686862d0746312c6278567228e457c57c919713f6382c686862d0746312c6878e0d15f2457c50a8a11146628d47ae8f791ed63bec5888c75231a382c68691470c5a0e8c6258c4f22be467c6758d9f0c5a0e8c6258c4f1c1634348a3919f19d60524530915f13aa31b43b690a49b3f318486e88fb07c20a8c6cf518da24a0a348c6519798a629d45508aa315fa328461e8c671f4e2c648cb915f1c16343462991a30c5a0e8c625915f189e159c0758e0b1a1a314c57f8c350eda16647b28f6918520d046058b450026465485351a3a2662e148d08c0b181d465e6758b49105a)) (q (ReplayFast.packedGroup 6 0x30867b1916ca2b334347058c8d218a457c4ea916d22b212646108aed22ee0f1460b9065162232dc5898fd2a2ef3434705916d14de43547c48c34984345b466691599a1a382c8b68a6f22b243547c48c349e972c2c70c4e9b9d3634528b6cd0d1c16453c8b690c7191a443c7cb915f13aa3d2c88a8b1918420b6c1aa8b149da329848664c21991a443c7cb913715da35146108cd29c672c2c8a55191880e3e6286eca611fed44de5309136a2db34347058c8d22be45b463c90dd15da43948c8843319a6306461a519189d6275458886c512de3adc8c88e7ca09f2c642b8904ea1bb34348b68c791c16465c8878c8d218a457c2cc90dd222a45845f58c10a1bb270c4e08b1921ba413c2838e32a2db34347059197191a457c8b6911517163b448bd8aed0f7e45da8b6d15f22da30d45ef8cd29da32e2c76891609873357c61c8dc2a2732bcc5ec4d6d976e04346b68ca2a32f457c8cb862d0746312c62785672272382c686914122aa431c53b8c53194230f44f289ef21ae457c63691970c5a0e8c62591391c16343453b8c53142e28444ea8b191a1218b41d18c4b22be44e48cb8c4f0ace382c686914114ee314c8aa90c716321664897862d0746312c62791972272382c686914714ee314c8af8f6319d62d2458c8c6d13aa0524881835522bd440e7628eef162a1acc3d085a11f0e40ec0bd8da2a25f34dc06890a7002606dc605912f1859342663084eb1d8a1acc51686e8a1af435c24c8d0918c2440c5908fc4a20713ac4ea8ec50d66345a658c15d19622e1c8814d0989320f6c2cc8b8b1a1241dc1a08a690ec63aa269bce0b1a1a343c4ea8d331f1a0d547155155a32e455489c50d3894235fa8aac62d0746312c627856714ee382c6868c53194230f44f2914713de457c8aa8ceb21a627544df8b190ae23a340b18d7ea1a7435c752c3db0932166460883411d522edc6368a171426382c4ea8c4b1ada328c0868c61047e13ac7c389571dde2c847e24d6d820a1e2c85d8d6d1d261962746cb4900ba3b948a28e8d1bf1454645284a11f0e35fc75f86b2a33b318411f84eb233935765e38d551f622c7c8a88d5ca26326fc68a8fd5169244c2841d0831e3944e689c915f18da465c6468ea5183230d461891471a1a275458390d3083a3d8c5768f5b18f240cc68a84991f8a2d8c69b87231aa13d6e2cc8bad128a11348628d3b1eb634547e490771f7a2f9c3cb82bb1686433c6244f5b8b3225142268b4911ee3d6c5f3838919ba1aa41a08c891d512c3e0689187161e429a869d13922be31b48cb8c8d1d4a306461a8c31163611348a38a6f14ee2c1c5d685991ec62bb48698b1b1a1a43144ea89bf13de2d2447b8e391846166422690c51a7643e4853869f00262fec6058489181e30b466e8b7516ee05dc5f38c491eb6121c83f8e7f1a6e2f24536839b088a370c5418ea8984744c463c50d39a2a12648698fc51f9241dc6118a9315e62d8c5f38bc70d520d046178c0b1a6e2d0c1c08013001e1c8c8538e650b1a180479e8fd69ccb399466b8e2718b22f5c78f9117090d44c686e85630b420b6c8984f6382ba3d8a87cc0d1075a43e465b4e399636275411089291c7638e475b91851e4534ce62e8d329d4b465c6468a6f21aa306461a4e9b984230c2547cb191c5544e68cb90c9191a451c862915f13aa44e48ac8499199a2bb41e28c1721762c4465b8b131fa544e68cb8c8d14de435460c8c34962716648424c17963627544b78c1722ea39f459f8d3709d62d8c589859922723c4a8accc8d183230d46188b1b141e457c4ea8b2314de45cc68a915915da2d2460b8de1115a1dec84082db090e282c58a80ef1cfd413e4ea904ea2e730c486a85ed1a292c464ea8b10991329646444f79945a390a6f5c50f195536b6086823b097237f2835cecf02ae41ac5bb8cc493f72e9c86d4ef389163bca8cbc62d0746312c6278567232e292c8a38c8d1c1627ec06a89451b5a37ac5b48b8b1ef22a845518ac915fe30d48b9876d0b32303c86686a9068230bc6058c8518e22a1c5478c3b198e3a6c752848900261efc8538d2721e603441018d551f6231846518ddf18522c9c78a8b8b0eda166460786a918e20d046638ea7190a1efc6ef8c0b0026429c5df89a91ec6355c3ae858d0c92357c4a78a591e023cc40b582191afa2f3c50c90929e2b33ac78b8381168615f478f8f1517ae2aa455f8dcd1d520b346c64d279bd6465c31683a31896313c2b38dad1716451c8b98c0f190a1efc1a08cc70d5231c42cc876d1ef2328461e8aff186a29d44fd89451a4e33ac7d98bc521da377c6144fb3a2be18b41d18c4b232e451c64689fb1b5a37ac62785671ef245cc6938ceb1f66318427589d51716303c64287bf1816004c1a08cc718e21aa42cc8aff186a2b24705841d128a327480490a7177e1db48598bdd17c2377c6148b430faa2bda804cd5516c6452c6da8c2902420e045a1901920123c7a6c6c3171b19377e320914b1c222db46ef8ac1143239b27d9c62d07462e2c6078c850f7e451c6468cc51f65349e5c58c0f1816004c8538c2f069a0d0460186a90eda2b247b1875d1a4e2e2c6078c0b1352355c7b28c850f7e30bc4958007081e0d0475386a91cbe33146c2883d0c4a357c6da894f14b22bcc6dd8dd3172a2aa465250939d5a338a8b9cc6d22bd3de65c5862d0746) (ReplayFast.packedGroup 6 0x270c8338baf13da29945388a75152e312c61a89cd163238d460c8eef191a382c6308b69170a0ce46aa8b6511e63b3c6ea8f350d2e2a146728d2916f62b3c71250679382270c6698c3513da29946258c4f0ace273458c8e35183230a47778c8d1c16318419c8d5516ca23cc83349cf939e312c627856719a630d46148c2b16fa09048898c0b1ed1273e5a28c4f0ace334c61a89cd16322c8c60c8ca1191a30f46308c6715fa283c2f689cf1b4623ec3af91451cfa38bc58a896f06ba38f46f08f270ef6291475e514596322d142f689cf1b4623ec8a28df9141e273489086c512de017475c8e7ea243273458c91209bcf3a5c32c5067a0ce41c2539d15f218e312c58c89cd227e25bc73e8a73218e2c64283913f00ba3b944e6896f1cfa312c3648de7098227848278b19224e39f42bd8c4b232e29d469e8ea5170a2da45328a75152e2c8c6598b2d169a288c77c8d13140a31746478ce911663eb4605915713523ffa752cea5046e166453a8bb51632465c6598df919e245145d38bc70d3631e46868f0103663be46aa83f116ca23cc6df4ea597ce323434d8c60a09f3e5c646869b18c129ce576869b18c1457e8948c4b19a630d47928c4b189e159c86389cd16322c8c8cb915f14ca29d454b8b69170a457460589a91a0233942619156a2bf457c5398a0f221e17b4705904f170a103c6358c2f1d49413e82785ed141e27345918e0d0d9237843bd8a231c8538362f68a0f168a273458c8b231966379c7068de709822ed46868a0f168a2c6459189bf0cb21b144b7805d1cfe3b946fc91451b463ae45e380bf03c231ec5118f011df2344c22f81770ef60ad47478db29c1b42f46f0878b0ef6328c5da8a231df2391c0bb88551dca36cc5e38da2a09f39f4717896f1bc21dec5128ebc94e7313c2b38afd18ce328461e4ea5a2260db47b4515f99a6463c61a5129a18e141c4f08c4b1632273489f8c4f12de017473e8ee5224e44a48638b190a0e44fc02e8ee5224e312c627856713c2465c8af8e0b1d4a273458c913f12de39f43648de70af6017477284c10a0e29d469e8a751a1a2c644f08cb314e63be46788d0b03663f0c59f8b4d0ff635546748f011d9e168c2298b9f0a8a13c46e94ea5a1aa463c61a512999d62bb47cb8be71c1633743548ecf036635528c7cc29185609048c74c8b85763da40bb9034a113196474984b921120a2c651515f991a3d945f34f259832313c6754ecd9d9a3c92539ca6514e62f1c2bd8cb318ba323c8af8d5516ca0a0c4798ecf1e6e3ccc79a86971daa3b5c64591291ba22b145bb8ce51599457e5328bc701ea0a6477b8ce910fa1d3c3248bf29b1736ec4428db69e4b319c6508c3c9b7f2df41f18dbf07f23772747cbb91d1e3a4c7928bbf0972362c6515147a1f6334c28390c6a32f29348cb512d9f0230d45bf8b8d18523ddc1c0912ca15f2fec85750ef859a357a4ebc9d716363fe28c0caa3154246027d7c29104423eba811ca2f2045446e260911b19d22b1c87749c594c60b746f9504394c64462816cd4f205a3c8a839ca6120e5436684c85089fb72d0c7ed50a18bc242828b6c9d516360f148b64c53982637fa8b6d1631c55465e31683a31896465c565916d18a6313c2b38ca1187a43644f29043138a431c5728f8b1632451c646915f13aa285c5088ea5209e465c565916d18a618b41d18c4b189e159c65089e5208630f475285991c1a43644e290c715ca3e2c2269147191a457c8be8df101a22c644ea8d3702924232827cc6109d63bbc4ab8a2d0dd13a96636915e9beb298c2458df49c1b45b431683a31896313c86c91471ec633aa4e2d0d9232e2b2c8b68c530c5a0e8c6258c4f0ace328461e9147191a382c8af89d5142e27a450989c507b6017c7068ceb1d4a3e2c58c904f0ae23a346308d7f1bc242ec6b68bbf115a328c7fa89210fee37ec5d38d531c2d383686c9197159645b4629862d0746312c6278567194230f48a38c8d1c16457c4ea8d0f1c1a3bec3e19179170a3184672823f00161a5c4d48c8516163c3c5e78e9920063e2c24c8bd91abe2d8c5e39152a00713ac4ea8b19200639f46c982ff0796363a867cb43219d45663b6859922fa37ba86cd16d0c5a0e8c62591971596314c627856713d2279486c9159233a3b447b5519d8c5a0e8c625915f232e45b48a38acb18a6323458c89d5233a1db45308def0b3245f28cecc6109d63bbc4ab8d16a2b3457c8cb916d0c5a0e8c6258acb18a6313c8a38c8d0ace279482190c722b23dac8ce8e0b13aa343c6368b8b0b32304464287bf1f0e465c565916d18a618b41d18c4b22be451c64691591ed616646088c850f7e2e2c6368e0b13aa284450a913b198a35727c3cc61047e13ac7c39151083a255c7c68eef1a662c7c8798d54a33b451c6758b87096634040058c8521ed456631683a31896465c565916d18a62c644f28c4f0ace410c86389e9228e457c4ea89c522b218b41d18c4b232e2b2c8b68c531632451c646915f13aa31b425991792339456667585711d1a058c6bf516d9a1a382c8cb914f22da45648638ae51a1a382c8cb914f22da4564863844d191a431469d915f13de29bc5638b071d362c646108aed1692306461a8c3121aa3f548988fd31c7216647ad917d0982420c5ee912522ef03446f85083969e27545918a2f0b66420c71e81091415))) (q (q (ReplayFast.packedGroup 6 0x343c54f91971942159c6278c4b1c1e2f1c647906711c215ec5658ac9176a04f469f8a251f4a043c80c8f410d72048444c8b591dee31445ee9041097a2f840728ab71b49304e1aa8b1f08e62d7465550af95462a848578b0096fb2fbc6b24bf18eda36dc5f88d64a04f318c630500d97163c32622d03318c1383e6878e0f153e465c6479067101e15ec6978acb15922894622900d177e0b743318ef72082409c6878ac91596323c08789daa04f31848138ae6a01b2a7c8cb8cb31df2383c531900d171a1f346764c45a01a2a7c8cb8cb31df2168c707848b057636dc2078bfb14c64462673cb8d19cd383e687900d153e465c7078c8f196615ec61b8ef9188a3bdc5be8bd7205e304c6758fdf1772168c6654b7da32e2a7c2bd8c451dee2df454f919719663be480688b3232e2a7c6598ef9144a40347079067101e34bc7058aa715462e347f0834118061db46408f35021e1d542848fa117a21f945df8d4118ed3cd66878e0f191e419c4078d2f15962b246a38c6118c6408c58f8bdd17c20e7c0768bbf1e693f7e5129067189e34d469f8c6311a63f7a622ca9f232e32cc77c8a25143240347079067083a34bc5c688b3188a3204670810f1a8e31842ca89d518c611cc1e44ce19a1e2b245658c8f2082419c4078d2f0a12276c2ca8d46978b343c5648acb191e4104833880f189e34d463185952046425c8054c459fc21aa46178e5f081e0aec5ca8dba96fb03445518aa11b86155467d90a69997343c8068c8f186e2a8c5508bd7182640bc6758d3f01a22e347008ccb1e1940be5658ac9205d304e5518aa1218a304c6e6500d9a1e323c5658ac9203230ae6878c8f20ce203c5658ac9164a28947d288571856419c4078b510ce61d5415a89c91c8530ae5ee8be122bf167c1cf87549b7b2f742cf8be097fb1db45fe8c909c1f343c54f9197191e419c407857b15962b245538aa51542383c6de9019144a3e9442b8bb506aa31044298ed519222efc16e850910763bda6decb8d1b7a2fd45528b9f1542373c5b18b211c1e2a7c8cb8cb31df2457c5e19067041229442bd8aff186a34bc53b8a751856383c53182dd201a155467d8b0098573bdc55b8c2b1f4e2df45e7810f1a7e31142b38f0f190a1a9c6e984530eea31446148981168a2f126deca9f232e32cc77c88b30d523c3a5becaa5173e2a846e78b2118822ed45128e0f153e465c6598ef922be2f0c833820915fe30d46978f4116662df46878c8f15962b244ed4b7d9a7e31142b387cd11662eec64286a71ba6114c3ba8c51185226045e2c9a71b4130ae6878c8f15962b2461e8ca10ace34fc08789da956f2a7c5288a7714ea2adc6878a9f191e29445658ac914ee29d404080eb15fa319c61e8ca10ace34fc08789da956f3e9c61e8ca10ace34fc0878b989a5b34b455b8da8a01b2a8c55082dd1b852e666878c8f15962b244ed4e0fa32e2a7c2bd8e0f1a1e457c50c8b990d52055c54f8c8f20ce29446978acb159229dc53a900d1856343c806915f14322e643548c8f15962b245e28fa9203130ae69f8d470ace27541aa8ca1187a30ac80c8b8916fa3e9c58c8e2a9c1f3bdc8af8a19173211d436385f50d52055c3858cb31df22a945518a770eda25ec7d48e0f15962b245518aa11b9a43cc5c38c7c9c1f303c5fb8b7f156e2ae47078dbd19c12df65b18db49b833d045048e2a9857419c5aa90b5179e2fda5cccaa51542397c5fa8b9918812f166878b55153e465c6598ef9191e419c1a18aff186a34bc5658ac9154a2a8c3c185f1178a34d477e8567189625ec34d8f4114562f745f088af1bb22f6c59f8b470c3a30a46158dc118a12f160c990b4a01b343c8af8c8f20ce2b2c564900d1a7e34d40c98bc51a1e323c5658ac92082343c5cf8a9f22be465c6478cb31df22a94550897b16fa2a145b18b8f18ae373a5e2d01916aa42da806d067128a2a7c5288aff186a30dc5658ac9154a2a8453b8a750ace33ac4e78ca1201a2dec61e8bc51f4e3c8c79090ed16c62e3c8658bb11dbe30a24e7ca9f14a230dc53b8a750ace33ac4e78ca1187a2f12808cf1b06da2eea542cf6d20ce251454f8a5114ee29d47d38c3d1fb22a14808900f1ee12a167b68a7714ea08845424b7da0ce251461b8b7b19d634fc8198d3496f7052481d4a8585223dc279ad0670eda3c3c60580131aca276471549cfa0ce25145658ac91ae92fde2cc8c2ca2bf465c8af8d0f01a22a7c6478cb320ce3be415d8bf7176a273c6db840f17f6429a8afcd0f153e465c6479067101e15ec6978acb15923bdc8af8bbf09160eb48208a250a12425c0768a1d17c21afc5ee8ae71c9e187c77e515fa0ce465c54f8cb322be2ed47e18ef90576273c6db840f17f6429a6eacbe9153e294453b8a752035419e6878acb159232fc6474fa5944a2d547d249cf95962b245e785a320322d545128f40a2bf465c6598a9f17ee0aec77c4f9190923e425fbcaa515422fdc62050c5971219246944d3b8d4e36a2686cbe91e4a30d46184c1d9a7a316c2bd49e793c2279c61890d517d244dc60e4d239632449a62eca6314c23bf4555d10f191a3e5a687cd0f1556465c62e8cb299bf265c7b6c76f187a3db46918cde9a1f343c6868e0b1a763dfe7bf90c49933316c528ca511932465a6b0cae11ac129ce539915f1896334c61a8f251896431c4e78cd31382) (ReplayFast.packedGroup 6 0x2f145df8163013a34d45738c39001615541648f7117ae419c1a18acb15922f5463e8bdb1dbd3dc655b9018a16734fc087830b1789411e8338109139a390a615cc83187a30ac8028c83187a313c8238d3f1a1e312c647906706862b2c5648aa315424514859809d15ce2adc80c88571872002c2aa82c91dbe37fc5ed8c7ca1672734833880f0d9235cc2638a2501d930ae6158555190a166460890b31eda29dc53a8f70a16745747ec4c2b98562efc69a906701aa2a8c55090b317ae37345e38873204e343c54f9197191e15ec5658ac920820c5477b901908ee1ae47ef5027a04e34fa859cbbf1a6a313c833880f178a3e440878ae712ee34fa615cd0f191e2b2c5648aa31542370c6ff88c5185640627b8c57108660f147b84c559a1e323c8338acb1592333c23b8fa52031333e54f8a510aaa317c3638ccf193639b25edcbc7095641c45ed8c510e362c1261ccaa71546354c6d64ab7953e29445518aa1171a11dc6e1917b0aa945166878a9f191e29445eb902f21163f642aa8b8522f5411e6878c8f021e0c2c5e28bd7205e422c7ec9047091140164e68c4f20ce1b2443e87c71a7e42fc573512b953e294453b8a752255320e68789cd153e313c8cb8c8f20ce203c20e8a510af62b2c5648aa3154229dc53a8c83189e2a9c5518aa1200a465c54f8a510af629dc53a9145139a313c83386c9156e21f43e38d3f217e2b9a55bca75153e294453b8fcf1f4e2adc5c58aa31542370c61c855514ae32147895005a00a2efc1858163013a34fc57385991b5a058437d823d185e302462a5005939a419c3648d7e990734d42cc8163145233846418fcf1dee3e9c8028b8b182232143df855521e637346318bd7001e42cc0768bdd073e2f828a2d12b1ded3f3e54f8a5114ee29d428385ed1f9d444e7cf8c62a0b7289c82d4e0f963e27348338a9f14a229dc53a8e0f15fa33843a98c669dbf2a8c5508dc2966f2e3c5528aa116c62cdc8b54c15954a2a845908b1f1b9e318a4e7d067173e318c58f81b31c552a166878a9f189e465c6479067101e15ec5658ac9177e2894284843520823bdc4bb86bf15cd427e6878c8f15962b2484f502789d6363a55bc9cd189e419c3cb81eb1a7e437c63150afa0ce1b2454f8a5114ee29d42f6913f1f9d33864e690670d9235fa707c6e5216140166279067200a419c54f8a5114ee29d48198f9f1f4e07ac63150059a7e0e6c8028c62981b2c647154c579a1e315c8cb8a9f0af6303477b8e0f191e34bc5658ac919c2343c62b9197153e15ec6068ef71c1e323c8338d2f15962b245cc8ccb20321ae48578c631df933866708d0f18ae1db48cb8a9f0af6303477b8c8f20ce2b2c5648aa71542298c16e90af1aca40644d88fa51812442a670cce11a8d315e6879197153e15ec6068ef718ae383c6479067101e28a455b84350dfa28a48338d2f15962b241aa8fa51f42406423b86b9204d2ade6878a29191e419c5658ac9073e2f841aa8bdd16b23d02606cd0f191e30345148c82981b343c5648acb191e410462b876d0b32276c5e28bbf0c0a303455b8d0f18ae2b245658a9f191e41044ed8bc5177e181460685990eda383c5288aa7154629dc8be8d6514c631745428ae7139e04348ae8c151bf92ade69f8ab7139e004c6058f68981b1db46978aa715463ea41a08c0b1806004c55b8c0d1dfa3ad45734bc5a0ce203c5128508956f419c4078d2f1a8e31845318d65177e198c41790cb8d7e2b9a62bcd0f191e2b2c5648c5714c6215c80c8b8d1a4940fe2ca8ac91596410483388e1153e294453b8a751b0640fc4948fcea15f0b745318e0f118a42ba62bcd0f153e465c0878e0f191e419c2bd8d2f15962b24615901918ae343c0878c8f1a5e432c6878ac915962a7c6478e0f1856406455b8c3d178e294453b8a750a8a18947d38a251a1e2c643b68c8f1a5e2a9c5518c831dfa318c5e28bbf0c0a2b9c0868dfd02c22fec6f84bc59a1e323c833880f04ee2b2c564909717c2287450f8bc517b9432e6a38a291905315e77b84770d72351c6308f9f18c52f163ca8caa99072b2456590411646419c40789d50b2a2eac84b82b517c2390c5a88bdc956f343c7078a9f232e323c2bd8acb159232842b38ab71a6a28a4641810f1a7e30ac80c84770a8a2f12641cd0f153e465c6508567156e34d45148c4f1c1e323c833880f0af62b2c5648aa715462a845428bd720823bdc6418d0f232e2a7c2bd8ac91596323c8208ef717ae2adc65085671a6a313c5518aa1177e21246ff8ae70aaa026c67d8df0990710d45e886bf15ce080c04d8dff190635025e2cbc51ded2a166878a9f232e34d45148c8f20ce203c2bd8acb1592142437e85951a7e3bdc670cc2b1e6b11dc80c4ab79a1e2a7c6508567189e2adc79a8c6314c6465c7078bc7191e419c40782770af62b2c5648aa7154628945ae8b991a7e06cc7d2901908ee3bdc58f8cab0f2a1db45ee8d6517c21a7c84b8c030c0a36b45734b9996ba28944008bfd821e3d0255bcd0f153e465c6508567191e15ec5658ac905ba122c77b8d3f021e276a79acd0f153e465c65085671c1e323c833857b15962b2479a8d0f156e323c5658ac917fa32842b38e0f0a8a34fc0878b9897fb2ff480c4f359dee1ae41cd9019199634fa6dec6731b79332e34d8fa497fb298c8338aa715423e941aa8bfc956f)) (q (ReplayFast.packedGroup 6 0x2a9463f859919163be263fcc571b5a159c6508c3d1baa431c54f8a5114ee29d45df8c7f1a1e2eb45528a9f14a22e146d68567194230f46ea917b0aaa315c8639197191e32cc2bd8aa3154229e48c18ef72256427c81f8bcf178e3c3c77c8c2f0576103c6dd4a79977e2a7c5288b8514f236b42b38ca1187a37548bd87bf18ae431c4e68b69232e15ec5648a7522ba33846178c0b2256103c1a68c011dee25dc79c4c7f9f4e3f3c6704bad953e29445c28a791b5a159c6508c3d1baa45ec3df8c57218e27345b491970af62b2453b8a7522ba30bc605840f069a2eb45df8ce11f9e44ac7d38ef710fa25dc79c8c00975b36b42b38ca1187a37548ae8c2f081e1aa46048599154a2e1462b90c7175a419c1048a9f14a22bfc61a8d2f154e2a8453b8a75191632447368efd0056359c63f810d178e2b9c8c78a9f14a22e146d68567194230f46ea917b0aaa315c86391970af62a8c5508d2110de3bdc631890f1c1d463e7d3918f163242bc5a28da2954b2a7c5288b851b5a159c6508c3d1baa45ec2aa8c57218e27348cb90670af62a8c5508a7714ea2ed45478fa7154a29d454f8a511b5a159c6508c3d14ee315c6ea90c714f227348338bb5151e3e9c5c2917b0f7e2da411788851e1e1aa46058e5f198a30045598b94954b348477b912b0cce33826d6cd0f1b5a2754647906715962b2455290191ff2343c7b68acb15922a7c8cb8c8f154a406462790671b5a315c6418f9f18c6431c62582090af629dc53a8b29073621bc2c08ef7202a314489a8b1919292ca66878f6d18ae320c5658ac9191e2a9480c8c4f20ce36b44ea90c71baa30f4625863314ee29d459483551b592ca67158b2116522cc458c8b1b202a306c5c58f051a222a7c528917a9a231efc6e38ba70c82253c5828c510e3634427fccd3f09d63fe459d90b69a231dac6884aa59eda2a7c62790671b5a315c6418f9f18c627548638a51154a2a8453b8a75171a273c6208f6d171a27548338aa5154229dc53a90331ff24054590812113b6373a620cd3f0a8a310441e8545171a2a945508b63166e45ac52b914510a5310680a8b191c562ed4620917b10a545166428f1093b7214c22d8c851886371c52b8c109b5b343c54f8c4f232e323c833857b15962b246d68d3f021e276c77b9145203236145eb8faf0d722e646314d859b5a34fc34d8d85021e313c5e2877315ce08ec6879197153e043c5e28bbf15962b24647914520322e34659906701aa29445538aa31b222edc6fe81610df63be46178e991fc136166878acb15922a7c8cb8c8f18ae320c6d68d3f228a40642bd810f13b63bdc8638dd5187a2f1c7d78bd70c923f646c28d0f15962b2454f9197191e36b469f914520322e340878c4f1966419c4078aa715462f145df877306ee2b9c715823b14121d545e88d411df205844598c2f1fc136167b69067128a29dc53a8b3116363c7c60d88411e093ebe6878acb1592323c6d68d3f228a40645c68a9f232e043c65990671df2289434d8f4111663f845a08d3b990a34ea8a2cccb20cd36b66878c571906166454f8d35218e375461e8c4f232e323c833880f0af62b2c5648aa7154636b46878c5719062a7c69a90c71baa30f46279197191e15ec5658ac9154e2a848a28f6d18ae431c6ea8c3d153e29445658ac914ee29d45e68faf226a3f6480a8b8522ba45ec61787bf00160b24207904d1b0a20f43128e1f1abe221487051459dee21f48a28ab72032215c8c0855518aa3b5488551819eda419c1a18aa3154229dc53a91811b8640541cd8d2b18c536b66d68d0f191e419c4a28acb15922cfc5c2902d1fb136b678986a9068230bc601840f1b5a2b9c35f90411a1e302454f8c8f20ce29445658ac9154e2a8443e8c91176a175c7368fa51e6a326a820cef72082181451280ec9907343c7b68a9f189e465c6478a510af62b2c5648a7714ea320c61e8c2b1dee4104333909f21662f3c42b810f203234fc8028c3d1a1e2a7c8cb857b1dee2b245658c8f208242cc6878f6d153e2b245658c8f213e419c50f89d110ae40643338c570d9229444f88a7714ea2fe46bf8d731e0a224c37289cb15f6270c3128e351dde45ec4e788531829401669a89cd200a128444986e50ea63f647828afb1e1e45ec312914d185e1efc6af8885081e4382802d0670d9235fa859d067128a2cfc5c28fd909423c8a817cb4915f530ae61590670d92273481781631afd40be81790670d9230ac8238d3f181642cc6418c3d15462a8469a90051aea333c7005047939a0c2c6bf4d759a1e323c833894515962b248ae84771aea3f62817cd0f2166323c8338acb15922a9c5518aa1017607fc8178d3f208e343c8178d3f03fe42cc6158c4f191e419c3648acb15922a8c55081631872380423b901910ae343c6478acb15922a8c5508bc51b7a406423b8a851c01411e69a887d1c02324423b8bb51f4a406261cc9d112ee4194573502f9a1e08f44d48c2b190630f464790670d92043c1858bc5205e3f645c28c4d1872411c4e88d7ea08f2f446278aa7154634d421e86bf15ce1f1c6a04c39821e0c2c833880f0d9210d45048d7e9b7b2b2c5648dbca1672f5c8598d0f17ae30ac6418c3d191e419c4a28acb159230e442b90190c923f645a7902d1e422cbc07f8be117ba289c8234c399a1e2f5c6418c3d189e312c6478acb1592) (ReplayFast.packedGroup 6 0x2ac660c8c3513de3f6c7908be722123f524faca4f13b2323c63f8c6922560e8c6258a6313ea31847e349f593de270c4e08d0f0d3627d41858ab11c622c6c71749f5949e324c64c912b0746312c6278567194230f48638fb71636323c6348d41171a3c3c64287bf13ea293c8cb8c93193244ac1d18c4b189e159c6508c3d1e1239bc11088f71dee43bc73849f59e422c5416d50ef893243ba645ca4f191e31a42cc8b4f07b627bc59189c322560e8c62589c11a1e13045068a891526322c2be8bd10eaa17bc47c85751d2e3b0c4e98d1302123c841e289f51a4a43245ee8ac51df9322e5278a9322560e8c6258c8f00be32fc6928ac51dfa3f1e7e590c896db293c89583a318962db461a8c19191a043c6304b6da2560e8c6258b6d021e31825b6cc7f179e043c5278c93193230c45f4912b0746312c77f8b6d07b62fdc5318c0b002637ba5b6d0c716723f2a7a4c8fb1e922dea783c30f060a12645318f071fc94426182914b16da4422783cf070d3e2db47e34a51845641b28c3c499230d31fe527912b0746312c7d58c351e4a31fc5248a4b1c2632142cc8c2c98ff293c5248a4b1926384c642912b0746312c64c8aab189e159c6508c3d1386323c4e08d0f098231fc3d08ee50b3235046ea8c1119d231847d38b4b07962c647df8cf111ee294263fca4f22560e8c6258c4f0ace3eac61a8a491496384c59c8fdb185232145bf8c0e978b0e7c51284c90ea9422e04388af16aa3762806cc8f0be615fc65f4d41992622cc62d4ed5985e3882648ca9d19212a661088a989daf3b5c76a81e70d5e16f454e4f459d8e3d12551ca251a0d458e6ea8c93185a229c62d4dd5992605dc62d51438a3e32fa59ccc69191d27d65a789f713ea3a0459c91431ba927e616d8ef5090e323c6348b4f144e1d5415a8b2516b2282c4fc8e80a13b0a448074fcf944a142257ecc9319321b943a98c6495971264658501396360884809512b9926343c7f550858f863c62697ccfb214d3e6e7cd9196a037431c526901a954330cc5f18cde987f30fc80d4bbd8d22058452f8bbc954f28ec65f8c8e95ff270c4e08a35052208847184e3b925238ea564c9ed1f4e0b3469d89dca1d330d461489dd020e32143538cf4954b27348634c379ce2431a57ccaf9186137565998a3d1e3d41961158b9b171e0b346964ef9958e325c64749df9422285c2514b27983a402e5198a3520153e4e429827f1f253f0e5098a111b39315e62b8fc315d23ddc7f54b1d8e462c746554bf393da2fca83acbcd20e9341e5d98d06a32328cc8c84f9994663e6285bcb55032642da4eecb8b1e193d5e4ee8f569e9f27747a74a6b94d62c9a52fca5f13bd2a7652f8a9c978328545e04c5b98ae316c77c4e6f98b615ea860cb6121813fde5308ff69f6b2b147da507385ba41ca86ecb6121b92a7e54f8e6ea2132e048845101953e4402891c1d1224544665319118a0f7181483d4ffd815e3ff2670c57119c142c658e90b093a327448324fa3945e3e8a822c37520892a3e4e68a8e9f5729347d54de98c0a340a755c6e51c6d406e80d8be89f732d841e08fb894cf337c2bd8be518b5297652e8b8b0a1a30441a08c850f7e294c5ec8a6716c23aaa6e2cde91b89315e6599197949e465a833cb4b02e22bda53bc84b0c3238a2782ce71199229bc7824ff196fe3fc27b6c2a31b39415e82b8f3c9fcb298c7f24f8d82ba298c301911c9e5b2d2c78f4f79964a3de280ec1630a11307654f901d183934f654f8d3d183a3fb47968c929fd72a7c60e4aeb953e18b45758feb1ded343e7c68d0e94f72a7c53d4e13953e384a755ca9f1d553c167b68f04959b2a7c5664e23953e388a713ca9f1c4d389654f8e249d5f2a7c7574dad953e39ba70aca9f1c29399e54f8e6699bf2a7c69e4cc999be3322647cc8f1a1d294625a8a9f949e2a7a854c9ad21512a7e53a8a9f14a236b42b38ca1187a29dc8338c571baa431c61b8aa519d643a45648ce11f4e27343648aff186a2a9c5508d7f177e34bc5988b431c5630a45da89a302ce32441288c2f182134be62b8dad0ace328461e8dd5218e30dc5528ceb14ee29d454f8a5121d22734828906699c327345a490509593315c6d68567194230f46ea90c7186e2a946758a7714ea2a7c52890e9139a419c5648aff186a36b42b39067128a30dc5528ceb18ae328461e8dd5218e29dc53a8a9f14a243a48768c2919c216643648d2f0c82411c0b1809d1a8e3bf48428ae695933e9c5a49050954b2a945df8b851b5a159c6508c3d1baa315c8638a9f232e15ec564912b1dee2b2c0058c850b323c4a564caa51b5a159c6508c3d1baa315c8638bbf19c12a965528a75153e29446d68567194230f453b8ac91f4e2bf462b8dd5218e27348338a8f176a3f3c5c286c9154e2a8484e8c910b3209446178f1295fb315c6d68567194230f46ea90c71f9e27348338a8f16321b2454f8a511a5e29dc53a913f18ce2bf48b190471a8d2b266d68567194230f46ea8c57218e2a7c8cb857b15922a945c28dad0ace328461e8dd518ae431c6978aa715460c2c04e8c6115ce166411d8c1106823214601800b1a821d746264ac9959244ac77b8acb00162ffc642887b201a422c5e78bd717892b266d68567194230f46ea8c5719c2431a565cd0f191e2b2c56490c5209a40645eb885717892a9654f91971966))))) (q (q (q (ReplayFast.packedGroup 6 0x312c77e8e0b14de270c64c89c11a1e31846f58c8f200e0a44807810f05b63bd464790071b3537ae7668e8313d6121c0378b7b1bd642244e687cb21a53d2658c8f48a1132fa4863876d21b9366e25e8fce9e53343c7948d9b19693bb63d08eed16962d546ec50dd97d2345486e90c69673121c73c812d1d161e547cc4deba2560e8c64784c117920f044798bdd1aaa2d6c19c8b1f1bd5379e64790071386270468786c51bce3adc84e5129a32e44ac1d18c4b1dfa382c5378c931cde326460c90fb186a334c8948c611672431c4e690890e9e23cc8838ef6a11329bc2cc912b0746312c77e8b3919de30446428b6114ca3cca883cd5519fe441c4b74cef949e324c64c90fb218e273460c8c3519a644ac1d18d0f1d3633bc539516396c2426c6084b39a32e44ac1d18c4b19263bf45328e6f1672382c89583a318963bf43b69163225231846498c9914de306461a8cd32112382c89583a318963bf43b69163225231846498c9914de306461a8cd314ca323c2608bc9078223cc5ee8d550672143c660806f1d823b446928e9b167e03ac6d15089a1ba3a6c47d80eb211203ac47d8339195e0ce464784c11dea2c5450490991df2043c25e8b08a1332f745ad8a091a1e1e54660842111ca42646134caf8b42236c2e88da31a162ccc3fd8bc1195d42266aa90891de23bd45368bb5021e31ba536cb6514de324c64c876d21ba3a6c60c8c3519a6166447d8a651a1e29b464784c1167e2d346078ce90d522e7c7318bf51bae3742536ccf107de29b43b68a651a1e302c0098d65177e043c86c4a6d97ee3c4c5e78b7714da35945df90d8a113323c89584c10b42368c6918d0b167e2d345f387fb181e33a46a18c851a820ab45cf889921112ce677b874f05ba2c044d88f4716ea3492637c4bd1b1d436651290d89baf375c44c8c6ea1131a9c6e95129a32e293c6498c9914de306461a8cd321f644ac1d18c4b1dfa29947058e6f191e270468784c118b60aec4bd8dd5185a30bc5b690c7139a44a474d8b8b22ce3bdc57e86671ff619643628e911d7632f4844917f0c4a33a4512909910ae1422894ca4f1926326487d90c7139a306461a8cd322560e8c6878cef22512db65278c9319321db47795163a2560e8c6498c9916322c7c74d8d5511e6437263fca4f1926326489583a31896313c63f83db22c631fc1ed8c930b322db46ea8c2d06822ce46ea8599185a0d041ed8c930712436c62d4b399672126486d8c5a9673465c59c8c7f16da37542cc8c2d190a1a9c61783410d522da44f789c31496324c7378c8f1382343c2608f5121de31a442b8ce9171a3c1c55380ff073e2bdc5c98b9b025a0b6c75b8e6b1d2e3bd45908b9713a615146d48dd304562f4c77b8d7115fe41e42998a1b01d93c1e6498c8f192e316c15d818b0a3e38828b1caed1e4a33ac6868e0b22c62f9c1c48f07218e3bbc5a289ef1926326461a8c6507120c3c58d89d307b642fc7dd4b45968a3182777d16319262f9c78390c7071227bc64c8c3518ca2c6c4e9912b0746312c1ed9173168a318434d8e7d12de411a5a2cb7f061e324c789834121b6316a783d12b0746312c77e8a6316fe34925c0cb811e0d458e4f78c93193230d46328b1b13a644ac1d18c4b1dfa458c6308b45093244ac1d18c4b18c23bf470583db0b3230441a08ea9153a42fc8634b4593de324c64c8c3518ca2c6c4e98a0f1646343c74d8b450d3639f47778e2f1c5a1ed447c810f144a3d4c7238b2b16b2042415a81d51a3e32d45238754a17f44ac1d18c9318b6029c34d8ca31cfa25bc85f4a9d94c643325b8cbef17ed271653183db05ba271434f89b1036e349474f8c0318122dc44338a95153a130c33681191bc629646fd4df9936230243575163992632648b18e9b22c62d146498c3518b60aec4bd8dd5144a293c4f78c931932319458d89d3141e0f6c591917d185a410c1a090c71d5245cc5d38df91162168475e8d050ef6324c64c91731bc1458e24c8c9307b6316c86d834122c52ce663f8b6d1baa16646168c0b00260d041ed8c9316723be462d90db071212648778aa296732ce45a789ef1926323c2608cbf17ba289c52d8eeb1f8e062c62d4eeb991e13046748eeb1e592a8e07f8aa2a1df293c89583a31896313c2b38c9319322d245a18af995f234525b6cc7f13de323c2608b6d21de33a488d89f89dd713046478ce917ba2d4c5a5911b169e2c8c4e189c11a1e04b416d84870f423a5c7728eeb1dda2c6c6ec8daf145635ec74286091f2a1a6c0d98f4f0bca27dc05f8df91bc927e65a589c31382343c5128a5b1e3e04b474b8d0713f232d252dcb4f021205bc52d8754a1df31fc5a7859916da35045c68f0f0682302c0098c8f18d243bc7e38ef9073e03fc5c98c3b19162da44f7912b0746312c5128d070eaa2ccc47c8a5b1e9a281434d8e1b13ea3bfa7e3ca4f18760f6c4f78c9322560e8c64784c1197e2f7402f8a270afa2a1c5028a5b1f9e1d545df86bf18b6147c75680a71aca328c7058fc694ef29dc67a8d631b5611a45798b9f17b237da52dcb231386270468785ef11f23a5c4e98d12a1df324c64790ef149e19b45e88c7f16da2e346a08f0f068230ec6458c8f18d2302c0098c850f7e331c5b483db22560e8c6258b931df2386c07f89f51dfa296c6468ab105b63bd47e78bbf1be143be65f818b18b5) (q (ReplayFast.packedGroup 6 0x316253accd5108628da894cc19186a319261bcc37170a44a284ad095191d44a6894800b190a2daa894cc37225205746805129986e2e142cc9129190a3c4a894ca4f1492292c709912b0746312c8948c8d1dfa30dc8ae8c0b13522a5c5b48a65170a29d46808ce50986455a894cc371926326460c8c35170a3eac6699129226e279c63f86a9190a1efc0059115228e44fc02e8ee51a462f9c11b8c4ca22b293c7d58c37170a2da454b8c8f222a2d846ab9161229632fc5358acf1cd531fe8ae8c37949e323c61b8aed18fe31a47e54c7f949e30dc6498c99229e31fc8638c5d16323b4488a4c5d949e324c61b8c99229e431c5279197192644ac1d18c4b193231fc5378c5d0eda3d24737859914fe293c61b8c7f14de3b4488a8c9322560e8c6258c9918ba1db47a48c8f0982280c04380f519d23ea460580131aca2df46aa8a4f1926326463f8a6f186e323460c8c3519a62bb476891151a8a1e84772882d16922da45c88c8f09822f0c5b28da1149e324c64c8c7f14de30dc6468c19186a334c5768ed1222a3514243812d169244ac1d18c4b18ba1db45a78b23191e13045d78b7f1e9e303c7428c8518162d0435380131aca2efc73d808719d235046774e7b949e30dc5768c93191e401c64c8c7f14de323460c8c3519a635147618097090e39ec096882d13da3ca45218d829b432f9c2738da1010e33a45c68fa9173e37ac3544b7d98f2122c67e4a03949e30dc5768c93191e401c64c8c7f14de323460c8c3519a63b4488a8d451d86025c3d08ee5105a2d2489583a3189631743b68da109ce280c5f38da516fe2efc5be8c0e94ff3bdc8398def1dfe004c6ea8c0b17ed37ae5358e6a99df2f1c4c08dd3055a350a7a4d197149e324c64c8c7f14de30dc6468c19186a334c576914f1cde323c7a48a4f18fe29bc61b8c8d15da324c64c8c19186a334c8a7912b074633bc67e8deb01d229fc6aa8b1f2246293c58f83391926326463f8a6f186e323460c8c3519a62bb44e6918922dd448e86390cd1a4a44545bf912317cd37ae5278cef19fa31fc5378c37191a2bb46498c99183230d46698c31229e44ac1d18c8f1bd62c646a28ff305b61d7c6828d55227e2d94863876d1fed37ae8448c691f953d2677b900705223f2c8638ed11e924452677ca4f18fe29bc61b8c8d0b3229943a7916320e633ba61bca4f232e31fc89583a31896313c6498e6f1c163bf48948ceb186e293c89583a318963bf47058a6f1926323c64c89c10982401c6f590dd1d9a0a44807812d05b63a447498ef5197a41ec65184b9021a32d451c8a27197e37546f38c9305b6289c6ea8b4f164644ac1d182b518b6282c4bd89c9138e2ce46aa82832069379e3aa885719d2316c28f8de6996b323c8038291201e0b6c77a8ec3025a21046878cb50bc20e7c72e8bd31d6e2f3c51287549d6f04346498de718b530de77b8c37232e324c7378ef71d6e39148cb8c931cde3bdc75b8bcf13da323c2608ce922362d2c5128aa31df2296c2608c8f19d22d5488d82db090e3bb47ca8d7b1cf620247954a5b9e3e210452d4c3798c227b44e18c8f1382343c260869b186e33a488d878316962d545128d531ea63c7c4208e30986f1d3c532869b191e043c6348a25186e0e7c55187551666353261bca4f0d36043c6498c8f18d2354c51289ed1386326489583a31896313c2b38ca1187a3c244e08d0f09823be464b8bdd05362d647a98f590d8a38c40418c251a8a3f3c5c68bbf1a4a41d461b4d53944a343c09682db1dea35ec3aa8b59073e32d2722c5a318b53ade43e874f14ca29bc4f68c93191e32642608c69144a3adc6188cd317d221047228c93193227b4532874f1d6e30c45f48a6f19a6323c634887d22560e8c2608bd1073e1afc64b8ca318b608ec086886312f637ec0b0823d1aa62fec76985552326244456c851f1c02431c6028ce9178e10cc87788571dda3c8a722ccd919d211dc72282db1a0a3c0c68a913f218e2fc415d8c5a9e0711dc5c78f029c8b21046a28f1f1a2a2cfc7814eb7949e21f45128c93191e31a489583a31896313c2b384c1186a3adc5278c3519262d3c59189c322560e8c6258c4f0ace328461e8c991382343c0848381108230a474b8f61061e39144e68b6d218d3ade75b8bd1073e1afc64b8ca318b608ec086886312f637ec11e8d531da615544888ad90a3e38046148ce9178e3f6c42b8eec9d6f323c2608cd919d23eb4617840f10fa324c23b8c9b18b533666478c691696215c78f8cd90ea940d681a8c2c9bcf323c260897b09c238845128c2f0eaa215c7d68ce8a1bb293c6f58c93191e401c89583a318963bf45328e0b13da32642608be921ba12844e689ed1bce3adc3338ffa9d6f12844e689ed1bce323c80389c31382343c74184871e4222b43338d78a1bb431c3b6848b2326004c5fd8b0b18d643740098c6b0d3e300c89583a318963bf4245876d1926323c8038e0b138627046878b19169205245bd812d05b61e8475b8e911d263a5c77a8ee5197a210483d8ca3021a27ec705912b074627047488cbd1d2641ec6518c8f1a1e2f3c5e28c97196a1fdc5138dfb0eaa2f2c3c984c71b3639024fdcdb7178e36844fd8c5aa1bb437468a8bc9078223cc5ee8d5516b6387c6748b4b106e289c42b90ab1ca9366e3fd8d429bd7293c4f68de71926323c803912b0746) (ReplayFast.packedGroup 6 0x27cc5649147186a30646148c8d02ce318478884eb1c621aa27a7c8f721d217bc64985751d863f6c7a78d23169e44ac1d18c4b189e159c6508c3d191e32646878f1f15ee3a145d88c971d0e2d047a58ac8a01f403c7d18e829c630f244f3c42f13cd35e66918b23186e28a45a789d51a26270c4e08d0f02c635e41e284331d0535e67618ebf1af214a47904fcf9f9e30dc7c88a29191e13047188aa701fe0e7c66c875501da33a45e78bbf02c62e6c7e64e31986e0d546918d0f1d0e3f3c71884c11926323c42b8ce921d22f3c6878e87192e30dc514912b0746316c50e851f1d02101c5c68fe1190a1a9c6d58cf5173e11dc7e04fcda2560e8c6258c9319322e344f98c6118f2453c65190c7054e3f346f849f3971a43a423b8ce71b5138c661b8a291a462d647a64d23992639bc6918e31186e23e46478c691f2228a44f989c3090e2704687909d0b2a425c4f585091c9a2754359862b143e187c5af84a29c633bdc8748d41090e324c6478c691fb623e47e78d2313e6326489583a31896313c2b38ca1187a3c247378e3113de3514420909d201e10cc57c8f1f1dee43bc89583a31896324c64c82cd2286001c6218f7d1556318489583a31896313c2b38ca1187a406c52e80d113ba2fbc6f850ef95f639c487790c7061e1db45308cf89c63121c6498c8f18d230dc89583a31896313c2b38ca1187a27cc4e18c991382343c4f58e31164627548cd88f919263f3c89583a3189627cc64c8c65186a30646468c61189e159c61b8c8f18d23e447058ca3090e3f6c61486411625466e7c28b4923363c7a874cc8f053608ac65f51439926450c62d4d2393e6270c2438c371382343c88d884113d638c459189d523352be689583a31896313c2b38c9319322e3c5c18af8a3372d3c61b8d0f01fe04248cd8e4ca237323c2608ce922363cb24f9cc8f18d227ca8a1c2cd191e41948a18cf493e727b447c8487169e324c89583a31896313c2b38ca1187a39bc6478c9909823f6c68e8ef71f4623dc4fb89f31a463c7c57b8bb11df2325c5ee90e91a4627cc4fb89e3169e323c61b84c11e9633a45a990871eaa2c9476450e99f563e9c87489e3186e2d4c8438f55164a3b22874cce905360b3489583a31896313c2b38d4121d13d2e23489f313ee0f144f0912b0746312c62785671e9630d460c8c29191a2e0c6a08e0b020e0a6c61b8a2f22560e8c6258eb31b5633d45a08b9f08ee309c6aa8c61033623947e54f4b992632646188fd517d20b348638499089a3d2c68d4d2393e627dc1e288f713da27846498c8f193230dc2608b33167e2d2c6748d230982324c6478b4b19d22cfc47b89e122560e8c6258c4f0ace328461e8c99186e3be45cd822b14523e447e7839f0eaa03b45e78bbf1592451c61a8c19191a382c6308ca31eda04646d48ee51b95348e65f8bdd145e309c0cd88e51a4630c46698fd517d22b948634d238536324c89583a31896313c2b38ca1187a326461a8c191852350464681071a461a9c6428eb313ba3e9a691ce0b22560e8c6258c371b5633d45cf84771aaa3f2c6304eb392e2001c75981671a453f2e19c91909a470e246ee4ee59dc221ea8a3c4c1191e2d2c6748b3f1faa0b346d48d1b1886001a7d1cc8f186e13047918f211f4603fc77c8bdc9a3b30dc687892904423472884c69f0026331c58591089f9f323c61b86fd021e31a47e751158eda29846f75197971a3f8271dcb891fc531fe5168c7e948f37645238d969d2f2d845554ebb974220a462c4d079df213046478d0719d230dc514839f0b3e1d5475d88f898ff2d54773c1931e993aee5aa8e7d86aa3d32762cc3714523be41cf84c1191e341c674859f0eaa23e45aa83551e99341e6498ef9186e28a4683839f22560e8c6258c4f1cde32645cd8ec5171a39f45eb900d04561d545768f2519d63bdc2f780831d76382c61a8e9b138616547738b1913aa31fc6308f6d1d2e38ec6b84e7d9df230dc5148d07171a293c61b8ec506aa39145cd8c371452324c77c8e6f19322e346738da908ee3db477b8e0b0b2a425c64688f91d36275458c8e7c9ae335046498c9918ca242c2f08ce71ae22f4c6e94e979382343c0758e9698ff13ac6c7c8fb1b1d293e5cd8d41149e36a45e38c7f1df230dc514912b0746312c63086fd09d62c240418ee71b1d31fe5768f0f190a002c8264a4f8d4e32146a08fac9d2f020474b4ce78d4e32146498ce718b53db661b8a2922560e8c6498e6f178e11dc2a2864d1dee35546a184c90b2a425c23980e51dea3db2722cc931c893b166a08ec5149e2e3c5cd8ef9186e28a4683912b0746312c63f8b8f1736324c3128da90d4e32147f08c5a98ff31fc5768c610dfa2c240418ee713ba32143538da9178e465a63fcd57001632147875197a2560e8c6258d8f18c1341e07f8d06949f0d5461b517d949e45f2779ca4f1de529ce5278a729557293c5555159949e4562686ca4f1a193c965278f249d33293c74c514f949e453a8bcca4f22f145ee527917aa2ff293c8bf510f949e443a7c4ca4f1f1134d65278d349def3bdc8cb4c4f949e313a671ca4f19c539b65278e6c9db7293c76d4aaf949e2aba69fca4f1a7d3d9e5278a1714223d9c69a4c8d949e3232576ca4f15d93b1677c839f186e28a45eb8755010615d461b89d506aa3d6459d8ec493cf2b1462c515795e6))) (q (q (ReplayFast.packedGroup 6 0x3a445cd8c931df20e7c68788f9186e28a47378f9101da2eac5df81631f9a3bda741cd231d06396a748cc371452324c7378c8f09822f74748840716b6394433988571cad39466748e511a4631fc7a190e9191e32fc68788f9186e28a4691912b0746312c7058c6108ee391471d8bbf12ee328c35f84351caa001c7408e5a9c7744ac1d18c4b1e86318472284771c1643a46478cbf1a1e23e461b8a291a4638ec89583a318963d0c6308e4508ee43a46498c8f197e35046478cbf10c611dc8748ee110f6372a6a0ccf50a3e316a71dcca310921afc21a8e55000e396c6548e3a98ff2bb45c490e91a8231fa728cef706ea395c7288c271d16239450f8b1f232139568748c931caa33d27a1c4c1191e2f747488b5b186e101c514810f11a63d0c6bd8e8b0ba22c7c7cc4e918982324c6478bdd197e343c47c8c37145239bc4e08e9117ae0dd451e8a410ce63bdc6748f4517ae44ac1d18c93179e043c7e08ec71a462e340038e5b19523f8a7a2cf450dfa10d435f81931eb2255c23d8b5f13aa128a7a2cd231a822e347a2912b0746312c7058c611aaa2e7c4f94f4598fe2bb2748c4c1191e2f7472b8c371a1e23e47c884c11926323c5ee8a291a4639bc4e08e910982323c42b8ce9171a44ac1d18f450982323c42b8ce921d22f3c63f4f4595da396c7058c47173e3552748cef70b2a187c5ac8a1f1ca2309c748839516be27542514c9999263264576914f218e34a45f690a69d8f33d472ac51f18b5395e5a88d0f11f230dc51485090eaa2c945ac8e951cae39547ac8693056a3b1a74acb251452142474a83670fea3d12687cc931cde323c2608d0f1dee39dc84a8d07179e215c6748b8918fd341e6498e6f1a1e3bdc73b8c8f0982341c6748f4d17ba293c7439175186d3a1e89583a31f822e6c5c4909519263a1c6968c5a98ff3c3c642800b2099293e6498f4d0982323c5ee8d0719d239bc6878ef71cee42545274f4d96b230dc51483551e99341e64784c11a0e30dc5a98a2906aa3d32683cbdd1a0e2ccc61b8a29186e0d547a64e778982323c73b8ce910ae30dc5148c7f167e341c5ee8b531cf931fe6918aed22560e8c6258c7f18c213046498c8f1cee33a442b8c37189e33ac7378d0f1dee28a477a8dd5192632645a68b471d362f9c32081671e2232143df8cba9deb341c5ee8c3716a639f274aca29056a1d5263fc4c1191e39dc674885718fe30da73bcd2315da382c6498e6f1a1e3bdc64790e91cee3a546918aed22560e8c6258ef51dce3bd46498e6f1a1e3bdc8748d2322560e8c6258aed1402339c6304e95997e3a543538c85171a35047874e95971a35046d5851f18b5396e576912b0746312c773c10f1dcd3bd65c68c931a462bb47058e771cde343c77b90e922560e8c6258c471402318423b8e451b51311e874912b0746312c5e7810f188e36a2527cbb91a0e2cfc6918a4e94032ee46838b3f1a46293a773cce718c13a0e0038ca921893a1e0038ca91a513a066548e3a9f8311dc35c8fc09a1f343c74084c906ea3a1a740cc371452323c2608e810c3e2f74741810f1a0e2ccc7734e83986e16547408d0f0c3e3a1c4e089c312523a0c1cf8a29212e17bc50085e11dea242c72d8bd305463a542608c8f17ba11cc73a8e731a4644ac1d18c4b1d7e03ac6d28bc7010e26046748b9b1d8a27044e18d0f186e24a474180eb0b2a187c7438a29212e17bc5008b2f165a18ec689877b21413b167628bcf171a2bf46e98a1f09ce31e47448d551a862d7c2bb8fb5201a3c945768c351ae2318263ccce718f12bf65e987e29d7f30dc2ca89c11386343c74089291d0628a430f8e87212e15d475f8a0115fa270c4e08d0f1fde3fea57ec9ef0982323c5ee8b9308e62f24691912b0746312c57e8e0b18c235545d08f9695fb30dc2ca8d0f1926187c74389c1138624a47418a29212e28042ba8ebf13de2f2464c8c8d1556306461a8c3115fa42227cbcc93193244ac1d18c4b189e159c6508c3d1e123e5c80d90c716ca39c46868b8710de33148378157151644146f54f97a2560e8c6258c4f192632647cb8a4b1492324c64c912b0746312c6278567194230f47848ff715f6399c5c3815719893e5e7928ceb186a3e5c61890889fef2d943b68ff695fb2bf47fd4a0193aa30da740cc3713aa30dc5148e810982323c5ee8a011a0e2ccc1aa8f4c940330dc2ca8a291cea287c63683c89d0330dc5148b591d01360e6c18a011b39348e6478c371a1e348c63490071a3a0b6c7618ef51452165484b85091d0e28748cc4d1d991e31a48038d2313862704687909d1a3a3a0a634cc931cde3bdc6478c691f9d39de73b8e7922560e8c6478c3709822e7c5cd8d5517ba003c58f91909f9f348c6478c371382343c2608a291f9e15d477a8ec3201e33a488d906710823a1c5a98e530b66270c741500f9f9e15d47618d231382343c4e1900f1f9e15d46bc8b23138635045c68ec31fb630dc5148d23191e270468784c11e9e292c5248d41171a43a44f78d4515920b348a1800718863df453d4ac99926326489583a31896313c2b38ca1187a3c247d38e71218e29846924f4f9d062c6c4fb8f4f16662b247408bbf10921bf45ee8b9b1f992b266498c9922560e8c6258c4f0ace328461e89c31382343c74188f713ee30dc4ea8d41171a43a473a8c8f09822ccc7408bdd1736) (ReplayFast.packedGroup 6 0x32346268e9717ce43b45768ccd14e22aaa894ca4d108244a26bdcf431e3a3c845a590691dee0c4c2888f749d2f293462690f7190a1efc7e48e972295453e526914f191a31346bd8aed152e2e1c5b490f7199a1aa46428c0b1eca2aac0058a6b16c245846948e6b159e389a6bdca4d218e0f142198c65183230d2626cc8d183230d464c8a4d18fe3d0c6468e9b229e431c60c8c351db216644e68de1115a4204576815d170a31340058c851ed1464663f89d30dca199c6bf4f17a0d23bda8a4ce4518962b9c1d18cdf1426285c8a4506995d239ba6bed0e909d635f24f2ca4d13ca27a47b04c879716321c5b54cb3986e28b45eb8b2705362bac2ca8cb316b241a2755cc37139a24a458d8eaa9dff31fc0b189fc9f9b29945b28fcc988b30dc6228efc99fb275c61b4b1d99862a965818be09db730642b38b8516fe33ac76d8c28966b3a0461b8a25164a313c69f8c4b097a2ff482a83a3166a0ad466f8e431c122a92613ce81056a306461a8f811fd60e8c6258c61097a415287eca0f21f930fe5268c3e9c47293466f8ca1187a3f724efccbf13bd345e3538d1716122e347e08e229a971dd46a54bfd986e289434d8bfc9f832e6c1158da89b9727541aa86e89a2f2e3435c8e6f0016345c6e5869b036632047e08f7f184d372e61b8b8d1fc2302c00982cd0d722f1c6e58b1d1efe32347f58e8b07463b8467e8eff173235525c9cb8d16d236ac28f87751b5a2e4c6f54abd8d4e0b6455e8dad173636aa55ec775157a081c78b857d15123cfc6d64b1d986e1ae446286a71c16318477e8f3b144a043c5cc8f411aaa2d041d18dab0a3e2c9a68bc6b9178e39bc1aa8dcb1a2e38ec61b8a4d06aa0b344628bc71efe32347f58e9b074640cc6948fc115da2d748958b1d2251372e6318b1f1b953a2e5268c3721f63a6c54790c69a2f30dc65f8e0b18c22e6468b8d55184f3fac1d14dcb9c76312c63183a316ba337c5088caa9dc3298c3b682dd1ac935061a18c369d03203c61b4e5591c230da71dc277186d391639c8c36997f107461b50e981aa30da7a1c945186d417e1048c3698ff1b2461b51938916464a580ca4d18622fa458090c69adf32a46ab519394c6464a7f1c599185945c61e08a651a52415c8b88696a0af2b1453283c120ad338e5c4857f1a513f0e5c28fc3149a338c5c286a9190a002c7f18d6f1b59338e7d689891166338a7e1c3411f5a22cc19a8c5b202e34a26b7cc85001615fc6944fe38be63f8a5b8cb71232529de2cc9072a24f2c6407591269db3293428385ed18c943d658f89cd21e9357e5c38f7d1abe12647d54ecb970e34a280eca2920392ae67d58b61157132c66428bd70d4e36aa6d2cc291e4a3b6e1e290eca2e729345918c370d9243546188a0f13a62fa486391731c861dec6f04da7949a0f6c6d390db14323b6a4e1cc3711c20f6c6ad800b19f633544d48b0b1a3637c44218bbf178e2e944e189c1179627bc5d48bb315d636946ad89a91616346c62b862519aa0f6c0058cfb1be2210c7c68def152612646588b0d1d963b646548335170e2f5c8608a77201624846b74a7797ae057466f83db14ed36966d28fc318fe417c1c84a7798662c9c0c5851f157629da63fcda513ee367272bcaeb17ae26148608a669ca3382c6258d551f623bf45ab8b1ca2f729345c2917b1cb7002c6944bdd97c22f72629cc530791419e61b894519862ba48338be098a7152c3744a5195d6315c5288a669f1f313c2b34b03958e2f926dccc37101e36e2647cb03191d402e8058c8e964f2c9c6474cb39966299c20e89de996718b465984c11f1e31ea896cc8f167e44b280cd019191d40a68148c8e993f327c6474bdd97ba323a7bacf75191d3dde7bb8c8ea06f020481b4f3b97362b142178f3aa03f2d4c80f5085a10a11a46294aad9fb230f47b08aad19d6306264ccc370d9229346188cd317d2326468a4fcd91e63cca643cc871a1d311e87b8ed1190a384a4ffc9ff1e453a0e5c781211b5127fe4ff8f1e993344fc8634ce7973e348e2a28da8957319047e24abb95762ae47544b098a3e0a6c67a4baba19e30a2875cb6114c234a400589a919f62c2c8758deea25730dc4a28d44992730dc4a28b4911ee38dc5208f2299d32c6405f808113a638da77ccb83020e36aa54fc4b31e31384e5248a4b1c252fce3a78a6517e53d465508c5a96072c7c5815105897a132441750df8b462a8462d50ed986e25148764d0f949629247be8d5f0932295c73386a91e25444e61b8ceb1e4a444c69a516394ca1d3c8b14e91949a30c45378cd31f0227343648cdf07463a4477b913f22de27f468a8d0f14e22bb2687cb6118962734630823f1dfa437c6874a71970e2d845388b9116d2166460891050d520d046428f51001639ac6949161159e2a7a687c74f14ca3d1c0ab8d0f1c1635540f58b8b1ef93a465268a6f19a627343648cfe9a1f44045764beb970a3f8c5f58fe0986f323c61b84c11452343c47c8e911df233a46498e911df20e7c68788f9186e28a489583a3189639bc5cd8b8d17562c243aa85950dfa2f5c77b8d2318c220f423b8ce71b51348e61b8e911df228a468788f917562c241cf875517ae058c5df8b8d1a463262674cce910ae457a5d5ce91171a2e6c6498ef91a4639bc5e78bab17ae132477b8e83188e2bb47878c85001641325d5c10f179e)) (q (ReplayFast.packedGroup 6 0x3eda7c2ca4d1f093e0e65f8f829a5735046954fbfa0be3efa678d05f19e13e7665f8f9c9c9f393c61b4a899c8630da7d8cfb1221d33fe63f8cfe93fb31fc4fe4d039d02340a57acf4315e93c8e7a18f229e433d0c7904de198fe37826edd05f1bb537666a08dd89e3f3d0c78f4f1d9e863c726d7cd411b5d32ae71d8caa9a17417c6854da3a0be368a6c7ce551b39366671d8d989b2f35046cb4d959a8236525b8ce8101d943a674085089b0339546c04d7f98fe35fa68cccbf079137a674087549a7b3a0421a4d7398fe35ca6b5ce451ad5309663f8c249c0b30dc6278b0908ee1ae47024a0d9d023d0c61b8b4f164a1d540b782b51e3e390c59989c91e813b5628f8ed51fcd2b168878e8115223d44593897b03162b14533837516b22ff45068bcf10ae315c28f8d3d1ea22a445938ac514ce0dd4506885718ae147c5e7818b12f60aec75683411fc534f66308d3d1d5a029c57386bf1bd134f61a09196941b3a0461b8a9114ce2d645918a0d0eaa3d0415a89c91a792b1661b8e81158a28cc5488d19164e3d4450690e917562dc46a0818b12f60aec0bb8fe3068230bc756840f17a62b6428f8d8b17d6327c5e38ca710ae2d545a58d9696e334fc6658bfd021e415462b8b330a1205bc45990d117ae2fac65350e9958a3d445498ca1187a27948748bbf097a199c5b88d3ea1d329348748ca1187a27945628d191ea225ec5488b271526363c7a18ca1187a2b146278f81186a2a4468c8b2714663fb47a8818b12f62a245d289cd229236ec11d80a721ee3eec1a084990c8230ec7118c290afa44048678ae3166a05dc7564d8fa18e1db45728ef31f1634fc34d810f1b1d2eae627818b12f62efc25e86051a7e2b9c15d817704763f8c1a08c031d5a2b846fd4ac59e863e0461a8c1915222c9c5198fed1ea2062c4bd8a890ace328461e8ac50cce27346dd90f7068230ec5d583db14a62bc47114bab8afa12cc32d8bab19d534668878a4d1a6a159c6508c3d1e123bf45488a931512166468c8bbf097a199c3028d47158a2b9c8be8c1d0fee08ec0868d65177a431c6178eb117d243ec6088f6919ee39c4675912b18cd34668878e810b323bf469a8a91141a346450c8e81139a166469a8567194230f45918a91141a2c9c6f686a9182236ec5338d3d056a340a68ccac519be307453383751a0614245e886bf179e30cc5738a191a32029c6f68c570a3e1e140884ac58ace328461e8a331f02402c4f28fed186a431c60c8ae51f162a346758f63226e388a546cf430ec22dea572cae5188d36ee6dd8f8a9523443c5498a91151a28345638a39158a2b547a8906515d625ec63d8e81221e41945758f51158a28341cf909709922efc2ca84bd0c0a1d5477e8d4715ce2f3c42b82bb09c208ec62b8bbd185e465a63dcbe1163a31ec7c08dcb186a34d477e8c190ace328461e89e51bd6443c5df84bd0cce2dc46a34deb9bd63d0c2b3897b0eda34b45498c0b002637ba696cb6b1ed244b46754deba18e45244e680a7047636ec7c58b8b21ee3eec3548c85093219046f58b611c2536ee63f88931afd2dc6863817716e141967408c37221e28e45638ac520ca315c42b8a0d22be2f8463d8fa5176a3d446e58ccb03663bf46a38c63073605dc15d8fe318e636ea832cf51158a2b545688ad7158e2a4c4538b8d1a7622cc7f386a9068232146178c0b18e230ec75185550d4e0d348328d2d172611dc7858d2514de3f0c55e823b1b89372e65f8a171422372a69dc8b3232e2e3435c8d3a96bf3a041cf87d50ea9314e61b86250242381669f8b9918c53f4661b910f1dee2bac83483a3216e3f42664cb1916363322609c4991c21370661b8b5516321a6c3c18dc0938338ec65f8b1f13aa27045ae89ad145a11cc60986e91c0a314c4558b5f1dd22f028b6d16d186d2bb63cb887d22b5382e705910e97b32e2c0ab86a917b2295c7b4514f9d022f5c076510f9e8629348878bb1229e2bb46468c4d1e3a3c7c5eb8f7f149a443c8a7830516fe2aac5308d249eff2f9c7bf8a61147d3dfe55589ef00be2a0451f8a9314c63dfc6428c2f18161efc713876d002637c44f78d4520ee3f1489c90c10c023cfa6a2cfd5183230d27bfd0f71faa306461a510fa29e2bb46468c4d221e2a1c7bf8a3f949a43b48668e9b22563f5460c8c349eff32345f3914f15da31348878a871efe28fc6a28a4d0eda439489488f71d3644246f74a3f9e8631347918a3f1e39392e5bf8c0e989b2d0c6268be6a21f3234576910f1c96453c6d38499188d369e2cc914f0eda369c87b8fbb06822afc8884da79b4e38cc77b914f161e16643b690f7188e41dc7dd834105f230ec74e8de3153600e42be4e4b949a43b474d912b1faa306461a513996ee44e2719d10f15da3d0c7ed81c90faa2c7658e8e6ea21f32345768f7f1a8a29347a18be71082439460c8c35147e3c8c7e48fd49a8b3d0c5268aed191a2f9c8a78c19186a35147a18a4d191a306461a8aed1e3a2f9c4f0910f1f923f526a2cc6521aa351474d911516c238cc0094a3f986e04245918b4f2252274c7218b1b01fe28fc7258f57144239226d3cf43191a2bb48a790cf17ce31348688af5225131365268b491d363f2462350d19e864342576caed1ec63132856c6250d1e12646ad90ad146e002c19a89611b4d3136526914f226e2aaa8a7ca4d229e) (ReplayFast.packedGroup 6 0x388a61dce8b144645ca821c599089a274c57583a31f3605dc8be8c2d20860d046178ae31876436c5168a811bde429c5438bbf075a15f468c8f9d1946062c5e48d551f2236e47eb8b9f17ae3cf26f5cb8d15263492779cae31c46298c779512ba25637ac8958c3117d23efc5e3912b15d60e8c7ea8499178e29bc86a8a9d1f8a2b8c5b18e3b1f3e41a27dfd0c713de3efc53790d513a62bac1d1905113fe2d2c71190691cae319a6f5d07713dd44ae6698c3117d227bc623916f218d27be6188d1513de44ac6694fbf878a10cc6324fd5986234545a48b1919e23f547df4fd190de04847e84c7b96ba32aa832c595205228a48744f9f94de43548098aeb074604846aa8f9f186d27be6188d1514de435458d89d313de2d247ea8c931a9e2c7275ac1191d69371e32086251b8d3c5e66f89df15d536e64248db91f220c548148f1695ab1d846c3ce5f1ded36266c48ac71b0d363e6c78b8915a9363e6c78cdf1fd6277c57590531a52002c64286971d5e2b566658c569b1f363c5c48ccb18ad363e6c7900b1a52002c34b8c851d5e332c62b500b89520f348054d8f942628445758d8f13862e24694800b0d2e3214757ce992185363e6c78c5693bf043c25e8a2518a7425c87490df86ea2c726f6cccb18ad303e25e902921d1363e25e8d8e9ec7292c5248b851ec644dc6078c711c29270e2f9857f2015363e2f890291b1d3b2e5258a49170e315c80b8ecb21d61a5c4e18e6699ef33dc6658c56a20b2c645a68cad879633c267bcc3117d23e047f58b89202e33dc6568d151a5243ac4d490c7161642e41668f7c99ef43544e98b1b0d3638aa656ceb11632043c6568f811fd6405c5c48cdf19ee299c58e8a91073e44145758d290d2e3aec836828d085e37b2656cdc118ad37b686a8ae313a6318c19c8e2a99ef2d645fe4b0198622fa48638a6316013f0664286a7185e3f02584c2cd21ee1aa46428c2f1d321a9c7e0cfc11c4a2c247a849e993d23fac7b9909ca1732bac85c8cf70ec20dd42648b1d1bda32b44e686671ff646446328c35183233ac5d290df166932b63339191139a3fec8238fd9187a3e146328c351e4a30646758cdf195a2e946298b351ea22ee44ef8eaf1a6937b65758667139a37b45e78a251a7a131c6b94ded95d633dc33390470ec232b45eb90b91a52002c6428fac93bf28a41aa89de98cf04846aa4cf7939a2bac3338a2516e2131c6b95047939a224c6bf4eaf9e1a0d046428c2f0016103c7578ceb1a7e0aec6c54eaf99ca338c75750b995d6315c333902910ae42e285ac355216932b68c889cd1ff62e147ec8c3d17163e127fdc7531ff52aa67c58feb18ae2d2c5548cad1e460f147c24edb9a2a30c461a8e9b167e2e1476d8ceb195a3e12705c1771ea1291e4f689e11896313c5d28f2519d630d466989ff1d16288c8b949ff87b62e2c87b8499068232148c890db0f7e32ec7cd4de1939a283c5918de10ef6288c5444e559c463c941e28c7e9923431c8958f6095332d3c67590fc9a772e7c69d4aa998ae419c0138b029cbf07243ea8b1ca0773c24738912b207623dc7b04ac19fb23f6c5824be59fd6337c2cc8a2517ca28945a88a3916b230747278bfd1b3a315c45985991fce166476a82bb1c462e3428f8bc9190a1a9c5608c850d4e1aa46048e611cbe2aa42cc851f171a3b545848dab0576029c54c8c911a8d2b066d58aeb173e1e546314be597ca2c74548839f1bd22f3c42b8c57171a465c5cd86a9190a31c462c86a71b5236ac5c98ac114fa1b3c7098b6707b6304a6ceca2516463e9442b89c91bd20ad4544506396aa215c3398dd8988b31148875127990a1efc5c58f7ca0bf417c8934e57a1ea30da80ece81203939468878c3716c63e0447082771ca20e8c5758e5715d62384831892914ce36745eb90c09caf3bf463182c71cae367271dd10f1c763942812ce812049360e72a8d8299d333a461b4f439e8627fa74ace811d293cb67a18f2ca03f407c61b5037a06e30da882ce81220935066a08a46a2bf3a048af4fdb9e863f6a82cd05320b1350e6a18e0aa0b7416c61b4c65949a319284ecf432139422e6a0908aa027404c61b4f799ef230da811d023186d30366068c36a16b42d461b50a9a15230da665cccb186d42de85b8c369f4b3e9461b4b99973230da4ebc9d7186d45f6526917c96f73d0c5bd4ef3949a3bca539ca4d14e540065269000a25b3d0c8965159949a456263fcc7f208d33866708c369d37293474d4e99949a3a6285ccc7f1d0242e27c8ce811f21433e7a190cea16342c461b5179949a45e2656cf43195945be63f916ea27f31fc89f516598fe459285ece0b18fe42f28bfca4d22fd3e9e5268fa6951f2a3c61b4f69a2d230da7b0ca4d1ec144f663f913c93a331fc4e85051a0a230da840cf43210140c68188c369d6340cc61b50979d02425a830d061186d3ff67228ffc95e33a0482a504b98fe412a7f4cfe9186d41168228c369ff731fc7fd5039a07230da7eeca4d1fb940ee7a1903aa043408461b4e2b9c5630da529cf9f186d3e867d08c369e833d0461b4e379c6e30da640cc81221d31de63b8e0a9aab35547054af79e862bda6a7cf431a9d2b8e77e910e9a8f351c8874cd3949a334a736ca4d1cd92abe5268aae9cb3396461b4ca39946382a711cc61221d30c65268c309e1329347844dbb949a)))) (q (q (q (ReplayFast.packedGroup 6 0x27be4f7912b18960e8c6068aeb1f023fac66f907d20d241748ac8f511a76320283ec9ef2256312c1d18c3120fa3454678829918c62f1c8ac8d89181a2bac5da83551a8e16648b982dd14c6140c8538d3919d933c6618907d1a2a2d3458c8f812256312c1d18cdf19e231944e98e2b16aa287c6ec8d410ce62c724f7cf812256312c1d18cdf20fa27bc8ac8d891a7e33ac6068aeb1862345458c8e8b1c5627544e98d4714ee43526c4d12b18960e8c7c08cdf20fa30c468a8d89186241f468a912b1dc62ad4631912b18960e8c6068aeb1f023fac82e8d3b1ea136266e09068956b2c643af833919e238ac4e98c649dc72ccc5fe4aa19632368c67889d981023192606cc0d18622fa48958c4b07462f3485c90c720fa345458c91591f02337c4ec912b18960e8c7c08feb154230c45f48bcd2172431c606876d19be298c5128d031aca004c0db8c0b1dc62fdc7d48ab51b1240a45f249d99a8e370434d90691c562e344ec8d249a072efc331909715ce2c7435f8d02981b41f46188d1513aa0d54606507da256312c1d1907d14a62bac6f68ef31382311c631849923193bce7798cf31f5537b68958c4b0746294c6188be92172431a68dc76d1bdd36c65148595212d294e83e912b14a6318c0f58c8696372c6c715507da2b244ac83e8d4718960e8c6188be91f0243dc5c58c850f7e36c48638c471a3637b41668f169bdb312c6f683a29b63312c1d18e57217243cc631507da2b244ac62583a318622fa42cc90f717162a7464290c70f7e273485c916321aa2c6c8798c811c5545668958c4b074630c45f48f5105764564863897b217245cc3cb907d1f5636c48ac91730f7e321487b4db197163df283ec49907b636c483e517398622fa48638d1519322a3c5378a2322e545668ac90d51f561134618912b18960e8c7a88b0f1a2a3e0466f897b232645f46f85193977e03445758ce9144a425c58e4eb1945a2d6430f8e4ea2b329848ac4b0f974a3e0462583a319be30c45d48b0f222a42240098bc9161636d48348a2520b6215c7584b0f9f02312c1d18cdf1f5643545078499089a436c587889f15d6346c3129069107636726fcc48b14c637e48c94db596c22e3c3128db49d63457c58e4cbba172431a895cc3117d244ac65d8ae31d62388c8938d15227e431c3b689e1214e37bc0688a611dee40dc86a49e18b3245f2755cb552169449e6188be9224e3bdc75590c71da2278486a4eb198622fa47588d1519fa3a4476890c699fb33f486a4cbba25630c465d8ef719fe345458c8c7f186244ac65d8cff1a2a30ec5238a6f193131fe7118c7f1ed2298c47d8b1913da31946788b3f1a493da686a89d30d3638aa67fcef718622fa454e90c7232231944e68cfe9d232ee47488c369977166465d8e231ed2435458d89d30d3638aa7b4ca6f22c641cc64c4cbb8b3230ec65d8a6f22c6326265dcc311f56291c68a879720ed291e86a8c3117d230ec8638f812256337c1d18ce1148d44ae618912b19763da465d912b16d22c647708ba9197630c45f48c3b1932431c5378ed9151e378486a4ee19c463ac42cc8c7f14c63b843b690731a4a1a7c00981b71f56435459f8b8d1816274c8348bf71c560f2c5da8ddb138a2e9c5618abb155d3da668a8b8b1ed21e5c8b390771f553da66188be9153a431c4e68b8b0b3243dc8b18c8521aa1efc58d90f3190238aa63fcc3117d2431c76c8c7e997744ac6188be90b3232ec5718c3117d23da45df85991862429c0098c0b182234548be8c449ed3058c8634cbb9976431c7b48c3117d232ec863876d0b322b8c87b8c47224e31c483b8c131c462f1c1668bb71afa246c8344f699a2a3114068917d214d32ee5718c31227e34548938e2319fa45946325127a1ee32143df8b8b0f2e449c24c8cbaa24f43dc8938faaa27f44fc7b48c64a25730c45f4912b20be2b8c8258eab218e278482f8c3117d244ac5718eab218e1db4825859921aa29848be8dee93c31db42cc8c3113c240dc6698d15093241dc87b8fbb18161d8c00990a69d57275475588a51ff5412e57189d518622fa47118c4507c2345482584eb07c2275476890d5125228a468c504ba18e46447fdcffb18c9417e8958c3117d2417c53790d520962a748c890c6a09729bc86a8c3117d234548258c3b2322431a825ca6f21aa020458d8c3117d2388c47d91911b46431c59f8a631a49417e2cc912b189e30c47c08cd31f56299482f8cd318622fa462390c70ea6412a82fcd1513de32640758ceb0eda30ec71188fb20be342c5f38ba71c960d046058ea900262edc6b28f170cc60e8c7fe8ca299e729945c58b6119e6295c52a8f5e9de730c45f48a6f21aa3aac81b90c7153a345261dc59922fa464a895cc4f15d60e8c8958ceb18763eac7798cad1c46326487b9127178e258443786251a8635548348b5715722f9c38d8b471b2a0c546cb504b939a412a656cc3117d23bcc8638cd3195a3eac57583a318622fa48638e571aaa2d9453288f31f56166464c909b182132b68b28ae29de73eac6698c3114c2311c68a8b190b321db4779876d0b3229848be8dee9de7388c6228ef31aca004c6058f131f522cfc65690689de72bac1d18bbf0cc6328c35f8af0987730ec53790d51636274c7158599089a0d5434d8ef2987729bc6188be9218e30ec53790d51636274c71589ff0d36) (ReplayFast.packedGroup 6 0x312c6188be9174a431c68a89ed18ca309471189ef170e459c3cb8ae31abe3e4480e87bf19462f3c62f8977021a36da51dcef7163a28ec5d48fb91b592ea6571839f145245ce0b18b7093fb34544f68c6518622fa45d290c7139a199c4fe4bd993de34545b08bd89a2b43546188be9174a431c4e68f810746312c68a8ba5175245ca68acd1516363eac34d8e229f573eac4f78d5b13522c2c19a8c3117d22e9486390d5232212641ed918721b630cc77b4f33a0d2327c2548ef6974b3e041d18c4b13de2c8c618876d174a34547998fab21aa283c4e98bfb1bea2b8c514903715120ad48308f810746312c6fa8ae317f627bc7998fab02ba1db406890a70d3e06dc74f8c0317fe297c5778eb517ae2dca830d0611712301c00589a919f62c346f88bbf229e40945e78ce71f3941865148ef720d2418458e885722bd3e766258ae31aaa3ec47ce4df597f63ccc86a89d313de3eac0ae8c31174a34543b68f81074637d434f89b1002606dc67d8ea118d62ffc5778c0716ea2ddc5c48a9517ea274c58c8d3105063e4c5e48ad31c6e36b40408a96952b35547c68a95010242c254ac1b315293e3625483cd1b592a5e51d90ea97f73ccc86a89d318622e9468a8b191f020e8c6258e230d3638aa799ca6113de346c4d881b719f62ffc7998a611a362fec5308d1b036e2ffc4d8876d13de2a5c7c68f19177e2f2434f8c03036e3e041d18c4b13de2b4c5668a3b15ba2b6c2f990eb0c0a328c6fd84bd021a388a5fdcbc917f633ec0db89ed18ca30c45d28d150eda3e041d18c4b13de3e3454f8bd715a62b3451d8adb0be643ac0758d831b0223ec07a828b1c463554651810d1f9a0eb45de4f339e662dd45bc8d2919ca36b45688c1e952b3bdc7d2906896e73e446514a9f836e2ffc4d88a6113de2a5c78ccd291e322a7c5b984c31b5a2b5c54a50eb9dee41a482d8b1c9f1b2ffc1468acd079a2a7a5d2c76d13de2e946188ba9170e3e348758a61222a422488e89b115a62b7c6d64f8d9f020e8c62589ef1f5643547c68d5b15962b8c0058b63145233ec6aa8fb1225640e27c0c9ef18623e047f58b4d1a2a41f4765876d150633544f78f811fd630c45a68d1520fa3b2c5d28b8721d642245e48ad320b6299a66acfab21aa356c66a815d146e2b2c0058ca9179644745e38cfb152637c45df8a751ca141f66188be9218e27344f78c31169a345483e8cf71f023fac6bf8667013a2bac89e8cd119a6388c66a811915cd2d365d49173169a27bc8238aeb20b22e9416e8b01036e2ffc6948b3f1f023fac5f68b1920fa368c5e3815d17e63eaa823cf8119be27bc6188be9208e431c5628b3f17122a840439068958b2d3482c8b1920fa27bc5318ac520b2298c4f78b4d19ee3e0466f91711a52299c0058a2719f61db488c8df31a06388a562d0d513a640dc71b8d291c562b145e4800b176a3b5a823c667208d2d3658c907d1f02337c7f589ef202e414c8348b4d15d5416658c907d1f02337c7f589ef20b22bac6749017169a41a2674cc3117d2416485c90c715d633a46068a6113de1db454b8ac51bde26c40db8bff1e3234a42618e3e99d341645758b1920fa27bc7c08fab21aa057457789d3206e38dc1638ce90d2e2b8c5628bc918c642445334b4d969a021c6d15059975245cc82c89ef1f023fac8298cc31446337a82cc9ef1f023fac829907d19ee337c82c8fed2042298468d502193de2c647d590d513a638dc8108bc91a8e03448425059a0b22ffc34b89ef1f023fac8298bcd163241f46618c3117d230745f08a3915223aec5288a61051a455c79b4a519f5643544e98e371792294462c88570b3e2ddc6958c63221e30dc77e815d206645a46808c61218e002c0688d2ea0b327bc7c08feb20a62a5c54f8f1920b234a460e84c31f562dcc5ba8a9114c20a34886507d9f023fac66189ef19ee337c6188be920fa2a3c6a38d6f1db227648638aeb0eda414c0688a231be135be83e89ef19ee2a3c6a38f811fd630c45f48d1519a242e48638d6f22c227bc00589a9195233ec58591151abe42b47d551619ab645847d58c1d15a642226b7c9ef170e43ac6b78fab215a28da511c1b717fe2a7c8628be120d23e945118a1f22bd33464f790530f2e355c6688d5e951f27bc7c08feb18622fa454789ef1f023fac6188be921c6431c5418d1520ae30c483e8be921c6431c5418d1514c61db44f78f811fd6330c66f8ac717c2338c5488c31150634545318bb51812422c5488bb51d9e0f046fc8c80a11743540408aeb05ba10bc3574ce393621a5c6f98ce305ba41a45758b4d10ae422a82bca67183a12cc5f68aeb19d203ac6324a8f951e27bc7c08feb18622e945418d1513b22bac82982dd17da2c04259815d19f630747d58e5b16ee415a547d0c7139a2a3c85c8d1520a62c6c86a8b6114ca1d3c84749d981d627625f6cc3117d2431c4f7905305ba3c645f68b009507298c3b689ef1f02447468d8f8d096626c47d58fb91839438e4f78f811fd630c476c90b91a2a414c5c38d291ade1a5c4d484891616438c0f587971901438e4f78b871f023fac8298f7d21c63eac54184691b92307457989e6a0fb0d546188be920fa431c4ea8b1b1dfe319283ecc31181a34547c08feb13de3b2c42b8eaa981b2c644ea83551c5544ae8538bbf13aa346468d89f714c2435286fc4c921bd)) (q (ReplayFast.packedGroup 6 0x34d47c18ca71fce397c6e58cde9fcf332c7c185671a7e313c7c88fe715cd34d66a38ae31a6a159c6758ca11daa30f462b8e0b171a321c5d28ed518ae32845c68e0b187a397c7ed8c291fe2465c575909d16f6326c31285451f0a318c11089d32161326e76a8c571c163fc41a082411cbe326c6198bbf0eea2dc475690ca9937382c7f88c2f081e326c6194c8799be3f8c8cb8aeb151a3e2c3128c869d5b138442a8eaca32f11dc7e04ed590ae43c27c1cba51f0630646658ca1187a3b547558f5118ae22cc5c69197190a1a9c67a8d17174a306423b86250a8a2bac75891129a2f34fc67587611cbe2bac66f8be31a2d3b566658f911daa313c69f8fe715cd3b5676a8ba5183233ac7ed8c2916ae281c08482b51e3e37a45988a1f1c552d5e5ab8ba516a6315c7378cc316fe30646758f911f063a545e8839f18662c745f08d3b11661dd4811865b195238a44318c769d2b2e9460c8ceb169e332c5b88de9179e3a547e08c251ef22f1c23b83671c4632ac6314b5795d636c45ab8b1d143a3fa276acdcb19bd3f9e7058f831ea2229c42a84e11d56315c5c68fe71daa1aa46428b270d4e2a445cd906d19ea2e4c312854514fa2d9a755c8571d552d4e42b915f16a62c72786ce0b171a11dc7864cf59ea233d46d4851f17362c9a654cf83195230bc74a8b8520213a565d285671fe230a460c8ceb1fb603e47a8919718ad2d4e42b8b5116a6416c3398e949967110c5bd4eb1945a404c6e58feb1a2b27a47b98b7b1f093c167828e7113d23452811c1c920453e0e7c18eb115d53e0e50a822b05362c9a80bca15202e270c7f54eb197ae16545148b711d623e0c66f839f16393e0e4ea8a1506aa3e0c659859504562baa50acc5710ae3aac50a8c4f0ace328461e905313ca332c7118ae31fba42e461d90c6a0a72e9450a8c5710ae3fac66f90671e4a414c5758a251659285662b8a15144a337c42b8bd722be2c745a88d9c965b215c5eb90e922be2c7482d80b3165a418a833d06721e2289c5814a15974a315c5eb8c19142a2bac8058a1118ae2854575900b146a30f47ec8857144a43c251acccb142a2bac7ee8d3f13ca28cc61d90c69423284469a8ceb169e3672519c87d146628d458e9149021a382c2cc8c2d0d5230bc7318bf5081e45fc6988bc7191e318a6cccc3b218d284642b8eaa9fbb2e948058bd71832159c6758ca11fb630f461489e5225a059c67690c719c22aa47e491631fb933b616e8cec942b315c50a8bd710ae28446318be31896332c6cc8ca10ace34fc5608ccb1942159c69f8a1517ae215c5f18c4b18b62d545128dd91b5e43a46f4866f09a22f4c3028bd118a23c8c57386690a5a3f64838800b1c163b72560cac11f022f1c3378c5116ae34d41418a251c16215c5eb90e918b62efc22f8c9918e636ca6cccc5710ae2f5c61e8b551bb22f1c0438c871f152d5e514859521d128565eb8b2d965a3672508ca11142a2d5c41b8d991662376258bcba5162e23dc4fb8f2516ba318a665cccb17fa2cec8184f0d9f823c32665cccb1b1e32c2665cccb18ad363e0878a251b1e3d447ec90f118ae22cc5f450f1969603e478f816f1bd12fa65cc8ca10ace313c6318d351b1e3f645cf8be91ea230bc8cb4be9800e2fa48788ca10ace3d447028ef916de2baa878cb27152243c25b7d0cf16092fa60878a2517ae2fa48748b27097a0a6c5754b838cd23be45c1865b16de352a676ca6319d92bde3ea8af693fb03fc58e4cb1974a30f46c78f51171a22cc8cb8c850d4e32c44fe8bc91ea222cc8cb8b8d17b23f046128bc718612f665e48aeb17b22e945758f511166465c64286a7171a363c60c8b9f1b562bac7a888b3232e302c0098c850d4e2e346c78bb90bce23cc78b810f18ca277c5f18fdd221e293461b8a2514de2c9459a8e81197e43f46758c4f1a7e312c34d84bd20aa0e8c35f8cdf15ce336c7b350fd986e28945378b2521fa309c72189d321aa306461a4b35966a33ac87d90fd184e439c8634dab9a6a159c67590cf18521dd46d58dd317ae04845bd8f8b1e2d27f67928ae3144a043c5068c650ec227f2658cf511166465c6058013171a363c5dc8cb114763cf469a8b9918c6309457584bd13be2cd4578876d14c61afc6b2866315cd28ee5d28d8f18323cf467549fd885e2baa5eccc630a1e32aa612c6b91f813cf60878f5111663f845fe8b41190a30bc3538c6515222fa479e4c6597fa2d045128f51164e147c6d58bd7141932c65d28f511c46363c7928cb11ea22a445cd8be918b21aa44598fac99632c9c28f88b3021e28945fe8b411f5a32c45064be997ae08ac5758a25021e12f48744c3198c632ae58f81b316bb2d746554b6b990a2daa7c0cb551bb138565248a4b1c2927be7c78f089a9f2d2447b8d4e99332e144538f129f1f3e3c61e4d15994e40025d2cc3517493e3e7c78ca0974b2e9468a8a6f193227bc7c083a3189630c45f48ba5218e34544f68c65184a388c5ec89fd147628c48b98bd71482355c4d48b0b1abe36d43cb90eaa2e7289c4e68b2316a22a24625917316c229948358f471aaa2f245ad8e4ea2e72b8c15a9172947727f45ec8f810746312c6188be9174a431c68a8a3b13fa3e041d18c4b18622fa45d290c71a2a27b46328c251c4627bc5eb8d5713522c2c6af8db50f2e3bdc834859f163928ee51d8f810746) (ReplayFast.packedGroup 6 0x3eb43548e6707b6302c0098c2f081e0d0450c8e6d21b60aec78483891b16431c6148edb178e15146dd8b1721d93b6e7388fe5218d2a8e5518edb149629246658e1321ee1aa45cc8e669a7b12648154f7583923dd2551cccb1546292c5248ad919962a647d486a9190a302c73386a7002634f47d48c0b0026292452586a91cce31c42cc876d153a41dc60990a715c62f1c3128bb7177e35f47114d3d9a7a2b8c4ea8a2d21520d5485a8d5516662d046918c451d3633ac7bc810913de3c7457d89f7214e2efc68c4aa39e4a2a8c61d8e23144a2d7c5fe4aa395c642d45998b5915463dd25afcb5f16b23dd2623cc47153a41dc87b849915ca43343548c2f18163f1480c8a9300262bcc8608c590c02429a691cb8d107a348a69ecfa91816004c7f24edb8b3229245258edb21ee1aa47338c7107b6304c5748c5b0576029c7118ca3144a1dcc35f8d3c9db7332c7928ad90ace328461e8ae91a9e431c62d8f099e4a16647848ad90ace33845d28edb15f63e9c7898da507b60d041c490da9a9f2b642b38ca1187a3c246648e711b76353c4e98c931ee92e6687b8c850f7e1264353902b1c461aa474c86a7173e2e646aa4e139c262b6454c8f2513de31ec4f78f2515b2159c7c78599171a0f6c50c883d1e261aa41a08c2f081e283473682bb21b6362c1c484771852433c77b4f8f9c462e9434d90c71f1e33246ac4c7b95c6275485a916d1ef22ccc86381091e3a3e3c47b8e709ab3274c7154a0d9cbe28945064b8f89322e3c87b8c850f7e1a9c8158d591c4613ac5268b1f0e4641dc5e38c7a9ab335540908d58a0572e3c312883d2055384e7098c85171a1664789516d93aa45b457d8b490ae241425d2cce1174a2bea665cccb1eee270c70a904d190a3abc34b49ef989627ba7c7cc4b1f1e36ea5d2cc4b1caa2e926d2cba518963692526cc4b149a30dc6278567194230f453790d51f6e30d48638f8921ea3182622cc4b18893c966258f25174942f65b590bc9aab2dac6aa4ae398962b8a56ccc4b189d328e5b58ca29c47312c7114c2998522e925f0cb6b073e1afc5f08ca315b23ab2834d0691e663bdc51c83cd203139be7378ef6973f2e7c7414ccb99962f3c8618ccb179e05745c28f0f190a002c68050c39c2632148614f638eea01a46ee4ccb99963d8c6368c4b1766313c2b38c3f17ae328461e8b23183229ca61fcc4b1766313c2b38c3f0b322e140ae8f1b001632147894c3f9c26321487b8c3f194230f2665cf6318962b8c627856719962f5c650901d164630f460c901a9c2b002c8264ccb999638545ff904c96472c8c5128de9056a0e7c7ba8b5116b22a244e48f40983305745c28c191a01332e2cc8b8502ba3c6c0058c851e2529ce7098c3f190a43da61fcc4b16d6313c2b38c3f14e63e9a60cc00b0d2e32147574c4b98962dae1d18ba516d630646658e0b1a7e33ac2b38ca1187a2bac7f08599169e405c62b906701f23fac7ed89e5225a30a467690c719c22aa487b91631fc52d3e5d28b6b1832332c7058d3f19d62d3c6ce8ba50b32332c7058d3f0ace328461e8b6b183233ac5758fe1171a3eb45848341190a30bc7e08cc70d4e231479d8e25170630a47ed8e5f19be33b44f28f8a9b3b315c07c8d9c9fc73f247a8cc711c292e0e5c18f509c17382c7f18fe115d621f45b58c850aaa465c5d2911f185e103c3548aeb16d63f84576911f15d63c345b590f11c113c368638f0d14663f82576cc4f1e4a159c6508c3d13ca2bb47c551979fd6337c5128cc3232e315c50a8ae710ae457c58e8be120b6218c5e48dfea32f382c5758b8d232d419e62b885720cd3e2e8638ce11f1543c65758f0d18ae215c51290f0a23f302c0098fe1223e2baa573cba518ae215c7f58cdf144a419c8af8f25163a2b9c33986bf1bd12bae5b58fe119962bac6598a8d189e34fc4f48fd9187a32ec7f58cdf198642e45318c2d09160d0460580131aca026c2868a2515ce181462950b9974a2dac4f48fd9187a32ec7f58cc319be332c5468d3f189e32cc5758fe10b323f8c85c8341185e431c20790df144a314c5df860515ce04346db8d67178e2ed41418c631ea232ac7d08bab1d5a0b1c299818917c22f4c556890b1cb1314e86f8c5316e2425c42b86bf17c2315c6198ae70a3e3ab24f4cccb151a34fc6598aeb219e27a461e8b051fe23f843b08b7b18e20d041208c4f16d642e461d90c715ea284c50b8f6f0c8243fc57386050d7e35a46b58ba3176e38426b4ce451ad12bd65bd8cdf15ea3c1432090ff15ce181435f8a2516e127a657589e919962a3469f8fe10ec232ec66f8af51ec242e46cc4cbb99962a3469f8fe1187632ea546cba515d62dac60c8ceb151a3fac7b98cdf0ace433c6148ca1187a27a47f090b915ea3d8468a90c71702311a57acaf504422ccc790904513f92a365d28567194230f45b58c1919d62bac7f08cbb153a2a347c54cb3974a2bac5b58fe11832332c5e78e0b202e34fc62b856719d632cc8338ca11fd630f47c58a9d197530b661688a71ea132ee4f28cbaa02f22cc7a84b6b970a2dac80b800b1a513f866658fe11a8e3aac69a8ccb1fc22e146a38a29202e372c7a88feb114e22cc6618bbb17d62f846428db1001643145754eab9d56315a7f0ce0b1a6a2e147f08d35170a405c642800b1a513f867f08f509a6b28945d28c191996))) (q (q (ReplayFast.packedGroup 5 0x1aa488085991f8645e4767875d087a380c71083eb21b545ee8ae86a91f1a45ea5b4c9ed153230f47b09137218d2e465c88a9922ba1aa45b48ae314ca39b45618e69098645e2537ca6f153127b64f68a9897232e4454cca9916aa03e45aa8a9914962ecc5aa8a631e25292e5718a4b216e388a5d9cb55153203e45aa8a4917652a96013817115493c4e56c85671fb630a45bf816719f23c4c2268f5097672ecc56c85671fb6328461489ef187a3f8a524ca9901f2292e2cc8a4b14922a645ea8ad90ace3cb47ed8bb118522dfc66e86a90682302c7338cc71d4e0f6c1c48ddd21b63aa470c8ae10f023cba5aacb551e4928b65eb90b71c4628b442b8fa522be41946f490e91f361fd480f8bdca0cb2f5442b90649f373e6c73788a702ee32646618be106812d5654c8b5515ee388c3c18dc10d363d045048b1b21ee33347a84b1b93de2c6c57d4aa5954a330a5eec4a9079a2f7257bca4b149245743548e6702ba45e27bacaf71ee92a6654c8fad0b32332c7928a4b14922f5c56c85671fb630a472586a90682399c1c48f909f5b2a645eb8ccb15b2159c5718fad14c63c947ed8c2916fe34927d6cbd71f5a3c3c5e78b229e1f3eb456c856717ae332c7928fdb18522dfc5258a491e1e1aa47338fc91a9e28647bd4f919f22328c51486f71d52043471186fd021e43a27d6cbd715b2332c2b38f251f5a20f465089ef1d3230f435490f717493eb65eb8ccb15b23c947ed8a4b1492159c7d686a91cce3eb41a08cc70d522e34614830507123d8c50c8e6c9fc72e947f190f6974b2e9481d90c695332b646658a9915462f3c8178aa3143e292c5248ccb171e3ea43548e6713ae3ea460580131fc9275e4eb8ae31492292c7d486a91cce32143df86a71a7a1db4605801322ee275456c8a991e4a27bc7bc810920263bdc6f58e5f1896410a72fce5f15f62d2478f49d79c4631144eb8fa9185e1aa483b8ae5219a12641668fc5152643046d649d793de2b8c4eb8afaa05f2ba479289ef205e1db46238bf71816004c61d8ae313aa3de408490131cde45dc784502f95d2316c6a78a4b149243dc35483411cce0f6c24c90db021e388a61dcc3b1e13043c7114d4f99963c9456c8567194230f46a78f09218d404e809902f21a12e3e50f8bcf149629247d686a91cce2e3c5e78a1f1db629245258fad0d52399c64286a719922e7c6aa8b1f149a274c7154cc995b2159c6508c3d13de3c945d290c7199235646dd4b8f95c62e3c4ea8ad91532159c7458ceb1ef2042465089ef187a45b48638dbb1ce223dc8404edb9f5a321435387bf1492292c3548e671a7a2b642b38ca1187a27bc7928a491496) (ReplayFast.packedGroup 4 0x39ba824d0c71ec241245c58ce11cde3c944208ad90ace433c84e829118522f5c6bd86412055338654c8f2516c22b642b38ce095d32a945745163953243dc64287bf16c2452a6bfcf250f9612846bf4c2f93da2b8c8008ad90ace328461e8c2f153243dc64287bf0b32458c6c34c2f9ec2431c54c90f715c61aa46178ecf139a103c57190bd22b621bc6aa8b1f036638aa767ce231cae3b3c6aa4ad595aa3c926c3ca991e4a21045b08ad90ace361c5a1914b1851361e7928f4321a2361a670cce116962d0c5748dc7185133867928a991e862a946da8ae8a0032b642b39001194230f2800c9ed1e4a2b642b3900119c239c47c2916f218d338679289ed19c23242792cf2513da2e44636913715b2159c6505137987a44dc636915d0d52398452f83410b323f0c62d817722f629bc6dc8ca298b745747e18c5b190a2e145168e5aa26f388c622913722ca29c47c25137953244dc56c85672002431c5388e7097232a645c88e2315c63f0c5c29101144a043c5fe8c0f16b241a48b88c9e94e329c454c4a6f94de3a8c601823b09c243fc756918b0ce23582880ca991722388c5719101226e2b642b3900119422da44e6830b1ae6131c5784b69a18e2da48828e7098b72ba462d4b9195c62e4454c917b02ee0aec8ae8c2f081e362c642832f0682)) (q (ReplayFast.packedGroup 3 0x3c942cc8ad90ace1db45308c6d15c641cc56a8fdb18522dfc67c4c6d98da2a644f68ad90ace328461e859914c23e147928a9914c2349459f8b8d1eea3d0a7c2cf85188a45f468d4c2f93da2a647928c2f2092388c8008b6115b2159c6508c3d21ee2e2c64287bf13aa431c7b08d871a1e452c1668c2916863dd47ed4d87990a1efc6c34f759e4a03e47ba49d5a1ee32143df8b8b13aa395c6aa8d7f21e63f44687504993da2a648008c2f15b2159c6508c3d21ee2e2c64287bf0d4e412454c8f2521ee32143df8b8b15b2159c8b18f2515b2159c86784a1185227443208b131945458e8b18c291fb636d47be879715d2) (ReplayFast.packedGroup 0 0x6178f2515323b446174f259532))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x5040000000000040182010000018000060460000000040401800400000120 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x5040000000000040182010000018000060460000000040401800400000120 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have b84 : plus l z d 84 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 84 = true ↔ _s 19 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 19 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j21.mpr trivial)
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
  exact peel_all [5,8,34,47,48,58,66,101,102,106,113,114,135,136,160,169,175,176,186,234,240,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b4,b17,b23,b24,b29,b33,b50,b51,b53,b56,b57,b67,b68,b80,b84,b87,b88,b93,b117,b120,b121]) rfl
