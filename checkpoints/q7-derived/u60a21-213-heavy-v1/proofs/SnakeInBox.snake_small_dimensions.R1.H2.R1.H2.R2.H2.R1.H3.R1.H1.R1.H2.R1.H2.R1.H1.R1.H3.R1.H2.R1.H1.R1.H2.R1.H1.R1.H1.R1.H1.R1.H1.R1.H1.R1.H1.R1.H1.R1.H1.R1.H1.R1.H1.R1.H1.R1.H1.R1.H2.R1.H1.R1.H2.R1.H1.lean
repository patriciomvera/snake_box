import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 137997233135739)) (leaf 615)) (.fork (.fork (leaf 921101138278652443468940214356) (leaf 53975463)) (leaf 4538755))) (.fork (.fork (.fork (leaf 4456889) (leaf 851768033450251791294591041560)) (leaf 4399639)) (.fork (leaf 120406926319643) (leaf 463107498759)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 35736342749209)) (leaf 57088803)) (.fork (leaf 4473267) (leaf 4440517))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 4268551)) (leaf 67626341195803)) (.fork (leaf 58384761) (leaf 54893079))))) (.fork (.fork (.fork (.fork (.fork (leaf 4587997) (leaf 101717107974297)) (leaf 4506061)) (.fork (leaf 1178595087991454503741959667804) (leaf 4342113))) (.fork (.fork (.fork (leaf 4260137) (leaf 56875785)) (leaf 4571537)) (.fork (leaf 1188499817268455153417153937504) (leaf 5014111)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 1138976170440675999679115264076)) (leaf 136904835801289)) (.fork (leaf 4407767) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 4506083) (leaf 633)) (leaf 110510650499207)) (.fork (leaf 123710025162959) (leaf 34638307647519))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 27 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 60, 12, 108] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(monoC true 12 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 136904298930391)) (leaf 96217938911367)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 841863304062557166928214392852)) (leaf 452771472107))) (.fork (.fork (.fork (leaf 42817151055) (leaf 4342041)) (leaf 4571547)) (.fork (leaf 110511187435657) (leaf 767577834835439091427274178582)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 140204444672215)) (leaf 61026049810447)) (.fork (leaf 44) (leaf 4571545))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 120406926254107)) (leaf 58384669)) (.fork (leaf 48933703852101) (leaf 432904823479))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 451026428647)) (leaf 58384717)) (.fork (leaf 44535388905489) (leaf 69827109511255))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 69825364418639)) (leaf 1143928535577245169356555534414)) (.fork (leaf 53959077) (leaf 4538829)))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 72019286745091)) (leaf 629)) (.fork (leaf 4211071) (leaf 4424081))) (.fork (.fork (.fork (leaf 139105067245789) (leaf 54499815)) (leaf 476799378221)) (.fork (leaf 80814775779332) (leaf 66524816023605))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 100615985504407)) (leaf 35737416605737)) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 112705378295877)) (leaf 172))) (.fork (.fork (.fork (leaf 4424189) (leaf 140200686117047)) (leaf 111610833232003)) (.fork (leaf 70927023825015) (leaf 1119166712108022117865006071876)))) (.fork (.fork (.fork (.fork (leaf 119310502125705) (leaf 57730333745221)) (leaf 45501833335)) (.fork (leaf 464852542219) (leaf 1228113899115955196763739390064))) (.fork (.fork (.fork (leaf 4407775) (leaf 4440525)) (leaf 125909315919971)) (.fork (leaf 101716973494325) (leaf 124808731320451))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 78624276406403)) (leaf 4587977)) (.fork (leaf 812149115309177476872504115208) (leaf 693292364427729395758477246472))) (.fork (.fork (.fork (leaf 4588005) (leaf 4342101)) (leaf 53332287332425)) (.fork (leaf 70927023611969) (leaf 4260121)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 4211019)) (leaf 58384685)) (.fork (leaf 1143928535577249675705230868558) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 57056031) (leaf 51129505521691)) (leaf 56351433)) (.fork (leaf 123709622493385) (leaf 945862961526514563876414799934))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 68] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 478275953455)) (leaf 62129453998121)) (.fork (leaf 4276503) (leaf 467805692693))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 30239724216359)) (leaf 4456953)) (.fork (leaf 123709622509721) (leaf 57252663)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 53286355050)) (leaf 439079592649)) (.fork (leaf 4456839) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 122) (leaf 836910939368709853920291733522)) (leaf 4211047)) (.fork (leaf 1059748007188411278803332268172) (leaf 26941189365801))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 124807791796355)) (leaf 134705812644067)) (.fork (leaf 647) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 4456857) (leaf 1010224360840251973481320742936)) (leaf 455590388467)) (.fork (leaf 83022322917507) (leaf 99513654517813)))) (.fork (.fork (.fork (.fork (leaf 4506095) (leaf 866625127531766708720460546078)) (leaf 4473241)) (.fork (leaf 4588017) (leaf 1228113899115955198964373520496))) (.fork (.fork (.fork (leaf 55614063) (leaf 70926889590881)) (leaf 43488321625)) (.fork (leaf 940910596906454227163330347068) (leaf 4342045))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 63, 15, 111] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 1158785629216065251710269030484)) (leaf 35736342732817)) (.fork (.fork (leaf 123709622493337) (leaf 585)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 4292973)) (leaf 85214231765019)) (.fork (leaf 4358441) (leaf 58384657)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 131403384938543)) (leaf 4588031)) (.fork (leaf 4530727) (leaf 4325687))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 643)) (leaf 69826438291503)) (.fork (leaf 4555201) (leaf 226))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 62129856716879)) (leaf 4407731)) (.fork (leaf 21441483431939) (leaf 475322802985))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 55040553)) (leaf 4358453)) (.fork (leaf 100617059360903) (leaf 1242968575345848894931856703606)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 119311307448473)) (leaf 4260161)) (.fork (leaf 45636067449) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 40132468775) (leaf 4489631)) (leaf 57269049)) (.fork (leaf 1228113899115955198964373258352) (leaf 136905775440055))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 1188499817268455151218130681952)) (leaf 135805189939383)) (.fork (leaf 1252872095844639916863203786938) (leaf 4473223))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 44535522664463)) (leaf 64328209031237)) (.fork (leaf 1228113899115946189564484649072) (leaf 53328528777233)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 1257824460501553204927940493436)) (leaf 44535523123271)) (.fork (leaf 70926889607261) (leaf 70922862583841))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 4374849)) (leaf 119311307415701)) (.fork (leaf 665) (leaf 467671458581))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 26)) (leaf 70926889607285)) (.fork (leaf 96214716899367) (leaf 4440451))) (.fork (.fork (.fork (leaf 119310502109321) (leaf 4260209)) (leaf 74225826193411)) (.fork (leaf 99517816021045) (leaf 472235418401)))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 43435608825863)) (leaf 122608365592731)) (.fork (leaf 31339638497305) (leaf 58384765))) (.fork (.fork (.fork (leaf 4587973) (leaf 127005338427527)) (leaf 15976151900248694787)) (.fork (leaf 732911281978543928618877485064) (leaf 4391285))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 74] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 53385567)) (leaf 1010224360840251973481320841240)) (.fork (.fork (leaf 7194383321030331514884) (leaf 55531042086981)) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 53332287348821)) (leaf 134705544077493)) (.fork (leaf 56630687948871) (leaf 4440469)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 35738356146207)) (leaf 53331750412361)) (.fork (leaf 137997233119323) (leaf 18143888236557))) (.fork (.fork (.fork (leaf 65427854778423) (leaf 99509896421429)) (leaf 54680061)) (.fork (leaf 37934560485379) (leaf 452637237995))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 466060649233)) (leaf 46732801122309)) (.fork (leaf 673482905652448238364382035976) (leaf 43085619283))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 65427854876743)) (leaf 136901614280857)) (.fork (leaf 458543538941) (leaf 55810695)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 46574649350)) (leaf 51944013910)) (.fork (leaf 4235779) (leaf 4456897))) (.fork (.fork (.fork (leaf 871577491081897872010833952800) (leaf 56515293)) (leaf 113811198828687)) (.fork (leaf 4391241) (leaf 53689057392))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [51, 43, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 85214097530899)) (leaf 645)) (.fork (leaf 453979579121) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 99509359386645)) (leaf 4325755)) (.fork (leaf 4260169) (leaf 901291679798411096616602468428)))) (.fork (.fork (.fork (.fork (leaf 827006209981051255051862458382) (leaf 66524279136309)) (leaf 53332555767885)) (.fork (leaf 4374789) (leaf 131403384971311))) (.fork (.fork (.fork (leaf 4571585) (leaf 70927023824991)) (leaf 55433817)) (.fork (leaf 100615985488007) (leaf 62129722662957))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276549) (leaf 53332690001999)) (leaf 965653078595662189055595044870)) (.fork (leaf 4587981) (leaf 4342097))) (.fork (.fork (.fork (leaf 2832537685053138941085243776625896084418019386) (leaf 443777786579)) (leaf 53582199)) (.fork (leaf 46734143692805) (leaf 140203907735759)))) (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 53221707)) (leaf 1188499817268446144018875940960)) (.fork (leaf 136904298930329) (leaf 1129071441200555326253214793800))) (.fork (.fork (.fork (leaf 140202833862871) (leaf 871577492225609516479219892256)) (leaf 136905641074869)) (.fork (leaf 4424165) (leaf 4292929))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (leavePort h 60 (sub (by decide)) [62, 63, 57, 53, 45, 29, 126, 127, 121, 117, 109, 93] (by decide +kernel)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 72019286777859)) (leaf 4571527)) (.fork (.fork (leaf 67626206978075) (leaf 103916265447477)) (leaf 1109271653573446052925511303232))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 136903762043093)) (leaf 66526426882133)) (.fork (leaf 29138736029701) (leaf 4456929)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 57072417)) (leaf 105015105675311)) (.fork (leaf 575) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 4555261)) (leaf 4227357)) (.fork (leaf 140204713140347) (leaf 1247918824308831417896466317432))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 441898509007)) (leaf 827006209981051255601953816590)) (.fork (leaf 53330676293661) (leaf 96217938927759))) (.fork (.fork (.fork (leaf 58384681) (leaf 46734412161093)) (leaf 103915996749877)) (.fork (leaf 62127843385361) (leaf 4456911)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 4489713)) (leaf 45631544647683)) (.fork (leaf 1208302022488926717672722595944) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 66528305913909)) (leaf 4391281)) (.fork (leaf 437603017411) (leaf 1143923699357457876775989264462))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 100, 84, 52] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 673482904471784551806394269704)) (leaf 4407759)) (.fork (leaf 58384665) (leaf 65424633258007))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 48933166964805)) (leaf 30238650343447)) (.fork (leaf 713101823203226734181224742928) (leaf 84122371432583)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 76424849481731)) (leaf 693292364427837485998026178568)) (.fork (leaf 140204578660475) (leaf 4227345))) (.fork (.fork (.fork (leaf 48453926946) (leaf 29139004465157)) (leaf 4407803)) (.fork (leaf 458812007165) (leaf 911196409186092210184164016176))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4473337)) (leaf 95111849811981)) (.fork (leaf 58203051) (leaf 99513654485043))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 53025075)) (leaf 140204444672231)) (.fork (leaf 4211023) (leaf 827006209981051255601953849358)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 4358445)) (leaf 436126442177)) (.fork (leaf 66527500738601) (leaf 139105066262651))) (.fork (.fork (.fork (leaf 4440533) (leaf 931005867666333557036501762104)) (leaf 70927023808625)) (.fork (leaf 4424161) (leaf 119310501748873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8, 32, 48, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 42280214599)) (leaf 68726792233005)) (.fork (.fork (leaf 56548065) (leaf 47832447000599)) (leaf 68727732084845))) (.fork (.fork (.fork (leaf 4538837) (leaf 53331750395921)) (leaf 56628003282983)) (.fork (leaf 4391271) (leaf 51272843340)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 1089462195056333739222426124344)) (leaf 443509318355)) (.fork (leaf 127008828317795) (leaf 136903762043081))) (.fork (.fork (.fork (leaf 53926305) (leaf 57629541)) (leaf 792339655980340863884071403552)) (.fork (leaf 138003407855771) (leaf 128108474425541))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 51132727140421)) (leaf 1015176725534081272640691126410)) (.fork (leaf 1010214688548219814063071363096) (leaf 55777923))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 48934106112023)) (leaf 85218258313243)) (.fork (leaf 70926621089897) (leaf 54628696190)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 14844950634499)) (leaf 4358525)) (.fork (leaf 136905775308983) (leaf 466194883345))) (.fork (.fork (.fork (leaf 66526426882073) (leaf 62129856897071)) (leaf 106115691372703)) (.fork (leaf 1129071441495703231432567619656) (leaf 118210990497927))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 5 (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84, 76, 124, 28] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(monoC true 27 8 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 140204578824415)) (leaf 457066963705)) (.fork (leaf 47834058006599) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 4292893) (leaf 139104664461493)) (leaf 250)) (.fork (leaf 18143888236565) (leaf 4587991)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 55630449)) (leaf 1138976170883411369896697167948)) (.fork (leaf 911196409186092210184164016208) (leaf 4522487))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 130304812884013)) (leaf 4506085)) (.fork (leaf 66527500755017) (leaf 70926084087873))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 50064736314)) (leaf 40669405231)) (.fork (leaf 53795217) (leaf 4358465))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 4366867)) (leaf 1084509830362490931463398277174)) (.fork (leaf 56908557) (leaf 4505987)))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 767577834835439091427274276902)) (leaf 673482905652376172523805573128)) (.fork (leaf 53332555767837) (leaf 470624609051))) (.fork (.fork (.fork (leaf 42682916941) (leaf 458677773053)) (leaf 85221614641283)) (.fork (leaf 56631493189671) (leaf 56695539))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 56629748359175)) (leaf 822053845287203943693542785036)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 109410601984131)) (leaf 55024167))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 4424089)) (leaf 55958169)) (.fork (leaf 4588027) (leaf 4243757)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 1163730740281207899548793618518)) (leaf 70926620958785)) (.fork (leaf 140203907735727) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 140202699514015)) (leaf 87421577486363)) (.fork (leaf 4473315) (leaf 70926889607277))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 762606125262424593148619816980)) (leaf 99509627953173)) (.fork (leaf 62125695672361) (leaf 4522493))) (.fork (.fork (.fork (leaf 51809779796) (leaf 58384737)) (leaf 911196409186092209084383756336)) (.fork (leaf 96218744217647) (leaf 476665144109)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 4243741)) (leaf 4276521)) (.fork (leaf 113809185431687) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 99517815234611)) (leaf 35737416605713)) (.fork (leaf 57449295) (leaf 4465183))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 53331750363153)) (leaf 4301323)) (.fork (leaf 134704738771141) (leaf 18143888220177))) (.fork (.fork (.fork (leaf 470893077275) (leaf 649)) (leaf 990414901474535384244131266576)) (.fork (leaf 4506031) (leaf 822053845287203942044074016780)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 4522453)) (leaf 35737953542169)) (.fork (leaf 50601672770) (leaf 131405532487823))) (.fork (.fork (.fork (leaf 4424185) (leaf 54843921)) (leaf 4325655)) (.fork (leaf 56628003266567) (leaf 131404458745903))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 4358523)) (leaf 57731273482279)) (.fork (leaf 4276505) (leaf 70927023743087))) (.fork (.fork (.fork (leaf 62129454063689) (leaf 62125695688749)) (leaf 4473301)) (.fork (leaf 583) (leaf 51132995575837)))) (.fork (.fork (.fork (.fork (leaf 121509793849485) (leaf 454113813233)) (leaf 123709622509769)) (.fork (leaf 439213826761) (leaf 1138976170883411369896294056012))) (.fork (.fork (.fork (leaf 135805190037703) (leaf 53332287348761)) (leaf 55827081)) (.fork (leaf 831958574674898568059919368208) (leaf 123709622395033))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 3, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 70] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48, 56, 8, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 1025081454921766890906921844766)) (leaf 124801482793059)) (.fork (.fork (leaf 4489697) (leaf 4456849)) (leaf 130307497681093))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 96211495673871)) (leaf 4596271)) (.fork (leaf 95117218521101) (leaf 24740957921293)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 1143928535577249675704961974350)) (leaf 58006419)) (.fork (leaf 1247920940039705221736103870584) (leaf 62129856897103))) (.fork (.fork (.fork (leaf 4571523) (leaf 4506057)) (leaf 4301323)) (.fork (leaf 4432411) (leaf 69825498701903))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 881482221023039860632889884708)) (leaf 48934106603603)) (.fork (leaf 70927023349823) (leaf 53746059))) (.fork (.fork (.fork (leaf 435992208065) (leaf 134705544192197)) (leaf 671)) (.fork (leaf 655) (leaf 43354087511)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 4227369)) (leaf 87421443301511)) (.fork (leaf 4489725) (leaf 55530236715013))) (.fork (.fork (.fork (leaf 44535523156041) (leaf 1105924)) (leaf 4506063)) (.fork (leaf 56531679) (leaf 43433863553039))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 132506789388489)) (leaf 53778831)) (.fork (leaf 4571573) (leaf 1010224360840251973481186525208))) (.fork (.fork (.fork (leaf 4563499) (leaf 4407755)) (leaf 61029942616163)) (.fork (leaf 53331750035473) (leaf 1010224359954776731096469012504)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 970595771292620742025836265480)) (leaf 955748349207967563039883952259)) (.fork (leaf 66526426865689) (leaf 70926889590897))) (.fork (.fork (.fork (leaf 49796268086) (leaf 135805726941411)) (leaf 41877512257)) (.fork (leaf 635) (leaf 460154348287))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 109411541508227)) (leaf 35736342749201)) (.fork (leaf 136905641205941) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 4587983) (leaf 140204310323383)) (leaf 4456945)) (.fork (leaf 935920755438411884356153589818) (leaf 59930430972003)))) (.fork (.fork (.fork (.fork (leaf 119310502125765) (leaf 822053844696854088489839919116)) (leaf 62128917192777)) (.fork (leaf 4374813) (leaf 817101480593356630685620125706))) (.fork (.fork (.fork (leaf 53565813) (leaf 33538661785629)) (leaf 68725718491165)) (.fork (leaf 24740152582149) (leaf 54712833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 4292945)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 4424177) (leaf 473711993635)) (leaf 132507191861423))) (.fork (.fork (.fork (leaf 673) (leaf 62126769446957)) (leaf 105015105904687)) (.fork (leaf 464449839883) (leaf 4342033)))) (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 911196409186092210183895384112)) (leaf 4309253)) (.fork (leaf 68725718556701) (leaf 66528037642343))) (.fork (.fork (.fork (leaf 476933612333) (leaf 4211031)) (leaf 136903762026697)) (.fork (leaf 130) (leaf 4211027))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 43891023967)) (leaf 66528440279095)) (.fork (leaf 53205321) (leaf 681))) (.fork (.fork (.fork (leaf 136905775456473) (leaf 1109271653573455062323789299776)) (leaf 452368769771)) (.fork (leaf 931005867408065628105368862776) (leaf 54319569)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 61029271347279)) (leaf 120407194820635)) (.fork (leaf 68727060930605) (leaf 55990941))) (.fork (.fork (.fork (leaf 4538769) (leaf 437468783299)) (leaf 435857973953)) (.fork (leaf 970605443289509498214958530568) (leaf 96216999387271))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [40, 47, 55] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 4522393)) (leaf 54303183)) (.fork (.fork (leaf 4276601) (leaf 4555257)) (leaf 5021748))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 15971647750865510403)) (leaf 56892171)) (.fork (leaf 437334549187) (leaf 1178595087880760525202285363292)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 57990033)) (leaf 4587989)) (.fork (leaf 4276565) (leaf 56498907))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 464584073995)) (leaf 72018749874179)) (.fork (leaf 136905372803273) (leaf 53328528793617))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 51133264076869)) (leaf 98)) (.fork (leaf 1242966761957119472988094644342) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 57285435) (leaf 5021876)) (leaf 53331750412365)) (.fork (leaf 131405532717255) (leaf 66528440148023)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 4440571)) (leaf 4210999)) (.fork (leaf 127007083520135) (leaf 451160662759))) (.fork (.fork (.fork (leaf 96210421899303) (leaf 732911281978543932467369508872)) (leaf 96218744414255)) (.fork (leaf 792339658304644129070137081888) (leaf 140202699579599))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4211039)) (leaf 4538839)) (.fork (.fork (leaf 130307497500845) (leaf 56924943)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 4538831)) (leaf 53942691)) (.fork (leaf 4424133) (leaf 886434585716887172541300916262)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 56154801)) (leaf 87420906365063)) (.fork (leaf 99515801968661) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 69827109511223)) (leaf 46440415236)) (.fork (leaf 4325725) (leaf 50467438656))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 4506059)) (leaf 132507192058031)) (.fork (leaf 4473321) (leaf 57731139051561))) (.fork (.fork (.fork (leaf 55450203) (leaf 68727732084829)) (leaf 70926889394241)) (.fork (leaf 85214097530891) (leaf 66527500509225)))) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 87421577420827)) (leaf 1158785629363639204299945443412)) (.fork (leaf 44535523123217) (leaf 91818415939715))) (.fork (.fork (.fork (leaf 643768717489364360317315907589) (leaf 1129071441495734758279226654792)) (leaf 673482905652448238364382052360)) (.fork (leaf 80823433846787) (leaf 693292364427837482149534138376))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 48934106603545)) (leaf 54494462076)) (.fork (leaf 51407077454) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 827006209981051255601953849414)) (leaf 58384743)) (.fork (leaf 76425118900227) (leaf 26941055115281)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 118209782145159)) (leaf 4342049)) (.fork (leaf 53008689) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 58384705)) (leaf 56630151028807)) (.fork (leaf 4424149) (leaf 136905775325399))))) (.fork (.fork (.fork (.fork (.fork (leaf 65426780774423) (leaf 65427989127267)) (leaf 98416693764227)) (.fork (leaf 4571529) (leaf 47245819920))) (.fork (.fork (.fork (leaf 56367819) (leaf 106115557138605)) (leaf 25839664226311)) (.fork (leaf 59928820162629) (leaf 1168690358751333830316596068440)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 625)) (leaf 461765157637)) (.fork (leaf 57613155) (leaf 4571551))) (.fork (.fork (.fork (leaf 53332690051161) (leaf 85218258296859)) (leaf 1183547452611514839356069757022)) (.fork (leaf 4210967) (leaf 4424137))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(endC h 50 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 54] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 124, 76, 44] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 4391293)) (leaf 4309361)) (.fork (.fork (leaf 107211712913411) (leaf 138003542139035)) (leaf 990414902064898750246649135120))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 16084304263614980227)) (leaf 136905372803301)) (.fork (leaf 130303739076653) (leaf 95119232573485)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 66526963769429)) (leaf 123710025179351)) (.fork (leaf 1134023806189555049689116655690) (leaf 53401953))) (.fork (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 66524279119897)) (leaf 139104127393965)) (.fork (leaf 55530505150469) (leaf 4243797))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325721) (leaf 39058595863)) (leaf 68725718556749)) (.fork (leaf 851768033450251791294590943256) (leaf 66528440164439))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 1247920940039705221737177874552)) (leaf 123709890928845)) (.fork (leaf 58399683) (leaf 125906229502117)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 107212249784323)) (leaf 4588001)) (.fork (leaf 69823216672815) (leaf 442032743119))) (.fork (.fork (.fork (leaf 4325685) (leaf 4276569)) (leaf 1064700371882249584611865968782)) (.fork (leaf 4538783) (leaf 846815668756404478836625522758))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 3 (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 931005867666333557035696324664)) (leaf 58186665)) (.fork (leaf 4292909) (leaf 53002939))) (.fork (.fork (.fork (leaf 4506097) (leaf 4571575)) (leaf 42336097181701)) (.fork (leaf 4407711) (leaf 4334095)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 61027123585067)) (leaf 639)) (.fork (leaf 117111747322053) (leaf 1188499817268455153417690808416))) (.fork (.fork (.fork (leaf 450892194535) (leaf 125909316690019)) (leaf 4268551)) (.fork (leaf 35738356211759) (leaf 4342021))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 139105067032699)) (leaf 124808194449539)) (.fork (leaf 4391295) (leaf 4473289))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 53332287234073)) (leaf 4440493)) (.fork (leaf 861672762837928402911926845516) (leaf 4440499)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 4555237)) (leaf 39035280089091)) (.fork (leaf 122609976598687) (leaf 70925010083873))) (.fork (.fork (.fork (leaf 66527500754985) (leaf 7129)) (leaf 136904835915977)) (.fork (leaf 4227449) (leaf 4555249))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 121509793800333)) (leaf 139100905971885)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 4407779)) (leaf 61029808365607))) (.fork (.fork (.fork (leaf 455724622579) (leaf 140204578889967)) (leaf 99513654485013)) (.fork (leaf 118208171548823) (leaf 55417431)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 443375084243)) (leaf 136905775440087)) (.fork (leaf 4243795) (leaf 128107668906121))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 4465183)) (leaf 732911280207620468745741565960)) (.fork (leaf 48934106505241) (leaf 134702322327605))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 1109252612881106658073752371264)) (leaf 54876693)) (.fork (leaf 106115691372719) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 4243781)) (leaf 871577492225609516479488393296)) (.fork (leaf 136901614297269) (leaf 4473271)))) (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 4538849)) (leaf 131407277777123)) (.fork (leaf 53332690018391) (leaf 4243813))) (.fork (.fork (.fork (leaf 44964896879) (leaf 4260113)) (leaf 54335955)) (.fork (leaf 132507057627309) (leaf 455858856691))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 70] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 68] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 16084238292916330507)) (leaf 4505993)) (.fork (leaf 42334217707533) (leaf 1208304440598833875863278518376))) (.fork (.fork (.fork (leaf 4227393) (leaf 4563499)) (leaf 4596271)) (.fork (leaf 4538777) (leaf 812149115899473287231209766920)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 140202833862863)) (leaf 136904298930377)) (.fork (leaf 131403384741935) (leaf 66526963769431))) (.fork (.fork (.fork (leaf 4391269) (leaf 62129454243913)) (leaf 24740957888517)) (.fork (leaf 455456154355) (leaf 1208304440340565946931072008296))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 139103322218709)) (leaf 52822711)) (.fork (leaf 69826975162455) (leaf 58384695))) (.fork (.fork (.fork (leaf 54352341) (leaf 53331750412305)) (leaf 1138976170883411369896696709196)) (.fork (leaf 55073325) (leaf 4407707)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 53328528744465)) (leaf 931005867666333555936184696888)) (.fork (leaf 4432411) (leaf 62129856700463))) (.fork (.fork (.fork (leaf 970605443289473469417939566600) (leaf 657)) (leaf 472369652513)) (.fork (leaf 55401045) (leaf 127008962797667))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 43] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 4555259)) (leaf 434515632827)) (.fork (.fork (leaf 4325683) (leaf 4243805)) (leaf 57731139264581))) (.fork (.fork (.fork (leaf 54139323) (leaf 128107668906181)) (leaf 70927023743073)) (.fork (leaf 4325697) (leaf 732911281978507899821858521096)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 4243717)) (leaf 66526426865737)) (.fork (leaf 1168683104938148213610415063128) (leaf 42414448713))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 693292363247137775041065943048)) (leaf 1129071441495734758279361364040)) (.fork (leaf 4243835) (leaf 58384719))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522399) (leaf 30239321546759)) (leaf 57645927)) (.fork (leaf 4358513) (leaf 62128917192783))) (.fork (.fork (.fork (leaf 4489723) (leaf 990414902064898750246649167888)) (leaf 599)) (.fork (leaf 4473335) (leaf 62127843418185)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 67626072694811)) (leaf 46843117578)) (.fork (leaf 56187573) (leaf 44025258081))) (.fork (.fork (.fork (leaf 4342109) (leaf 1228113899115955198962762645616)) (leaf 122606218076311)) (.fork (leaf 68727329169461) (leaf 62127843434569))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 140200686117023)) (leaf 53331750395977)) (.fork (leaf 130303739125805) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 53598585) (leaf 457335431929)) (leaf 1109271653573455062324326301760)) (.fork (leaf 68727597867061) (leaf 53188935)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 4489645)) (leaf 62129454227497)) (.fork (leaf 95115071037453) (leaf 133))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 47380054034)) (leaf 4309293)) (.fork (leaf 871577492225609516479488393248) (leaf 112706183602245))))) (.fork (.fork (.fork (.fork (.fork (leaf 4588023) (leaf 58384753)) (leaf 4440531)) (.fork (leaf 4334095) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 35736342732825)) (leaf 473980461859)) (.fork (leaf 473577759523) (leaf 139104933028021)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 121510330671253)) (leaf 53330676293649)) (.fork (leaf 53823291506) (leaf 4522489))) (.fork (.fork (.fork (leaf 69827243728991) (leaf 4555255)) (leaf 4325657)) (.fork (leaf 54532587) (leaf 1138976170883411369896697168012))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 74] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121509793849541) (leaf 4440541)) (leaf 812149115899509316028228730888)) (.fork (.fork (leaf 4374801) (leaf 4489665)) (leaf 18144022437911))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 58219437)) (leaf 53332689952847)) (.fork (leaf 52212482138) (leaf 4440549)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 45099130993)) (leaf 1143928535060736335292688089166)) (.fork (leaf 990414902064898750246514917392) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 53332555702301)) (leaf 4522465)) (.fork (leaf 1223161534459014884902752075886) (leaf 116008879808643))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 140203773255855)) (leaf 464718308107)) (.fork (leaf 461496689413) (leaf 70925010329681))) (.fork (.fork (.fork (leaf 42145980485) (leaf 125908377215173)) (leaf 56138415)) (.fork (leaf 16079734143533146123) (leaf 132506789404873)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 127008827564131)) (leaf 4309351)) (.fork (leaf 58022805) (leaf 47830433718279))) (.fork (.fork (.fork (leaf 70926889525313) (leaf 132507057823917)) (leaf 5218911)) (.fork (leaf 69826572574767) (leaf 66527500738633))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 40, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129454243881) (leaf 70927023743041)) (leaf 70925010313305)) (.fork (leaf 4473317) (leaf 4456919))) (.fork (.fork (.fork (leaf 4243787) (leaf 577)) (leaf 95115071070253)) (.fork (leaf 69826572574823) (leaf 120406925860891)))) (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 1084509830141125496230477217846)) (leaf 4530727)) (.fork (leaf 57105189) (leaf 478410187567))) (.fork (.fork (.fork (leaf 4292987) (leaf 1158785629363652716749034913876)) (leaf 4522389)) (.fork (leaf 52883652708) (leaf 85218258280459))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 85222151577731)) (leaf 139103322218701)) (.fork (leaf 55528894341157) (leaf 4374825))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 113810124972175)) (leaf 123710025162911)) (.fork (leaf 4424129) (leaf 1134023806189564056888371396682)))) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 1178586625400023222798062420060)) (leaf 140200686117039)) (.fork (leaf 99509359501333) (leaf 136904298930389))) (.fork (.fork (.fork (leaf 31339772813353) (leaf 106115288703129)) (leaf 827006209390692394298373619726)) (.fork (leaf 4309317) (leaf 29139004497941))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 135805324288227)) (leaf 66526426767385)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 62129722695761)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 4506029) (leaf 461630923525)) (leaf 653)) (.fork (leaf 1158785629363652716749034520660) (leaf 4260119)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 70926621089889)) (leaf 56171187)) (.fork (leaf 4440475) (leaf 4243789))) (.fork (.fork (.fork (leaf 43756789853) (leaf 53762445)) (leaf 463241732871)) (.fork (leaf 4506001) (leaf 688339999733882083300511727622))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 4473305)) (leaf 4497955)) (.fork (leaf 123709622509781) (leaf 4235779))) (.fork (.fork (.fork (leaf 56630687899719) (leaf 72018481422339)) (leaf 96218475782191)) (.fork (leaf 53332287348809) (leaf 96210421866511)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 61029808201775)) (leaf 4391289)) (.fork (leaf 443643552467) (leaf 39192829977))) (.fork (.fork (.fork (leaf 112706183635021) (leaf 119311441666201)) (leaf 4506089)) (.fork (leaf 4243763) (leaf 96210421899279))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 40] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56628540203047) (leaf 4456951)) (leaf 127008023044231)) (.fork (leaf 4243837) (leaf 4227441))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 85221748859011)) (leaf 55056939)) (.fork (leaf 4227417) (leaf 87421577519247)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 66528037642341)) (leaf 140202833862815)) (.fork (leaf 1079557465668652625655670014100) (leaf 54483429))) (.fork (.fork (.fork (leaf 58384741) (leaf 137997098901595)) (leaf 1119161876109595754168954421316)) (.fork (leaf 473846227747) (leaf 48933972287513))))) (.fork (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 688339999733990172990103502854)) (leaf 44535388905541)) (.fork (leaf 457201197817) (leaf 56711925))) (.fork (.fork (.fork (leaf 4588009) (leaf 812149115899509319876720754696)) (leaf 57731273269289)) (.fork (leaf 101716972740661) (leaf 38521659407)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 42334217674757)) (leaf 4358509)) (.fork (leaf 69827109511271) (leaf 64328208916533))) (.fork (.fork (.fork (leaf 118208171532423) (leaf 1262776220732490710621275799678)) (leaf 4555191)) (.fork (leaf 72019286728707) (leaf 4407683))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 70926620958809)) (leaf 5014110)) (.fork (.fork (leaf 54663675) (leaf 140204577906811)) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 70927023808609)) (leaf 4489675)) (.fork (leaf 631) (leaf 41743278143)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 62127843434573)) (leaf 4440573)) (.fork (leaf 58384725) (leaf 4276553))) (.fork (.fork (.fork (leaf 4538779) (leaf 140203907735783)) (leaf 831958574674898568059919368264)) (.fork (leaf 70926889525345) (leaf 4407687))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 990405230067978467210733617168)) (leaf 1247920940039705215139034103928)) (.fork (leaf 113811198697607) (leaf 4424141))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 4440501)) (leaf 4505997)) (.fork (leaf 112711552868493) (leaf 29140078338053)))) (.fork (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 4325753)) (leaf 454248047345)) (.fork (leaf 96214716899371) (leaf 1193447346517305449837751713954))) (.fork (.fork (.fork (leaf 4424109) (leaf 1188490447982663666200514658400)) (leaf 62128917192781)) (.fork (leaf 4309265) (leaf 1084492905179650891422031331382))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 56, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 55974555)) (leaf 29140078370853)) (.fork (leaf 623) (leaf 460288582399))) (.fork (.fork (.fork (leaf 54696447) (leaf 4522395)) (leaf 4555235)) (.fork (leaf 105015642808479) (leaf 56335047)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 438945358537)) (leaf 4325661)) (.fork (leaf 35737416622125) (leaf 4407751))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 118207768879239)) (leaf 1178595087991454503742496538716)) (.fork (leaf 35737953558581) (leaf 679))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 52642485)) (leaf 911196408632676376074215096368)) (.fork (leaf 57662313) (leaf 70927023825007))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 58039191)) (leaf 470758843163)) (.fork (leaf 4497955) (leaf 47782756376)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 105014032031887)) (leaf 58383297)) (.fork (leaf 4456905) (leaf 139104127590573))) (.fork (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 980510172086854270676569718796)) (leaf 38655893521)) (.fork (leaf 4522421) (leaf 4309289))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15645bf4c29804a2dfa613c9f716fd30961ad8b7e984721045bf4c21831a2dfa60fc2af16fd30765bf879b1701306e5bf80e7170130665bf85451701305e5bf81c5170130565bf83911701304e5bf8011170130465bf8a051701303e5bf86cd170130365bf83691701302e5bf874b0c213026353807c980f187c5bf4c058d4e27fa601c6a71179300635383c297ff1a9c25e838297fb1bbc5c04bfb878e2e025fcc9c517012fde3468b8097eb0c9c5c04bf3970200ac1504a8f951e2e025f8cb810d920a825f7c98b17012fb632d8b8097d70ba45c04be98fc22e025f3c4ad17012f960918b8097c722e45c04be183ee2e025efc3bf17012f765bf86d117012f6e5bf836f17012f664268b8097af2e0428d8b7e97ab2e0449c8b7e97a72e043b88b7e97a32dfc2268b80979f2e040608b7e979b2e044cc8b7e97972e043328b7e97932e0417b8b7e978f2e044e68b7e978b2e0413b82a097872e043af82a094d729ac5c04bc197020a4c5bf4bbf88b22e025dec0cb17012eee4d28b80977319c45c04bb7860a2e025dac7f717012ece35381d29763262432c80d2975f195428685570e7e095c449814d107e232421a807697172e2c0934bad8fb60ab25d5c00f17430dfc2784b7796ee159c1734ba9916219bc2918ba70afe111c5d48b77167a2e7c18b845705ce0dd42b3827f025a058c5d04ba985ae0ebc1734ba18c622e825d3cb3d0b922e8a5d2c2710eba2cb4598888c97471ea45d0ca99076d2e7e5b989eb15822afc13281830d6e2de25cec98f0af2270a5cdc7a50fb12e6649b85ff052d2e164b28b85144a289c46c84c7010a11ea5c2cb7110fe03ac3d0808511b228ac2634b9197222954528865d0a26263c2bc884517092e5e32e8b9183fa2e5640c824312ca2e4c5ca8a2714562e425cacb9505661c9c40c83230486269c0428ae3098d2e56075847b10fe2dc451288d915ba2b7c26389a70c560c8c3934b93945228b45c8c9dd16e223645c7c7a110fd2e3616b83af088d2e2e21e8361020e1d0c4f08599019e25240728874971329443044b87880e131a5c2c60916fa2c244e184c7048602125c1c24500c12dfe4b18b7e9703188c5bfc741083d2df65288609160e294c4d34b7b88662af43aa4b7988662d843aa4b7792fe2dd648b8b7393d60d2a5b8c6a70b252dbe41a853496db061429a4b6b923614d25b4c1e10a692d9e114853496cb14d415281b096c714d443581b096c314d41c281b096bf162c3084b5d842618425adc6ff0c212d661ed861096af015c3084b5593ae18425a9c1ed0f112d464de8788969f203c3c44b4d89b61e225a5c95d0f112d2630e8788968f1e543c44b4588e21e225a1c0e10f112d0636f8788967f1e2414a8462967b1e244d5846296771e243fd8462967314d40e680d8966f14d41ca80d8966b14d400a80d8966714d450580d896631e243c88382965f1e242358382965b1e2406e838296571e244388382965325cc3084b2787621842592c61100620a82591c611136a0a82590c61106160a8258fc611044e0a8258ec6110e160a8258dc4e901b12c660b080d8962f23fc06c4b158b8e0362589c72f01b12c4622a80d8961f03644d08868961b03641808868961703642618868961303644698868960f03642c68868960b03643cb838296070364239838296030364071838295ff036443b838295fb0d7c3084afb8706144406c4af98706064c06c4af7870624bc06c4af5870617d406c4af381d20e0a578c87d07052bbe506838295db1b4c1c14aeb86e20e0a574c85107052b9e1c188cb00012b961c1820b00012b8e1c183d300012b861c1805100012b7e1c1869700012b761c1833300012b6e0f381b095b326e40d84ad78cfe06c256ac31103612b4e03881b095a3254c0d84acf8c2a06c2566c2a903612b2e3c681b0959311a40d84ac78362287c29a4ac583621b9429a4ac386fa06c2560c1b1053214d255fc1b1135e14d255ec1b1100214d255dc41505412ae604982a0956f18e41504ab585860a82559c7b905412ac61fa8462955f25642314aad8c36118a555c46d08c52aa64398462954f14f42314aa58a52118a551c1a308c52a863038462953f1df42314a9d88c6235c3c44a9b88c616443c44a9988c610743c44a97836204bc4344a958362231c4344a93836216044344a91836208144344a8f93fa0a82546c90305412a2e2e682a0951309341504a878e660a82542c41105412a0e4b682a0950318d41504a7f857e0a8253ec7b1054129ee150806d0c2129e630982a094ef0a84153861094eb0a84232861094e70a8406d861094e30a8429b861094df0a840d9861094db0a84068861094d710fc1504a69818a21a2533c9d110d1299634c886894c70cd44344a6190d21cdc06c4a5f90d2023c06c4a5d90d21edc06c4a5b90d203ec06c4a5990d2155406c4a5790d227cc06c4a5590d20d4c06c4a5390d220e406c4a5190d2142406c4a4f90d213140004a4d90d204e40004a4b90d223540004a4985420c743084a4782aa0a82522c8ef0541290e2dd82a0948308ec1504a3f8e3a0a8251ec3fd054128ee2758000947309240004a378732000251ac01b000128ce00088a5070528c60008569070528be0008805070528b600088e1070528ae00085a3070528a600083ef0705289e000806b07052896000894f0705) (ReplayFast.packedGroup 6 0xbec50d8b409b5b2c6c4144dab824a358a6d4cb29104e06826d3c17b12f136966268b2910b5340e1bf8864975b0c5c685821502e60b1c01185ed116a2eb43ac8ba91a05368e5b08b8d88662e341734cc5998a21926d0c39d0655367e0bb8d769abf31345948d5f09f136766268b2909ee0a3429389c71b37330c0044d99892a31c43044d9784aa36565d08a169ac3313459484771ac1364e2ce82a299d322c42bf8ce9088d36463ac811a9b1f0e740564ce996ca33a26c6cc07119218f2674cce9157a1d541738c731b170ebc13282d69b132fec5104d87893a10ac2f0883116f5361662a82109b071fb44b84d8189fe31e26a2ca991a8935fe39f80fe9afb07c44768239196a15c457082ac9af70b640038ac29af322142914d779652313442d4d558c0635526bacb590fb135ce6a584470afe22c26b8c6191ab135be62d8a209adb280c05d4d6b8a3a06e26b4c4df0f2535565958b2d165e35246aa84969aaf31ac6ab4d67974e148a6abc6831aad359663687489ac717443de82329a2b34544584d6189f2357e65486049abb21d43cc852e9ab702a42198b730c91356661a86c11991355e2f28a709aab325432f4d538ba2123c361826f00ee02ac4fa8715107e224c4878cf3029a15b4155844f016a35226a8c61916722cd46a4899113361c144ef4d4f8ada0dfc05a4d4d893a1d54418842a9a9713fc13282d7075e0b9a69dc4811a76172269bcd250b9212041ba866f08ae148c18b88851a6e1cc26a4c4b5164a04a266ac54319a92e5e0d58b969a13342400c4b7796ee17ea685cd0b0521337666e863096f313fc5bc4d319a62228a6a3c99514060b9a6a2cb3d076e22c417380f314061cc44ca86f49a870ab46a0c5710e3532ae6168b5f187622a465582dd1a7f0dfc2b64ad998ca1b1456c81d89a7b10941ce83e49a770b9c4588d39875e345269bcb6308660b9c45885e10dea127450189949a6b20fc21a4c79974e31e41734d119a221c5a699c4f30f7934c63aa88310e992c1662c8b049a5f11d42eb81f49a5b0dfc3354d2b893a2de621585e110622de2694c2890c9933266058cc89a4f315437e4d1d92ae3472602caf51809349663c82e69a471da43ec4d21859e1b2a674cce905cd347e279848e9a3b302c61e883d1991346e3e6870499f31b0c67c4d198512267268bc6f50e613456223857e995b32b44a44d13985a22a2688c7cd0af933665bb85fb19b1343e1ce82c09a1b0b3c09f80630bb52e066248b8096ff268c4ec4b8188061c845c0813116fd342e5098d09856e33760b18cdd16ee09fa679c0ab107e33cc4494d078d861d62682c43d06c20b3c676cced0bb533f63618cfc9a071b0c1ee8d018ba2123a67fccc50cd533f613783d100ed33ee5d18859007133e6137807699ef0ebc5ba80a899eb24ec3f54cf38ba2243c247814d0d8633bc13782ab00ed33c628e86a099df26dc60e867c99db018c43a813f0f3214bc22d4ceb88b604fc0314ce996c610cc5c6c8b116e62e342bf4b05960a2cc459b81b499cf03cc4a04ce597420872671c94919c31d0c067859913c1337e3d4852299bb04b44584cdb873a0dda664c07b13a6332438b4cd98afe22c266bcc6b08fd33563068b97935a087c3578423172d334e4ee88d899a3053403b890f086a333e449883e999b278c555859a999714545f2859a99931f3417f4cc799161b6265fcafd16722ccc65f4cc586fe2312661c4b70255330657e81a8997f15ec64881a8997b096c65dc875037a1e644304cb5996a289446c847b172212543a189e10b32033c4a480e510e932e656283f094e3220c53882b4996f302c59e83770db20bec4cd87ef0ad62ffc57a8af9164d32d65b8887f01d62e4424a874313c21664067894901ca21d2659cc81134d32c63a1887513c203942cc8949019d32be56e84c6995b039443a4cab98b60aac4648c07029132a61c4813d11b5329e6358603138d2e1e5178b8717252df634583c50af2263c3658b7c9933313464c4ca595c22b945c24ca39276070a650cafd193e32444a34c9f95fa2d7c23b87e6993b2bf45978b2b128e32444604c9b8f9a264264cc17710b5325e09584b70b2d32561ce8424992724ec1c44c9193221f3450e4c8f8a3a1502646c2ff19171f340f24c898cd60dfc0074c87871e12dc0044c8595ce2b944d38a2f1726131c2038b7d11f21b2c641868a973b29445298609134e1b2c5ce4c83931e15e2640c9c304852e5e0d2889b032a2e5a5d1c5c9174531fe21982e716e631f616b83ae98f731cc3aa4c7984ca0b5c1d784470afe22c263bc49d0bc210ca63ac1f1015620fc449873f13b2268c29185c9174e12041ba845707ba174424786c30eb2046c1564c7393d61ada5b9cb7303052dd65ba80a098e321145cb4b95917e2e52637c643059131b63df849098d7040c44b4c698aba076a633c3a9005131964fd86c698c70d744214c618a1e063a62fc92d0be13176138875c98b710e40584c599312196262bc4ab024131561de803e98a727043434c51863e2052627c4e102ad313647985bc989708fc38f4c4988020202623c5470391311650486ce98870db44254c41926e17fa61fc2850edd30f628c8b7e9877066c5bf4c39926a2dfa61bc5f916fd30d613e8b7e98671d9c5bf4c318d4e16ba617c6a70e2130b65bf841b0c212ca65948b7e9857)) (q (ReplayFast.packedGroup 6 0x22c46fe8d4508c229cc5c78c8506c210f409383c51616295c18b87d91bfa35142308a831882378c5d483dd0ba237745968b2f07ae2e4c01b87d897272e4c7338a47156e1db423f8b9b1cd6227c41b8077086a36cc41f88ed0f7a37641198389024a04f448987c494e71d54639826505ae34e429189a313b21cfc449883f06b210d47338077148e1db47354b939bae2e3c66a87d907ae32141b0843d024e0f145858a57062e3514299814500d22ef45418c411bc62ea41ee85d1091e2e4c52a81a5167e0d644fa87bd015610d46be807719b629cc53b8d8114e22b54717821906f22eca6c0ca7315062cb459787c7046604943e28425073a0ddc6658dd9985a1e4c0bb8dd899b71f646168b2d165e11fc5cd87c7106e08cc3c9812502ee1f1466d8dd89a8b39446eb8b8f15062b1418189411a8a12746c08b790a460f5c4d189d90e7e224c41f8359086a399c03b8ab71b9537f67288bad1bae1f645418c41190a0d8421e8127078a378c5628c2d1616295c18b83031282351424e8ddd1bfa2e1c1b0843d096231046428127078a378c644877f150605145f58ccc9bfb36045bc8dfd0a460f5c47689a313b21cfc44980ff06b2399c01b87d9156e2cb4597847f1736227c41b85e5046602a409284bb0f8a39b400485971b5a3762736c4b70bb932266298c41165a2cac19087ed0c1632241074e6b956e25143a3840c9cd33114305800f071e0dfc25b84f10b2e25c458a88289ccf310438a8b5f1bc63272732cc4d00c209742ca4c7598ce1eea718cc071c6137f65b184ff1bfa349463a4e63967e3592730cc490fbd397e57e8b989a1b310415d860a973b285c5948e349a83338c38d887503e215c42dc8d410f32090c2978b9d08b634340d24e5d96b223026d9ce551b6607c272dca171cb30dfc3ad4e57874a09ba657c4d911261c0439f4cd397fe0e743f74a2b98ae04226f3c83d18d62d7454d8c391bcd37de31582b308f637dc5158a2719a537de6578df69b4f1e043fe83e71b4d39560118e4b858e2dce0b98d3b842a342e68580c906ea34ec16b8b730902392c2e44cd599aa21d2729c37508ad338e43a8ce3171139463518e4f813239362ab8bad8a1a375e32a8b8f971e0fec6eb4ba782a628ce5198ba71bea2eb2725cdf5062d28ce6748ba6971f00f438d83bb171d32d665a871b0ae22b9c1564b91834a2b7c5c84cb5834a2b7c65a4b8f9bba0ab26a0cca5055932066408d41171d320657282ac9c3b069456e8b919bee12545c84b8f834a2b7465a4b71971e2dc25c9cb931c3a28a4516805e9c9339246408a33144e391a724ca2f1c8a269a723c9dd170939167228e4701b2242c1c14e479c8e21a441d80d89c8f000449183829c8b391472380010bd20e0a723c86906ae0362722c0d902d60e0a721cc49059623d2720c5e704ce1ffc71fca7d14d624c45f0859a9c7b319c17c87ed0f7538ee637829c970f32941218ae715ca1a2c4e188f9170e269a71ccae11bee2e4424a81a49c6f2fe415e84fa9c6b31343024df9965e2cac6fc4e33965e2cb462b85609c63316c5988b2b026630dc4044e2f875a20343894e2d98d63104301809d008a38843054e2b9882003c462860b05760112714c62106f537d65608abf1be9389e62488f498e3311412a4e1995362f0c5e98e189a232fc40828a7f0435379e6f38d1106512aa663784fb15521ac25c4c1a5161612546388b889c4b0f5c23f4b9781ca2e5a711cc6f17ae2f444f24e2199ea070a63acc75062d372e4dd8dca9c3f1cf460a89709c3b0d8452a843d098e049c2038b7d11f1386e4e185c29c3321745e881bb1766140415c4e1793021c3453c4e15899a10b43fc8a6500c1384e0448e118b3a1332707c4cd0b3a1fe2706ca79028216ac3864e0b90221062704c7f513b1381e39f88929c0b29ac1104cf799ee0b9a701c6a703f5333e055873f199d38065b28a31055a069465a871b0ae202ac41f88930e7e27644d18a57062d37fe62b8b2d165e0b426fecabf15822de26fdc4a517a219426fccb590fcd35d61738ac5157a1d545b38c730b4a099417d82d703be0ebc59387691ae92e9e2e4848106ea032410a8173058e008c2f688b50fb61d6415686c3174e123c29185d10cde0f726fbc0eb08f621fc46c8a2516e137d66928df39b4631ea6f8c72b07bd37be2b882389bdb2a6c5e189e30282260444386db17662f5c42e4ceb99d6176a6f5cc5313a62bbc2c34ccd94d633326f4ca6b03d62fb41104de79816186403d4d3985ce34e45d34de5956a0e7c0774de396121914210867302ba2e126f0cb29189a216a63ecb2f16562d7c31387e6973f2e7c63e82e69bbf07c42dc4ddd95c232d40d24ddb965231344a14dd992861e4a5cecb0d16162e725bdc06517a620aa5b9cb6516c609945b98c7316f5338e0728ce29baf335443a4dd5896e0e3a6e9c74719ad374651f862d1049373e42b85ca97072a3c6268a7f17d212345c14dcd88be305c4a54dcb8e8e11fa6e4c7d30c2e045a6e3cc6b16b20a344e34dc598d62d6414689c699b7336c2124dc39b6a32245cc4ca38712328c5cc4dc1988a045a6dfcc5b16622cac67789df1a37346c0f24dbd98822a042b981749b7723b43c94db984ca19226dbcb290c0936d65958b2d041d36ce13789270d86046c24782ad0ba22ea41ee4db1985a11dc5af88a89b5f) (ReplayFast.packedGroup 6 0x12dc0784faf896e173a7d6c4b710a53eae25b80349f5312dc1964fa7896e10ea7d2c4b708813e8e1bf838d1681307e1bf807f183d28c61bf862914613e861bf80c317fd3e7e1bf83469f3b0dfc1294f9b86fe213a682c0cd05fa34127ccc0cd13513e5e06686769f2b033410b4ac392ea21b45614bd992ea15245ec4f9392ea239453c4cb992ea135465c4f9192ea091a7c7c9750ce93e364ba83089f1714ec11e8c1e9d8f14ec3798ec6962314ec2908b109f1314ec2028a309f0f14ec0ce8bfe9f0b14ec1394f838a7624aa66cc39d003e33627c0c39d0b4a2d9a7bfc39d06563b1a7bec39d0ef62c427bdc39d0f3e28c27bcc39d03213dde1ce893c9eeb0e7435f4de38c9e0b846f14f738c9e16c47494f718c9e204a7b7c64f13053db632783649ed7193c4684f698c9e0fca7b3c64f0f053d9632784e29ec716ac1c38ac29ec316ac0098bd89ebf16ac1178cb89ebb16ac4668d049eb716ac4438bb29eb316ac5034f578b561e2a7aac5ab05353d4e2d5868e9ea316ac09b4f4f8b56256a7a6c77f04ea0bb27a5c77f087a12c25cac77f131e2e526fbc9a70ce60f140ae4e1b934e19cc70d8df69e931f344718b669e8f1f340068b409e8b1f344af8c1e9e871f342b58b269e831f341478b109e7f1f343348bfe9e7b1f3440b4f3b8f9a119a79cc7cd0d013cde1358de29e6b202c65c4f338dd232e2798c1b715853cbe29c8ac29e5b0c547494f2b8a663a4a794c1cb17b13c9e1158a789e4b134453c4f23826a3412790c4bf1a093c7e3f88d049e3b16146824f1b8b42341278cc7ab17653c5e0348bb29e2b122466c4f13828e2d9a788c30d16cd3c3e1ff8c1e9e1b229c5934f0b87963b1a784c9c91d8d3c1e0238ec69e0b067c5884f03927e2c42780c08314613bfe1588a309dfb18045ff4efb83a2250277cc83f01553bde21e812696e313945b84d9f91f22dc62038b709a4b31ec6924ded988219ac227800f0a5938ae6358e2a9b87314c6e14e199c3237b26b0cc651ac132866208ca09b7f31946df4d83988a360a64ecc411939365e6228c1d182e365c6cf4d7198a62a6c5ae8d709b9331146e44e3798de38da6e8cc411ba137966358de49aab31944ef4d8d988a363262bcc571aa9362662d8d8898bb31743e54ef598b6000a779cc5f0ee53bc663589c69ddf31ac3784eed98d61a42775cc6b07913ba663283409dcf315c1684ee598ae125a771cc570f893b8662b889c9dbf31144c34edd98be0a1a76dcc410a593b6662089469daf31043054ed59882217a769cc670c753b4663382c49d9f317c4804ecd98be092a765cc5f02c93b26624811e9d8f297c40e4ec598822092761cc49116d3b0662485749d7f31143e94ebd98de13ea75dcc5b09a53ae663787849d6f316c4044eb598b60522759cc5b061d3ac663286aa9d5f31944144ead988a1062755cc45012d3aa663284f89d4f31944ef4ea598ba2232751cc5d01ed3a8662983d49d3f314c4e94e9d98a6083a74dcc5300a53a66622863c9d2f314c2c34a31946211e274acc6f13c93a4e54e87129d2331240ac4e8f98de183a746cc6f01a93a2e63289f89d13311408b4e8798ca0762742cc650ab53a0e63283a69d0331bc1a14e7f98de1ac273ecc53012939ee62984169cf3314c4b74e7798a6094273acc57088939ce63580ee9ce331ac2a64e6f98ca1b126d6cc65004d3226620825896f3314c39d4e2f98d61e926d9ca9b10b939ae62084f4973731042e94b93988205d26f1cac70fa1321662b80b89bb3315c2fb4dd398ae24ca616cc570ec92dd6605807a9b03314c37c4cdb98d60112733cc410351336656389ee9ccb2fc47324d7d9666318447b4da194be1374613842102ee367c40e8da106ed38d65948e349a2331346884b7d950e3332682ca8f041935de6138d769b6b314c6da4db7989a36da6abc3371aad33be62d8cee9b9b31bc6e64d45988a387a604caff18112ece5e18bb299732fcc65c4b7b98de2dea6fdcc451bf529c66358a7099332ca464c4de994fa14546f44dfd984e367a722ce4507c134a65948c271c6931e663c8d290a4637f41194ba398d60ca269cca6b17d6278a639cc41165e2cac3228ca098f331ac4338b6118f231cc3aa89bb1a722e8c55b874707ae0ad25d1ccd51bae069459e8ba310ce351405581f10b72341409388750f3214bc22d813f00c6176c1678b7d1afa34e44dd8b6118f231cc3aa8cd918d605145858ba907ba1744733835915060f5c32287bd19b636045384d4596162ea41ee85d1091e27d46a28d39137631ac55b87471506153269cc9bb16c231e46398755116234e45ba8b0b17520f742e8848f0bca19b40548c331b622a0c61680ab13ea1c5455b8dd2985b33546eb88b11a722dd45b08ac518f231cc3aa85e5015230cc6d88837167a2e8c43a8cd918d630b46328b0b17520f740d281f11afa16e46ec87990db214bc3e6845b093e04fc03185db059e32146f18a7b156e22a438a887b14e60d626f1cdd716c231e463987550c8a2a0c33689bb167a2e8c66c8c6b16162ea41ee85d119ae336c3a387bd06b23512539c14d121e224a694c6fb150631ac4338ab71b9536c65628b2f1656327c6d88d2908813516620871516be191464e4dfd975a2c2c07f873f13b2268c52b8316990b375c5c787d916c22c2c52b8317190a0d8421e8127078a))) (q (q (ReplayFast.packedGroup 6 0x435e0a28e1121a61fe480550d5991a3a72869c4ff0aa60d4469550d19ace34542a983511be6362a667c5b916fe333c0f850cf99d63f72866cae7194a2b845b8cdf7145228b45178b70a1973f746ae8ceaa1932cf482c50c79a323e9c5708c031b69431672690c394ae2dfa829c5c9217e2cf482950c1951210c473850bf94ae394285ecb31165630ec75d50bb8a563c5a827cb3d209d42e654c8cdea16f3b7c7de87f8a16b2fac80e50b396122c1c79f50b19b461722857cdf50b9142b64ee805f1c8a3e1a855c70915023c943e78b92a153191476a50a789ee3ffa852c6bd16ed428e1d59002a14328cc6ae509f96163e025c8cbc706fe0a0405e4e1d9c7238745c88f3ea13b3a346628ba2a1373f6c4b38b94a13319bc54c8cdd19be33a42e450978702219c8328683156a2dec6d182ef18f542563018cdaa127180c7785091906e075c6f94cd19a6a381c3378b7f07ba35046808cf89d9b35bc77a8ecd08ba0cbc7b38c589d9b35bc77a845d1d992e3e5c7800b0a5633425d7cbaf171d423e6c78e60a11b2f94802508b9a8e345a844d0050e9e3b1282bcbfb20ad421e3f68209210b29cc69a508398aa3522840cbe71d1141fe762874f20fb2f94802507b832e401283ccd011df23f4c83b906314e541de6808ef91fa6002c539507594a23662839d06b172941c677b8a511fb141be5148a2d20db27747f8506b94a23482728ce091ca2381c834cef91a81419e457902ea0cb27543418e2e997317f465c4bfd97fa40ba831ca45177e3c5a830cef91c0e0f747eb8d0114e6358c7e98cf9128a077411a8b78a0bf381c6bf8dd703ba34d282eccd907ca3aba82dc09d1db1361e27f8d86a0b32a646c850579dea362422e8c58a0ab32b467050539532394a827cd17209d41464d984ff1f3231dc6dc802117ea3cd2827ca9919cd40ee81d8d46a09b3f4c4ea8dcaa09730f403a854b1d692a465488a931d0e1bac7425049970e3d1a571cd231b162b8c63f50418b7233b2821d04314b23f645ca8f4b1a422e1c6758d072081411e5608abf208b36e46ad8ae396c231ea70dce1b15c619cc345815c95c72b7c5718b84a08738a46d350418b72357281fcfd91e9540f624984dd1daa2eac638503b95822afc27f8d2a9cd331947344d5196663542664ca9b18a633226afcc651abd35666298a9b1ab1347654d8b551a39367e02f84c711b2269c1e28d9e96e3017c26388d90ce6010c5b84e0b988a308c705503997e231341d585949b9731ac55b8dca9b3b31ac6ce4cbf98822d6465f4ca796ae329a689cac5027a26146895037873a112405e4db3978e193c0268692978b2f142d586db1b6540d65e385ab079e1a4a819cac50f9a127c68950318f9a1dac05e502f978a06bc6d9502d978e081c349502b958a04446895029958a0b746895027958a028c6895025958a19346894e1f988a1c9426e8e1e9c6f2fbc71b4da9989a36a2665ca6b150a332a655cac50c4e32aa811cc6d04c540866368180a03f3144596818aa03b29ac1f4501b94d61c1a80cca6b13c5405e6318b350165405662780de9a4f2a5c6934d85952e3612809ca9118c20daa808cc63152623c2807cc61166616fa525cc43149621ba806cc4314961e3a805cbf1189a0182804cbf1189a0f8a803ca6b13c54016535859aa0072fc4626821aa0032fc462685949fff313459485269ffb313459489429ff7313459481a09ff331a41cb4ff798c62cd42f94cc1988233027facc61166609027f9cb3318c21c8a62acb2f18aa2ce43bb4a4f965e315459c828a98b3316452789b0980b292425b855f18093fc602f84c711b21a2c6cf4c0997821f3438c8c089fdf2f042db8c089763293c5d84c2f989e2cac6174c31989e2cac6184fed94f625d427787389fd729ec48487389fd32f743f4820096eb2a6c09e88eb16e93f9e54d84b70b6a2dd27f2ca9b06fe08dc5ba4fe395361f3438b8b749fc32a6c1fc8b749fbf2a6c0a88b74974f21d40de8ba70c421b8a5cbc875172e06f2714c875174e38a2690c1a51a4218226cccd990349369e6d381a49fbb069416783609fb7069424a85129adb0b9c6b687d89b17362c1734cd585ce0d9c1794e53876e00e43d4885899bb0edc18b8cdd1ca536461db803919ba1b5266fccdf076d339e67383b69c9f0c5c26c8e4f13460162684c3170072342422b4d33862e12047294b7f96fe0c5a728ce5106060c5a69dc14d046634ec6994bad829a08cc5d6890f01fd393672682570299347e0a68d3b1a3d2dce5b9863f046535fe1198d7f1759392e15687151c960e946c84e55855a01dc72a8927023537be15687931bde3352683c2ad1a0e046a7ecc02d0c1134c669884329b7336e40544d0b9a16163c26c4fd78e02136272bc71500ee392c72b4fd58e2a01dc5c789f508693f4e38a89f50155375e6eb83590e2934d603b8d35171d2dde45887d916ee15fa68bcd1711613f46458804901153f3e01c84810da935a601c888510b128ce5198d6894f31cac2d38a7897671cac2418bb29f9b1cac1fb4fcb8e56102a7e4c72b0ffd3f1e2ce80f517653f162ce82229f8716744e54fc18b3a1a7a7dfc59d00f13ef62ce826c9f7716741184b67827a201c5b34b41827a14fc5a04fb9827a288a7dbc13d13cd3ed609e85ee9f6712dc0e08b40964f12dc0878b2697ff12dc3ba8bfe9f63) (ReplayFast.packedGroup 6 0x329c6ff88bb1e2147068de91c1150243348679023146547068de8d671a2a352c8a98a4721921c246748ba907ba445c5c391c12326408c26590cd22223abc08591c31d52318487f90eb095e0494788887b175947068648d671a2a352c3848ce917520f746ee8b2d165e42845198dbb19d6433c0f890f3219a444477c810b1ac6180c09285d923823b928e1d0c91ace34546a58ce915ce2b946138d291abe1b6450b8c611e822e8478d8b1517823ab28e0cd3d1d5d408e86785b903e23be46b38ce917520f7468a8d4b22a629cc88b8a511dee3f640bb8ffd142e2e848c984a3219228045988b2b19de318443d90ff1e223d346138a4700ce132c02084a32192359c68a8d4b167e2d846d1828d095e17f478a8eb11e363fcc5e08e312045454e5239152a047382c756831b204546fe8668a81222146f66b38d151a9626cc6c58a7f2376368c63d8be51cc946ee5238a7f151e26cc2fe8abb1e362f545e88f2502264002888d111219946e66548eaea36f209c7578ca91ff946d657e8d6719d246d43228c731db21b840e191b31f0146d66b38ce915ce2b945978b2b1e062c447d28cc3193e371478851b399ea37128d8d1b10c8a05dc8d78ed8a363359c6748ae715ca3c0c7828dd519263b642428ffca35f321c7fe51ad98ea2e8a8d5c28d095e043482e51a99882191473451a794fe46965f291a3a0fa029480050dd956e359c68a8d4b10ce2a0c832503f9ace34546a589b31b16445c5c3911f21ba40fa8d0c2bb1db1467e6b38d151a96051401b90e6a33b2db4757504d9ace2ddc5418ce917520f746808d151a96219c826519b90ce051466b82692035437684890dca333359c68a8d4b028a2fac53e8ccca32f1fb41908dc2a32b11dc78851939ace33a45738ae51ad62c448c8c1771ff9463e17c8cf699ff0e8c5d18cff1d2d463623b8d48a3173aa423b8b66a3134574850518797de3a228c2c5971d5d447e546911ea307179435e8df2a30312bc7574aa79ace34546a588671ce62a9c738517f8bb23b928beccff174545ee5ac8dfd184e35841bb8d9d213d45e60928ee2a2ef2a348a05175a25a3aa28b9cffd1c7e32f28b8ca81023a3b128b7cd6b1c6945b66ae85b903e23be47038b7f16c62d9486c4c919922399a8b5c507073e37ca88fcbe7223d41a68618d6320d1459652b8d5d0b7207c477c8e0716fe2d8c8b251698bfa368a8b3c507073e4362571d0bf209e0d443da855315c545965b290daa2c743d47c251619fba3d2a861d0c31afd457e0c48c3319ed39ae5968b2f013a39aa8aeca7f17ce402a72ecafd165e2cac72e4ac3976a42044908ac30ea1456e3848a81147e3b1468a8d8b13662a047038dd7125224746bf900918ae45668488b76a2af1b647ff4c57947e29545298c3f0ae6315c10c8c6117763c6a8aacb592125454e5de876d1e3537462b98dd0a2a330dc08a8fb91d19453e25c8d6ea29b19bc1ee8b2d165e381c6b18b7f166a3b8c3568ee6a1e337745198dbb03e23be48788e06a273446489c8d5ca297358c24c8cf8a2932fac7445147976a43928a2c28d1dd5396e72d8ec0a2872edc52290baa01f2d84807510d817e368c8868c7aa2832fa4732900b18f600846d1512b96163e165bf8d5d2273381c89fd13f0b71441633783dd1a023be47038b7f2232414c48a897b0d6644146b14df7976a295c5bf8e0714a632945738df7147e317c68a8d4b22723c6c6688c611f0a44ac8935139950244e289fcef903e144f6630854b1e362ef472650cf9dee3574867513b99ea3bc2892cb2d16563a5c6339124a27328fc3848a5514a62b9c57083a11d8a15cc6cf8bbb1e2d43e64d98a8b147e43e4805513798c2152c78d9135977a29ca7c2cb2d16562b847c251339a2a352c4d98d8b14a62e1c5738ca51dee3d2c6fb8bb517ce2a2c51f8f1b201639945668df2a26334546a5870919d22ea41ee8b2d165e0d141698ec516ee358c61f8e6aa25f197c64a8ee2a25b326c3824d4f9a9e33ba882d0bf209e2cb45978b33166a43d48828d230cbe180c64a8ee69f0b09e47c280b4a25734546fa8c5f165a2cc4595817f04c224545bb90c92232334486388ad0dce33bc72682bd106633dc7278c2907463a5c6e68e8d05fe22846198f48a2530e8c74b4c03906e075c86c4f859f0a34b46018e9ca24f2cbc5958d491bad44965f29006a2472f4478b5105965e2cac8824ac39f1e295c5da8be71eba402c7328acd1585448685f904f1a8e33ac88989b317ca2a14805511fa122402a88ec5730431446e60e8e8ca23337d46748b7ea22f38a46d3511596fe381a735c6031dc92e6e5cd8a6f1cd5444e85f904f1a9640ec68a8d5d1ace16e40f88ef91c0e2dfc5b18b651b0d444651f8c88a21f2adc66b510d94fe442e0829008a21317f487f51079b8a3f4a882cd491fa5440e225910197f63cca87fcbb5148e3c6a87ecabb1e6543ee5f5814514fa333287ccbd11e3543de542900aa1c726cc5b28b6321b6438a87acb6516c6362c8768c7ea1e72e1c8778c82a1e343c45858a5716fd43c65c38c831aba33ac877ca511a41356e6ad8db921db2af463d50eb9e9643a65288fd8a1cf29f469c50e5948e265c78d50e3a1c629fc80450e3a1b626cc53f8105201631ec5e98bd118ee438605f8f1b21bf29dc79950dd94fe226480450db8aa60d4486ccc7b18ed)) (q (ReplayFast.packedGroup 6 0x2af42dc8c7b1aba37146758cc321e6165c8c051c396b233a45d483dd1a2a352c5978b2b1a9223045249136a37346e4694517d874645f489251c79a2a352c8a98a4719d22ea41ee8b31165644dc8e38a72a37b43246b38ce917520f746808d151a9608946ee8b87237a470c7e98dd703e2381c2dc8d5d19d63f74879913518be44c46dd919302ee3ff450b8e59238246f46b38ce917520f7468091c31fa607c46ee91311b7616e46ae8ceb21e605dc7fe80091baa464c178816f226a375c8648d151a962cfc59e91b1164a29247788ba3051a343434d8f11239e29cc5de8f1b18c2409c6198c74a3832ddc8d88b251492470403384cb18be359c6ae8ceb21e6432468a8d4b0702362c6748ba91c72338459f8bbd1e3631841418ee91b4631fc2458b1518f6409c7eb8bdd182e303c6198cf7204217943308ec9237639fa8e0ca730dee082467b8f4b176a461a8ddcbe3197544c689a8c5f1ace33a45d483dd1a02470c7e981f10b7235746758fdd1bae432468a8d4b136608946c58b8714fe450467b86f705f229cc7a58bbd210144d68de8d6719d22ea41ee8d0123863f4c0f885b91aba33ac8798dd7219234546a58ddd226a46f46b38ce917520f7468091c31fa607c42dc8d5d19d643cc7ee8dd7219234546a58ddd170e2cc45959131219246f46b38ce917520f7468091c31fa607c468a8d4b1bba2ef48dd90c9237a359c6748ba907ba34048e18fd303e216e46ae8ceb21e6191468a8d4b1366362c53f914119ee47045248ed9191e132c75784af18f62f9473251bb9b76464c8d884cb149246ec754513194e644c47a58bb52392359c68a8d4b1366362c71c8ce114fe45045f38cf71cca400481c8c7b189646ac65d51c99b76464c8d884a3149246ec677513596ee2a0c89a8d671a2a352c4d98d8b21222f9480551359b76464c8d884cb14923abc75484af18c23c4478d887b226946ee6308f1aa38746f48648d671a2a352c6748ba907ba362c5c3915323862ddc8dd91c92396464c8d88b252332359c68a86f7239e33dc63f86bd21b946665398ef903e216e46ae8ceb1fba46645418ab71ace33a45d483dd1a2a352c17c908719ee1d1c5538355233546668cc8f4aa393359c68a8d4b1b16470c5bb91bb156e454c52391bd188243246748ba907ba2e1c8e49193094601042658eaf1d52318487f8f1b17ae2f047348c611ace34546a58b31165621ec75b8c7f186e3ccc35e8cf69cd329cc7f98ef903e216e46ae8ceb1fba43cc7a58645024a309c7348c79064234d28e8ce3119ed46ee54189b3237642446ffcda32012041463d51c39ace34546a59153237a295452990c901ae33a45d483dd2386317c6ff8d671a2a352c8a990c9136633a45d483dd1b162e1c53f91bb2282368c67b8c7b0dee0be47328a7317ce3be48208f4a9bff472c8c991b105e237fc5928ef117461eb414682bb18ce3ff478880091baa3b5c34d91cf14e62eb469a81dd1cf239f429591d0a38743248de8d671a2a352c8a98a4719d22ea41ee8b87238643245238d671a2a352c4d98d8b14fe46ec8a08da318fe33dc63d8b57186639945e88f1b18c233f28e1d1c9232646c426582f1164a3abc7548ef12386318414690ff1e223d2c43d8ddea3a323a410c51cf8066473661d9026a397317c8648d6719d22ea41ee8d151a9608946ee8b87214236ec67581f11fba3be453986f7041233dc7a58bef176a3a22820c1f120823f726efcfdd14e633ac77c8ddf1ab947266b38d151a96454c8648ce917520f746ee8b8716622cac8508a331b7633ac0f88fdd21e63be453991311e9643fc63091c79d52346c67751319ace34546a5814519d238e45988b2b180e44ce89984a309963adc7578c3b095e3c42899cce119e2382c811ce3f197533f67548d1311b546f68648d6719d22ea41ee8d011a2a352c3848ddd165a2cbc8de8fd31bae07c42dc90cf1aba43348df8ceb15023f748798cfd1ace33a45d483dd1a0246f47e981f10b7235746758fdd219e43345408a3f1a2a352c3848dd721923774811918f1b76464c6ff8d630fba3b12811cd6719d22ea41ee8d01237a3f4c0f885b91aba33ac87990cf219a2a0451f8d151a961c248df8dd7219237748118d6719d22ea41ee8d01237a3f4c0f885b91aba33ac7ee90cf219a2a0451f8d151a961c248df8dd7219226cc0a28d8b228244cc67b91c114e638c44568d191cda44948988fd4a04736ec8c9817702fa132c7fe91311d5e00247ea91c3218d33f65bb809f1ac604942ec8ee302fa32541f28eaf231e464c6dd518fa192359c68a8d4b1366362c8a0918f226547066a58bbd1e3631841418ea918fe413646d8b571866344a8deca512192359c6748ba907ba340468a8d4b0e12445c8a991bd209a46f48648d67238233f48e08c5f1ace34546a59153219233a45d483dd044a445c50090cf0b7207c477c8a730dee082467b8f4d176a2fbc7444cfda19a2a0467e9023232637fa67ecd151a96454c6748ba907ba34043848ddd146636ec86781f1219a444477c826119fa29ca826cb77238a3bdc8678fd90b7228cc0bb81f123263ff477c904d08a2128c0b7800914e633e41e88b2d167e2cac59e90c71d2e38c476951c5a19a05fc8df50239a2a352c8a9870919d22ea41ee90cd2222042c1308d63175a0f4469a4dff85e205f46b38ce90c06) (ReplayFast.packedGroup 6 0x38b463391c695b747146b38d151a9643945da8bd117ae265c87e908716ee37fc1c0894d1b162b6c8e28d671a2a352c8728bb517a22f048a9899721fa421c5bb8dff18ca33a45738ae5237230a471a8b9d00121b641bb8d3f1baa3cf47a08d2f0c8a470c8e28c651ace34546a5894d1b162cc45958c371d763adc7fa8c5f16c245da8e1cd7d1da23e0476c8b251b392b6e67b91bd1b4631fc63d8b57123e2b646d686330f3a2b6c74a8c672386464c71651c385e22e8a63ecc3b18fa189c7d29024a31f160c74b4e2d9ace33a45d483dd1a0237745c38dbb214207c46758ef919f23f746b18f4b064238b2768cb57207f30cc81951b99ace34546a5814519d22ea41ee8ddd170e36ec85081f119d63be47ee8a731e9630dc7188c2b026604547dc8e8d18ce471e53e9018a26f30a471a80091cda39aa588ce311af945a67188a72a39721e47eb517795b231ea87ed1c51ace34546c58d4b14fe434488f9183020a2f4c63d8da30cc643f26ffcd67238a33a45d483dd1a2a352c88b8a0121ca265c8a98bc117a22ed48c18dff219e3d342dc8a33184e07c477c8a7322ee472a6ffd1c51ace34546a587091bfe46fa8bbccc71c69472e8e28d6719d22ea41ee8d011a2a352c4a68d8b16622cac7188cf7237a368c63f8c7b18763adc62f88c915b2109c67c4dff922a43328c1d1c51ace34546a589b314fe434480550879ace34546a588671b16177c8b58a83156e2754739511fa38a359c68a8d4b1366434480450dd9fb23bda8dec663157627c48c0cbf51e6547168e28d6723022ddc8de90c91a2a352c4d98d8b1bba2e1c86e8afd2362447c86e91bd15fa46c46b3918116ee2a0c68a8d4b1366362c8438ceb214242448c18dfea10f437486491bd210e2bf48d88d6723022ddc54191c518be33a468a8d4b044a2e1c7ee90f30c8a31cc64e8ed918fe29ec3708dd523063e048e5805d095e2fec1418f071e66310c35e8cf705f237ec7a5511f9df207c42dc8dbb1aba447c8bb8ceb19ee3f7417c8f4aa1bb471462f8d6723022ddc8648d151a96089438490dd1ace43248de918116ee421c8b48ceb1a2a352c4d98d8b165e2cac5888d67219246f48c08b77210e45a46758e071506471462f8a5514a633a45d483dd1a2a352c112911714022cbc5958ab5230642848c982791a9231842a5913714e628fc5218bfb219a086479986bd19ee208417c8fd71e9a1b5c6fd4b1198fe11dc5af8d4904f21d848c98d13214230cc8bb8cf6a1bb3be40f885b9219e357486691bf19d60d147ee8d3509761fb48c38cf6a307359c8c08b77156a47148648d151a9626cc6748ba907ba362c8bb909119ee402c37b8bd314e60a0c79951699a2a352c3848ce917520f745968b2f16563f748798ef7219a46fc51f809f226e358c6a481250bb244ba843d1c51ace46045bb91bd219233a45d483dd1a2a362c6a58b87165e2cac8a9908722d2472c8c18cf718521bdc17c8e3514e6002477c8fa503e2327c2dc8c7f1aba44248b0cceb22c1460e6b38d151b16460c86e51c5a19246f48e28afd1ace46045bb8d151a9626cc6c58ce915ce2cfc5728b3d162243248de91c51ace46045bb8d151b16352c6ee8b87238e3be40f885b91aba33ac7ee90f322d236ec6398c7f157a442463d8f4b095e46e2588d17508ee46c463f8abd18f645f48798f031e0a2c446758dd51f5e3ee426590a117323abc8bb903f06422db467b8ed11b9945f632284af1db23abc8dacc8f099545a65238a8313664244805900917a2041478d916918f547166b3918116ee46f48648d151a961c246748ba907ba362c6ee91c5236a47146b3918116ee46f452890c919d22ea41ee8d151b16352c88b917518c244dc2a5847714ee28fc5398c7f219a2af45fd8ef718f63ccc7ee8fd9095e42446758eaf22fa42828dacef903e216e48678d5d219a46fc6758a3f013e43cc8ba8c610a9611dc78d8c7f17ae2ef455a8f33175a42440928dbb22fa3aba8e3cd67237a471c864517da326132a8bacb2f165645d46a451c59ace46045bb91bd219234546a58709238a433c2dc81f1238e3be28c0d181237a43246b38ce91bba2cbc595917d236a463c8be918118be46f48648b591ace34546a583811366362c6748ba91c7233845738ae51c0e470c13c876119363e0c588919319ea1c146e28ef1174631ec5b387ad1112319c23b8ee91a26122c58a8bdd182e303c6198fd71cc233dc8a08661146646ec740518f9df207c42dc90cf1aba43346758a811fba463c6dd919304f20bc46a48dc7232945f68c091bd219246d48434df995fa37e48968ee8a10f359c68a8d4b22a646f4864870919d22ea41ee8b87210e317c8648d6719d22ea41ee8d011a2a352c1128709222e280437b820907a233dc8c38fdd19d635742dc81f119f245ec7a68bb517de3a22843ca731df207c42dc90cf1aba46fc8bd8ceb039e421c7ee90ff1e9545ee8668261237d461e5c38f4b176a461a8a0ca7f228146068de90c916b2359c68a8d4b1bba2e1c8c091c71df207c42dc8d5d19d63f7487991b522f63be40f885b9219e43346b38d151a9626cc0a287091b162a2c888914104c233dc8be8d34a2f736ec8c9917b09963d2c7548c6121fd46068de90c91ace34546c58b2f165646046b38ce90ec2326c67a87051b8a462a8c0cd49238611dc77c8c7f03e2)))) (q (q (q (ReplayFast.packedGroup 6 0x3f740048dd517320c848cf8f4a9bbb37fc89090df238a359c6748ba907ba340468a8d4b170e3f4c6eb81f10b7244ec6ae8c2919d638d47ee80091ad637546618e6d1bba375c6808e6b1ac612647ea83a3234137765bb864709fa358c7ea809d1db23b5c5928a4906423d2c8e68ddc99e72bf46b38ce9165a2cbc04e8c9d1db22d7c3708c8f1e223254868c8571dc937765da8f1aa3432e8c7768b252341448686f8dff238a359c68a8d4b129a33a45d483dd1b16445c5968b2f165644846ee8cf71be6464c13c817d094643446a48c6119e637fc8908d67238a437c68a8ddd19ee464c13c8b2f165605f48688d4918c20bc46c58df31a9625346748ba907ba2d648c18dc71de2292478886030c4e2eb46b18a730a2e222c7414bad9df207c42dc90cf219a25ec78d8bbd175933ce5bb86b30c8e433477b90cf14a216e47ec81f11df233cc6b18e830bb2318c77150d199d22ea41ee8d01165a2cbc7e98dd703e216e46ae90cf19d6433487986b312f62ddc6b1917f8c0645fa8c1cb2f16562d644608c5784f21d846b58cf522d73ff43d68ef09bbb37fc89090df238a359c68a8d4b129a33a45d483dd1b162cb45738ae5165e2cac6148e3500121b646b58fa5198639b46ee8d4918c23d047198b7722d61acc32390cd219e16e40f88ef91c0e358c2ec8ee51dc6215c63182eb1e223a0c7eb8627123229ca6eecce917520f746808fd31bae07c42dc8d5d19d63f7477b90cd105a1acc4bd8fd516ee358c1d18ddc9c672d647788ba30c060e8c8a581f10b72433c866882d12f638ca8a5cd0122963be26eec6031dd9448686f91c51ace34546c591211bba07c462b8ceb21422f948c14c579ace33a45d483dd1a0237fc7e98ef921be471468a8d4b0e123f7477b90cd147e2a044bd8d6318ae3b12890cb7722d61acc8668ef7219e3f748908a329bbb47146b38d151a9626cc6c58ddd1b7643448868d671a2a352c6ee85b91b76433c87c90cc99ff2cb45958b5919fd437e6ff91c51ace34546a58d8b21be2ddc8b58a831c5a447c820911f2326359c86f8b771506471468a8d8b22d6352c4a68c2915b6317c7378c6118fa368c55a8aa695b72a0c6b38d151b1645ac56d8da3156a2a9a820ccf7212e359c6748ba907ba44dc57e91b0a26f34045c38fd3208244da63eca831ace34546a588671b1633a463d8f1107ae30cc7398a7b204d447e6ff8e2d1ace437c5bb911f238a34546c5916b19d22ea41ee8d01170e44ec85081f119d63be47e98fdd21e62bf43228c7d23962bf46758fdd1df22a0c6b38ce917520f746808b8718be44a46b38d151b1645ac6748ba907ba2a9c2a8918f14f62ad45398d3f18fe30dc5ce512999f2370c190919f1e95472e67b808d0c6633cc7a58cf9115a0c848e54c7d95fa47146b38d151a9625346748ba907ba39bc17a80bf14e631fc5af8c7ca397375476a4b9d8c4e40a2719cd631a6944de04691371e960cec8c0cc931a5144be8978d489c5b37fc6b390df16ee447c54191c51a2a362c8b58ce917520f746808d4b1c5a16e40f88fd31466464c25191811bfe38b46b390df16ee447c519919302fa33a45d483dd1a0216e40f88fd31df2471468a8d8b22d6352c4a68ae715ca30a471a86d91e8238cc7888adb18662d7c62f902718c239ba8c0ccf7212e33ce77c8d4b1662317c319888b14e633cc630862718fe2ad48c04e33950634546a5886719d22ea41ee8da31bca31a437d8d63131a17647194adb800a359c68a8d4b10ce362c6748c7b1e220f5c6198a7118ce3a3288fca83238a359c68a8d4b10ce362c88f8105030e31ec6f28da2a1bf37fc8e28d6719d22ea41ee8d011a2a352c4a68d8b170e437c72e8fd31bae07c42dc8d5d19d63f7489d919321e611440be84a30c8a05dc7fe86d9142e0ddc5d08adb1ace33a45d483dd1a023f4c0f885b91aba33ac7ee8dd71c0e471468a8d4b129a362c5ce91cb1bae34045968b2b18be463c8948fd4a3972b647438c7b18c60a3471991cb19b12b6e67b913715b602fc8e68b5718fd44de6eb8d01011a18cc4458f4b1faa29cc61383211b19463e5c3896b0aa245a47a54df393e2247c6f9513b9bba36ec5f291829cbb2d6472e8c9d0ec20aec89d50df9bfe47146b38ce917520f746808d151a9625343848d8b222e280486f919308a2128c39a8e2d0b7207c477c8fd31c0e2d6452891bf1dee3f648c7911714a23bdc7ec81771ffa1b6477c91c51ace33a45d483dd1a0234546a5894d1b162cb45958b9d226e317c8e39117140225ac2a891b8a38f44a467c518f99ee473456d8c5f103e023435d8dad1e9a3f5c631831b1749473663082f5017e29cc8e68c7e973b318405f8ed118fd44de6148b5915b2367463d51cb9142472c6b151b9a2d23d32716cd671a2a352c38490cf237d2b6e56c8e6f18f627c46d150dfa38a359c68a8d4b13661c246c591bf219e28cc53f90d1223e44348c1810517a62f4463d8f1b21be368a87ecc611b5937fe8e28d671a2a352c6c5908716ee37fc87e90e522a62f5c5e08bd1176a2b6c21385631c5a359c6748ba907ba2cb459591b9226e30a46b18bad173a34d469683a3231d38b667b91bd1b4631fc63d8b57123e38b45ab8d671a2a352c1c08ce917520f745988b2b232605f425182f11cd62e8c5d68c6718763af462f8eb69c5b359c68a8d4b028a) (ReplayFast.packedGroup 6 0x2ef48625159a38a3c1c88a8b59147e295c5858b7f1c0e3be40f885b921e229fc71c8ce1165e2cac4d9913d1a9209e432f876119363e0c67a87051b8a3bc4774909f0f5a222458a8d13182e303c7308cbb17ca40e280bd1c514ae3e648958ceb1fba2c2c85f904f1a8e3c1c88a90f1170e191457e8e5d202e3c1c8e291151cba3e648788d8b22b2352c11291c51e0e445457e864514ae44ac6758fdd161643c485f904f170e31cc64e8ed918fe2c7c5908b230dc2075c0108d7519ee12bc02e913322f945668ac9052a02f345469190531a5603e40eb883718e6089482281791db212bc02e917d0dc244ce7bf8c5f05f2310c6fd8f4aa24b47147cc8b0b199e295c8788a7f17e2444486686a50e06276c51f8f8f224a47145f290f0a24b39948008d7b02262b2c5668e1717aa3d727ccca5114ae42fc8278d47238a43c453f8bf1222e43cc7ec8ceb1dee44e4889905313663e648668a3f224a4714783911521e242fc8278d4721e633ac889911714a23f6477b8f99165e2cac52b90cd147e44f46a48c9b0e0a1d8467a865f1ef22eb489991751dd2348c2458b591b8a424c80b5125a016402487c8bcf020a044c7928ad322d93e6685f904f1a8e33ac88989b3238a43c453f8f99238a2eb452b90bf209e351c783911521e244cc72e8d229f332f948054dad9cba2b8a8c2ccc32309469e5998b351dd1445633783dd1a023f4c6a09114985b1f7437d8c2c9e0f471487890bf209e351c78391a709fe40ec88990d319d643cc4cb8b0b1b5a109c6798a4719d63f7485f904f1a8e47145c38b31165629fc82e830709923e647e48f5d17ae2f045de8bb51f2643147a58c77187623248928c8d1d6d36b64cb90bf209e351c8898ceb1fba434c81d84ff20ba2c2c4cb8a47238a2e1c5988b2b09923e3c7cc8f5d0c822f5c5e08bbd176a36b473790c51e96318c16d8c5f1c9e0c6c7c98ba518ee18dc61d8c8b1d6d38b6682809aa21b44448668a8b1e2941765238a7f201640245e98bd1020a341478e8d7b1f272aec79a4f158e06276c7c78f151eb9388672f8e21174544865208c8894b7296c8954f07a17e413c6a391c521e22cb45978f072242352c8898d1519d6414c7ee90f31dee291c5858f93217e413c6a391211a963454829911319d643cc8e290f120ba471487891211a9634548298b87217e413c6a3911319d643cc8868a7f1616291c7ee8ef71e0e43348bd810b19e6430c7f98125039e28445f28e2d14aa294c5da8f231d8a3f1c88e4e2d9e961fb475785971a32449446e81411c221fe47164f939a462adc546889f02fe1d1c69590c3219a33cc4bb81251dc605f46478ceb1fba2fc45c38ed706423d2c8ae8a6b060e29e47e481e320f93c565e8900aa34f26cc0a291c5234e43c27f9c125165a2cbc2ec8ee30e8a244c64a8f3d19ea0f946538eaf1dd20f447f94f07a38a43c47838f15148e42fc8278d471a562a3455b8f93226e0c1c7e589d51ce544de5238d2b09fe2a3489b900917a2041478f8d4d0bfa2d8463b4f939a562a345f88f8f1f2244dc8048e73179e22ac7c94dc197ce400278ad1c51e2a43c264fc54b193d3c564d98145234d3e165858f84993f2c2c5988b2f165633bc6df88ad1a7e12bc7d28c9f1e2544ce0eb883722d93c1e85f904f1a8e471487891211a96444c68a8d2319d6414c87990bf209e351c8898ceb1fba3bdc886911120bb29fc5858a47222633ac7ee84ff238a2e1c82e90bf209e40ec8e28b0b16fe381c77c81f10b72291c71c8f07060e13247e49133223e4312783c64514fe13fc6708be52016400473290391896353465d8b61095e0a344088c771e0e3b1c0108cc309963c546dc8eed02863aba82ecf4b176a41742648f5d18c217f43b68c77218a30ec5ab90330e0a3aa462f8ac2a0bb2f9c5da8a7f217e413c81d91c516162dfc7038ef903e216e452384ff1c7233848ae90011cca40e46258d4d19762d84257828d18ee17f40108f5d1b721d44086905d18be370288fc76d177a3d72886d0bf209e40ec523870314fe276c7c786a517e22f948008e65022635ec2fe8abb221a3d72716cb0b148e42fc827903b09fe351c8e2900b1cca35346bd84af0bfa00847ae8db9177a0be4862854b1b7d44365ea8f929f0b295c7c251b395fa2cbc595864519423b6437081c32366427a8d8cb2d165646c25d6cb9f22c544868e290f1028a4482899cb0b1c722cc45958c07041244ca667d0cf14ae333a8cfcfdd1dee46fa888d0cd1516444289ecb3316fe44f2695c4ff03ae20dc69551159bae295c88a51cd9366402c8048bd317d204147999044a12f0f446df513789fe2a348058e6503ae34aa6f9c1d7106e35ea8d8c7ed1d3944ee3bc8ef099e7295c6684ddd950a2f947325121950a2f9466650df84b637826ffcc3b14e542f631390bca38b47146b38ce917520f746ff90df2242377457e8e5d19e62ddc3238d631df207c48d8913a9bbb359c68a8d8b238a377467b8df31bfe44846748ba907ba34046a58fd303e244ec89b90971ace33a45d483dd1a0237fc7e981f1238a448468a8ddd19ee44ec89b8dd71b1637cc86f8d4b129a464c8d8817d164a47347358e830a2e358a84bcb771506425a6eecdff2242437c8e28d6719d22ea41ee8b871bba2bf472e8b770c8e13f46798d631df234d40f885b9227635746148ceb1c6a)) (q (ReplayFast.packedGroup 6 0x352c8e28a57147e44f2868cb2d165e17648684caba2162c2c78391c5170e29040e7817f04c2042c67990c319562c2c85f904f1a8e3c1c5968b2f024a36b40928b0b212d36b66a58d2316b236b471a8ffd182e2c5c4138ee31b0e32548154caba0a6345489c8b771a9633ac5ac8fdd22a643fc8628f4b1a5232ac00486d9198644ec7a4502b88ee40aa719ca57225536b65ac80090db235ac66184cb1de23ba43bc84771e91425e8e28a57227a454c84b90c4a2172c2c78391c5165a2cbc88a817702fe042c7fe90c3001217647368ee51dc6180c0928b7720a534fe8e28b0b199e43348898ceb147e3f7427f8b31165634fc4ed805b163e447c7de90c5230e33bc64587051d5134fe8898ceb233d41167488cbaa30f317c37b8209230e36e25c1d1c521f22c2c66790cd0e122a048cf8ceb14b62974804cc89147a08642b98b9aa29b47145858ccf219a29043848a871911297652e912aa2f7473c84f510da38a43e45858ccf219a44545408a41191143e685f904f1a8e43e4886917b238a43a48668f07222e42fc8278b87165e2cac1128c5714ae43cc6759139175a414c691817f068a33cc51f8a58a1f3444c67590f294b344f46a4917504f2317c3f68d6b21d638d45da8bdb1d11459687490cd148245c262bd1c521d243347839117170e320c62b8709238a43a486690f319d644e4829916514b2471487490cd021643e45998b351a823ba477c85971cda453287ccceb238a29645bf8e071df207c42dc8d5ca2cb460c540811d14923b1262bcfd91a4233ac89c905314ae28fc89e8c57039e098487f8cf31e96309c3f68d5e98af2d647838b2f1656315c6a45183a3063c1a886d0bf209e351c8798ceb22261c2486e517ba38a43a48668b87190644545208fcb20a6345489c8d4b19d61c248b88d209f9742fc8278d471f961c248e291150cde0f7488b8b87190629448a98fd91a423bdc8bd8cf3221a2ccc59a8d4122ca3be2886cceb14ae47145bf8e071df207c42dc8d5c9f97444c67590f295c71c246a550e9a22e43a477b51119a3200228b2d09714e5405e38490dc979f2f3c5e68f24a1bb445c52890dd237d3c1e8e28f07222a42fc8278b2d165e405c8b28ceb21e62c2c888864515fa2b8c4d98d4b1f96327476c8b5f16b21b8450e8f491a46325432390d121853f2e57183071f9626cc6a584ff238a3c1c88a911115fa459467590f30c8a2c2c80b90bf209e351c8788a7f165a2cbc64e8ed916be2d643708c771a4632546f28c690df63b948614ae3a38a2b8c8788a7f17ca402a888d1c522ca33ac8798b0b1fba3bdc80b90bf209e3c1c88a8b2d165e433488886b312f6430c2ec910d22ca33ac7ee8ef7219a2b8c8798b0b202e42fc8278d47238a3c1c88a90f114fe2e1c5978b2b136643e48ae90091706318405f82f51e9604148228d49218a34fc05a510d9a96348c5ac86031dca244c67a8ef09a7f34fc7185111a2ca33ac7ee8ef7219a28fc571901714ae47148788a7f222244343528703017e3e3c8858d7a95c7459467590f316163f7477b9017217e413c6a391c51e0e4454878866f07ba2cb45978ae306a2154c24690d31b5a411438490cd222238cc4bd8203218632548bf5165a02e295c85f904f1a8e47148788a7f222645944d9900b20122f4c5e8810521c245b280bd1c521e229fc80b915b202e47147cc8b0b199e42fc8278d471e0e44548788a7f165a2cbc5958f1523663c5480b91c51f322c2c85f904f1a8e3c1c88a8b2d165e2cac51f8b2309fe352c79a8f99238a295c8958b0b202e2c8c27f8a3f19d63f7485f904f1a8e3c1c88a90f114fe2e1c5978b2b16b22f94805813b09922c7c6a491750ec2326c62f8cf50e0a2b0c6e28ef11dd23d2c6a68c6918c615dc17c81051bc6393c3308db89e6b348c04f90c3024a1764771874519363524630854b08ee431463b8bbd17f62ad46828f34a36743343228afd236632746508ed914f61b8450e8c951f02326c2578d491dc631842a590c3218a440469187c719e6449482891cd201613fc5f48db8a2b7414c68a8d4b13662f948055125897645f2591ca3f238a43c453f87091366402448e8ec49e2b405c7cc8b0b14ae4714783911521e229fc85f904f165a2cbc5958f150c8a2bf48d98c9d19423b6453d86e1143a32547c08c9b158e12bc6a48ee318c2152c86190c52202348c37d8e730c5e25a45918d7a9e2b405c8e28f991616333c52b90f114fe2fc48669111147e1a9438189db1e2a3e3c805912520112c8e5fd8f5ea203352c8808c7ea24b2f3c08281131c2e2b4c6bd5017a38a3e645858ccf14ae42fc8278d471e0e44548789017219a449451f8b23202e44948e28f991616333c8668a3f14ae2dfc78390f11a96456c6c58d4b14ae4714783911521e22cbc595913d1a92197c3b08c9b0e0a3ba4257909f18f62d7c8af8d12a2b7456c8294b239a2a414c5918a3f14ae47145858b7f1c0e3be40f885b9225633ac7ee90bf209e351c783911521e238e46708b87165e2cac8ac84ff17ca33642648b1f1a9245d43b08c5f19ea37145618d4d1e9606245904cd989fe29fc73290392002353465d8c4b16c212bc6e2828d18ee080c66c8021021a36e2591cd231a560d1407c81d7106e44f46799045097645d2590c2f91b712b0e51f91c521e229fc5614b1fa38a31842a58f5d18e7) (ReplayFast.packedGroup 6 0x2c94257917aa3a3458c58591c522a643146298f0721f242fc8278b3f167a19146fe80090db237546618faf19163b647188b2518ea47445d18d22973713fc6f28a7118ee141c5b08d4ca307309c6fe8d951b193e460a28f909b13352c0a291631616471452b8b7f1c0e3be40f885b916ae467c6b590269b27265c783916321f22bf46fe86d91e7a322c5248c65161642fc8278d47238a36e471890c51afa25142a88bbd1da23c8c63b8d931b1147468b18b0b238a352c0a2915321ba47448625163a1f242fc8278d47238a445c5c3916321e633ac8898bad028a219c8c18d2315062e6c6798eb7238a445457e90bd1e0d3ade75b90eaa17b309c19090bca307471488a8afd23053ade5f58ccca17b2e646ea90bc97373c1c88b8b8713762e6c85e8c271f2243aa85ec0091b6e3c1a5cdca83238a445457e8b2f165637547d28e6d1db223046fb809d14f641a43e38cd6a1fb33c46c64ca39a520c846515163a17e413c6a39163222633ac8794c2d8cc62fd44f88f5ea2c7458c0a28a5314aa43945e88bbb043229f40cb900495b329f42b78e049f232fac5448431200d437e61090dea33f3c1c8b98e38a2c747148798ceb2272458c8294c7397d64012893ca89014e401a6fbcb2d165e31a437d9069013a3b928b1d0f3028a3c1c5738ae5199e1b646b584cb234e3d02667cceb1ffa096c71f8ba6a20b2e1c19090e71e9543765f68753200d43e68e290e91e0e42fc82790f921ba4334359897b20d244140bb85d9199e348c5cf916319d63f746fb8d4aa20b43e486e91c521d243346328a5721e6441467581f10b7235726fbca3f1616471435990bf209e245488a897b20d23c1c0bb85d9199e348c5cf8b7f1c0e37dc00483771f4a39b489390d118c2427c6398f1a9bef089451f8f0702ee2e1c6fe8de11e962f6c5da8e89015e3c6a667cf07165a2cbc3018ee502fa35ac7fe50e99dee43a47ee8a57225633aa86ed0f9217e413c6a391c5165a2cbc86e8b0b199e43346fb919f0e121a9438189db00b63e5427f8d4b2076444c7b58f911f7a026c5bf8ceb1c0e3f7452a8d8515b242fc8278d47147e2c2c8e2903b16fe381c88a8c2d00123e9466191271b8e31846c38c731eb930b678381771ff92b66691917115b200247d28e6d185a41a42ec8ee3224e318c87e4ad99e0e05dc5c38dfd1bc23d2c5ed8c29176a2b64744519fa38a43745858ccf219a2a048cf8c89238a33ac52d8a5d147a08642b98b9a985b3db454086fb185a37943ce8d7a95b302346dc4c738c4e31ca6fbd1c521ba2c2c66790cd21f242fc8278d471e0e2e1c5208df70e121a944ed8f9509fe40ec889809b19d63f744cb911f1eba43145eb8bc1176a3d2c56c90bd094635ac6fe4df7a1ba47145858ccf219a29045438df6a17b38c485e8db918ee27c47c94ad998ca42fc8278d471e0e2cc45958dfd0db2322c79e8e311b722b6462f8cef1d6e2da47fa4ad995b239bc4f88d7a99572ecc7904df79912433286ed0bf209e43746a35111a2223a5a8b8c507073e35ea834c66f07ba41a286ed0f319d6444c38490dca02f141c1eb8e72a2e745cc67050f99e0e47145c390f9202e45c45858ccf219a37dc8e291711616333c86690171e0e32ac0bb8ffd238a44545978b2b00121b647d28cc31cda430c6a44df7a0a6345489c8d4b19d608947ee8a3f195605dc6fb91c5222a34546a58b0b165e2cac00483771f4a330c6a48c611e362f5c5de90c50c4e427c63f8dc71e662ad45bb4df79bfa37847a58bdb176a37dc7445171a38a45c4829913919d643ca8b8d0bf209e351c8b88fcb238a43a48669017217e413c62b8a5918ae471487490cd202e42fc827817f22ca348c5d68ceaa2cb1c245c38c8322ca348252cd0f319d62eb4691834519e6471452b8f07044a445c5c38b2f165628fc52c5171a22633ac8794c579f96315c80b4fcba38a43a48668b87190644545208fcb20a6345489c8ceb1a422b8c8b850179e0e47145978b2b202e2c2c66790cd224234fc0bb90090e12276c6a58d1520a628fc58f8d49170609e2804d017238a2c2c66790cd233e33ac52d8a5d1502402269fd121202e42fc8278d471a7e453480b4d3f9a96345469f9052a243471480b8b0b199e433487c90bf209e351c783911502ee29048908d4b22263454675919f0e06276c02d911f1f7a4314829911319d63f7427f8f0716622cac8c3910b18c221ec7ae8c7717ae2aec65c510b99de128c5c1cd6b1ff944868e28b0b199e433488a8a810e12448280bd0bf209e351c80b911319d643ca87ccf07238a2e1c5978b2b21f22c2c66790cd1706442c65581771ffa002436c8fa5198639b46458d4918c2430c8298d152272352c6758fdd147e3c6c5de8bb5218a3d2c3138e311e9231fc67b8dc721492e0e8e290f91616333c86690bf209e351c7838b2f16562e0c6a58d1520a628fc8868d3f237e05dc4ed8ffd163e00247d28d48a21b43e458591c5217e413c5c1903b16fe381c77c81f10b72333c8668b871a8e444c6758a3f151e3f746a58d1520a613fc7838e3919c22cc45959115221a2a040bb86a513b6016c7fe8f651f7a1b6450b8c8b1742447c862918719de318443d8f5d18ee2f545e08bc917a22ed455d8eb71e96385c60b8ead1c16078c0898c432089430e58591c5217e413c23b8f491b8e4344861809f1a46))) (q (q (ReplayFast.packedGroup 6 0x41f28b2ca8120fe24740528ec5211a2966708805a9e6706246a650c397be40e25b4c3491cc137665408d4116fe32047238b85147a36840928d7f0fba0b4c5c986a51ed63db46c28dd89be32dec7cb84ce9d3f051478b9007189e319c74f507f947a2f945409001060e3f246f8907e992f325c7784fc79782301c78b83791c993fd65df8ff49bb32dfc63181250aee35fc72787dd05a608d46ec517b9a86447c6568ce118ae350c6568ce123a22bf43228d4114ae2dfc7288a55196a32048bd8d43195a338454791d115fa19146a08a5716fe3b6458a8a1d001e37bc5358a7d17ca2e8470e89dd1c3e2eec52187ed04123344726837917663d6c7e38307028241f480381e3014a10c43298f2716d2400a8bdcfdb190641bc7238b851776290c26e87251d6e3b543708a1d0386326c6498cf51bfa37bc5f2917b218645ec32287251daa003c5d08eb709ba290c5dd8a5716fe3ccc1838fc9176638fc1bc8b971c9a308c603903c9e672f9453e8a4317764004801824517ca29f462f8a5716fe3fd47268c0702ce31c47278c23172e24c471f88dd1f1a3d9c7b78df300aa19e45d8814f0ade066473e8c5d1ee6230c1f650c399a22ebc86189b3060e3e3c7e48f33048a0bd478f4f339a962bf43228ed5038633d450e8c9b1e661b82861cbe514fa400480182451ca235a47bb8d171996051446e8d4b1a2a17248618f7b11122a647298df316ba3bc46914c579fb62e527e5cd4b053e35bc5fc8cf69e6735a47bb8a7d1a2e34548618f7b188e22247028c67006e3bb469150c38b92046407e8c55153223045ae8e529cdf0b8c7bd517b8c8a1c9476a86e11b1e137462583ab172e308c1a4917b20792da65658fea9feb0de47ad8141199942f65ac8ba2a33f40043759002a0df41bc6594eb78e4a387c5d58ed49b13350c5c5511f9a86295470d8c83195a33847ed4e1ba0de386a8e8c66f07ba34046eb8fd31c0e350452b8b7e9663010460e8c071afa409a8bcc2d31725445e6b38d15165a2cac7c88e96a17f42fc8e2911714a23f6477b91818c5a433285fd1c5170e320c85f90e9219a460485f90e922f243328c0d181238a1e8c82991191c0e3be40f885b91aba33ac87951819a4233ac89c872920a5418e0059062a2f3471488b8b8715ce2b948bc91c5222e2e1c5738ae508fa43c48758d290db235ac26591a71e8145e67ec8f4b081243c469486d91ad6132c8d38f40a17f42fc8e28b87190645e46b38ce9222e2e1c5738ae521d64604782517994a234846758409214142fe88b90cd1dee29447ec4f078fba2e4a7c8cd4b028a319c1d190071b272fb467b4e3d928a154473c4f85957240ba8b4d16919ed43e617a8f1aa2c7132c77451c5a38a458c719916321f219148e28f851c7a364c55b8b87165a2cbc6758fdd1e962a3c5238f911db22c945418beb1e0e0024736914909fe352c68a8037217e227c2ef906922f2414a783cf0722c605dc7fe514994d6051479281e320093e468b18b0b238a33ac52b8b7f1c0e3be40f885b9170e3e147ee8f4b176a3e446798e3d18d63c1c71c8ce1165a2cfc5958b3d001e070c6968f9d192632646148c211da632ec74b8c5f229224847c68e3e9f23458c8e28e331c7a2e1c7c28ceb1fba3d2c6c98f911a9634544dd84ff22c643e43228f0702ee1d1c5988d93148e38f43a38ab721f247143708c951bee4742598ced9164a3ff485fce3d15062e1c8b18f851fba3d2c5da8d93148e2adc58590f9217e413c6a391c516622cac00486d91ad639b46458df719ae25a488f8f5d218a31844cb85fd19de414c8e78c769f0b38f46c98ab722c63c1c87c91c50c8a37f458a8009149237547368ed71bee0c84679874723a32a0c5358431151e335c4b480891c2e38440f1901a962b19146fe8c871db138f68e291631b2638cc71e4d93a2c63c1c87c91c5222a05dc3228afd1db2070c6498ddaa1ff2bf40bb86451db2070c6498dda9c7b2e1c8b18ceb148e38f44cb8fdd14be42fc82790ff1a96348c6c98f4b176a3d740a087510e1e29f45f591491c7e401476f89ed032e292a6c9c4ff22c643e43228f07238a2cfc59e8dfd001237546618faf1db23b5c592832119e6364c63791aca1ff38f45c3916319d6265c7ee8b0b21f23c1c8e2915321fe43147a58a7d162a47446794e3d9c7a47147c291629c7b38f485f904f238a33ac7ee8a471b1233cc75b9163161647145c38ceb1c7a454c8628d8919e63f7478390f9162a467c7a54eb79a96345469190531e0e458c87c8b8714fa05dc3228ffd001235ac6ea8cc309963b6476b8b2506422e8c7a58c670d362ed469c8ea9028231847ae4b158642460a71ed1631e0e43e48e2911502ee191457e8ed90386324c7fe4d899b12352c68a90531e0e42fc8278d2322c6314c87c8d4715c205dc3228ffd001237546618fa71db23b5c5928ef1051a361c6008f0721f2458c0bb8ffd0012330c3228dd51db22c947788889051a2e8c6b584cb142e340c7cf8e5917423ebc59f8b3d184e38f463a8eaf186615dc58a8e3b1d5a35948bdcc0d1cc136265c38ceb1fba362453e91d09b133d2c8cfd16321fe31848848b0b238a454c862814521f219148b18b0b238a295c5bf8e071df207c42dc90f916622cac8cf8d1516ee31fc61d8d88a33f414c8cf80090db20ddc6b58dd51916132c76c8cef1dd2) (ReplayFast.packedGroup 6 0x259c0438dbb14fa2fac69f87c315fa2edc2e08e67143a070c64d8c931a92437c6278cbb1eb6050471f4d3f99a23fd45398d3f1c7e39040a28ebf1b0e28546a38fd71a2e35a41278b169a7f1f0c57e8cbb21be00246ea8ed8a08b19bc8e88d891df2381c8df8ad114ae2dfc6878b0f161a289c52883dd1a02341c2dc8d5d19d62c2c6908c8320de2e1459c8b33208a33445f58b391666290c57e8bb71c0e382474482251242179c3a88f8d176634fc62786dd14e641246738b5d187a07fc05a8fe518ce37ea85bcc8314ae29446ae8b7f19d62c2c6904dfb94fa401a824cb6316ca361c6a38d16a08b1f0c5218afd176e170473386e1143a326c8228d4916ba313c8248f5b1cde1d446218dfa9a1f2c3c5868a2714a20f746808d070b7235746758b0b1a42320c8378b8516722cdc59a8b331df2381c7048c5f1a1e0e6c3d7896b1fae29cc85b89671d2636ea85bc5b9176e42dc5878b0d144e29446ae8ceb16163484641906f170a1f0c5b28b63166a2ccc75290811c7e345c0a28d871a8d420658b8d68a16f36ec5f390b7210236b43a851a38f862bf476c8a1d19361b847bb8add067e468c7bf8b5f024a394a749c3dd1a02341c2dc87c316ca2d8c59a8b331c0e382462f839b0f5e2c5c7eb8a731ad23a9471f81451b0e422a58bcafd1aaa46d476c4ea3976e29f45f58e8912423e346664ea59712338459b8b35197632f41a48c211d4a3a8c36c8da49d472cdc5998c8b1e8e01d46774ea5916610bc2148ea51d823ed42094d0f98be1f0c57e8ef91c0e0f746808cf90b82399c6a986e1143a003c4198d0f193634b47eb857b0faa2d747518e9b169e4122568c66f07ba340468385b91aba362477c8e0714ae2dfc5138a5119d62c2c6908c8317aa386a841cb09024a152c8415013905a32247438f959f2a026a804c1ef0aee3dfa8d1c42107723dfc2578f48a12f2fac53e8145199946fe52b8b7f19622e226c4d1bf1b114206512896717ce2ed452890811dbe25543d7896b149636b43874dd1a0f63e343818a7d1ba144f638482251e2e32241d08e88a37f350c6568ce11fb6320c52a8cb520de46fc70d8c5719022e142108e4714862ed452b91d114fa2fac89e8d43195a33847ed8c8314aa32d483791bf1c3632045c28c5723a205dc7fe8afd084200246ea8ed8a27b37bc4b39039172e0ee41a4913d19a2425c69f8dad12d642044908f8d1f1e468a7acc1131c2d42de5da8a7f12ce2f9c5218bc3151e0eac86190b7060e13243fc8bb31eb23d7469f90091f7a404c16f81e31d122b444928891162e1cac26b8e92962f18947b0509794fa050426491a29b5b290c5e18a53151e3d647ae901315a240d47b0513d95fa170473386e1143a3ddc7378a59193631548228b5d1e8d411652188c10af632ae6278c61195539be4f48e6ea37f32047238bd5950218b45218bc3176a2a3c5f58bd51c7e05047c68f4f1eba3d6c38189211d8a448474487cf10c646fc70b4bd597d62a043168a43144a2ed4528910d1d8a1d3c80288dd1f1a3da449090a4a37f2a8c80a510d976a2944352805b1ed23ef4852507b94fa2fac83d50a59d123b7c4aa8a4a99733e344908e88a16f2f9c85b9000a21705148034d899b12315a5c1cb831da940e65f28a7d1c7e383c81c514d95fa2e645c1cdd5184e00246f0500f98ee00846dc4e5398aa15ea7dfcb5d0c322dd27f5caa315a60bd435990151f7e3faa890ca3f15023b1464487cf105a40265dd8bc3151e3d647ae8d3f1c2e3aee569901298af29446a18c56960b145401b901a9f8f313c6a44ae38d0a2da279dcbbf1a7d3766613825b0d0a3784780cd9518e140c65e3903094b3046412f8f7aa0ab320c82a8fda98af32c46cc517b86f23c5a6c4cd891a8645ec6568ce118ae350c52c8f0114b237f40048d43196a32048e88bff1bfa285c5d08c27195a338451f8d4114ae2dfc52a8cb513ba13747ed8bbb190637644ee834915da2e5c6388e3f180e050469f8e4c9bb341bc6ec81771bfa002452b8b7f147e309c1bb86d91e76322c50b8ba11cb236844ee8bbb15c613744ee81451f8e3c5c71f8c711d5a313c1bc8b9715da39345b48ec102ce303c5b68b05213e189c75d4ae39a96330c6b589dd1776137451f8a5716fe2b8c38189db1f1a3d6c71f8379172e39345b48ec1181e2db484f8b5f20112b8e5dd8a3f15022dfc7288ae317261f743a78d7f05d6393c2b791209e0337f40048cb519022ffc52b8cd11bfa35ac1bb8f79142e39645d086d91e7a00247d78e6d1f5a34646618fa5192605dc6138a3f1a822dfc7288c8123a2277426e842102b636845e18bbb1b06365c6a28c7123062ebc4e78667183630345b48b971c7e05140a08f8d1a963d6c3818c4f037e3c042f1888913d22bcc5948d150b92394c8078f79165236045c18d7f1fee027c8a6500f9b02345c5c18d6912f635fa729ca3f151e2a045c98c890fba1f3c3948d7f1c2e394c5c18a7b1fc93c06780811918aa3fdc8078d48a30f12bc7574e838e520bd4741514d9b8e348a5c1c98d22aa3b947698b5d213e3d0c0769026963f27746cf50098c4e409a69fc3791eb5448680d81411f1a3d6c02a83791c9a301c0a78ead18be39f2571c82d05a60d146b48d7f22aa348c68b51798fba45e252cca3f14a637bc2048a8114aa32d48b289dd1b3e15cc0cb8ec514b2)) (q (ReplayFast.packedGroup 6 0x2eec5238a5713b641fc2fe8f5ca0a3362452a8e070cde0f746808d070b7242dc70d8d5d19d64404839512582823332886c15b0fda3512880ca8117762f0c5238a8f0c5a2fac8808beb144a1c0c8868f8d1c7d4406762874f0f9e4014682cd0516633d6c0a050a59c7e4292561c3510aa635ea6afcc271666245475287ed1abd32863428c271df229cc6038d0119f2056c4648eab02e20cec6458fb51d66303c65e8ae29a4b2fac666507f8d4a1c0c7c78e651af53f2e522800b177e3d6a8adc15b14b224346384f079502042c7834de39a864152682ca8119123b141b9874f1e4e3844802512d9a864152568cdf519d22dfc7038ef9190232d4568912d1a8629546568ce11fb6320c8378e47170a34146b98de31c36456c6c48a471ae634543928421177637d46748b7f217633447e58e1f1046375476b515b9b122e5453e8a47151e35cc5f591491576368a682cdf519d22dfc7038ef9190232d4641906f170a391c6a18a551b1235cc682915b1c363cd46f78a471ae61c9426e829f08422eec6fa8ce916fe41fc6928a67217633446508c15180e39340058ac3164a3b5c0078c8f1742387c6c18b311ad92b0e75b8667158532866b981451942308c71f8b9699431c9426e8c711046375476b4d259ae626cc6ee8d249a0b35cc6a88b949f972eec62f8baf0cce1db40058fca9bc7381c77c8c81196a320c8378b851c8e36246a9915b17292b0e75b8c5f175e3f2c68a4f358e4a13746c48c271bfa285c5d08c71180e418c726515b977636245238e071df22a048318f1721763934668815b164610248c18dee96471c245238b229aa3051453e8beb1999354e3848bbb148e18b45408f1716473c6c42a8c88a25b37d46748b7f1c0e3be462b4f9995763c92749cc231d2536de6138db69adb317c3338d6f17f2356a65fcd73136631ec8488d10a0ff351c1e6516580424362749c68518e147465db8a450c5a3c5c3d38f1a95a334bc6c4cd891df2381c56891bf23a219bc1ee8d011d262c345878b8919c241145138d070b7242dc8378b8522ca2f6c6138c231b7632ec1d5907f1c3632fc0a28e3e997f1c943e18cbf14c22d945b18ef91c0e382477d8d871fa235b471f8e0f1be623728b6cd8710ce459c27e916c947f20b43948a3f19113b0e7618ef0a2db27545384ce797c2339a70cca7d028a2c127d1c57d17452d4e23b903e9d87366c7ff507f881241fa673c9311c0945967498b0f161a362477c8e070cde0f746808d070b7242dc8378b85208a2e246708ad1237e47448b28ce7028a3b0c3928e3f225d3b0e6dd8a7f0f861c9457e8e3f20fa32ec62386851daa1b8450e800f1b1e3dec5d08c71183630646068ae31d86140c5a98f4316ba3e8a673cb0f161a381c2dc90b720de2e148df8ce70e4a1f0c57e8ed50386324c71a4ce79b761c943e18bf11c0e38245b18b651b0e32fc77d8fd11ada2a0c6a38d1715fa298459c8b3317ca399c50e8c9b1a9215ec6278a7b16ba339c2538e19200e23746f98e14a2cb362477c8e070cde0f746808d070b7242dc8228a27237e386c8b28e9314c22d945b18b0f161a362477c8e0715a219bc1ee8d01208a289c68385b9216e41bc70d8b85147a45b46c38709028a38fc897815b19a245e47cc8d62a2db28f47498b0f161a362477c8e070cde0f746808d070b7242dc8378b8514c22b448e8916d0e12051471f912f02b633448bc8f991ac545b68b68ef91c0e29845878b0d216e41bc5c28d47147a2a0433783dd1a2e44b477c8e071c1228f45408b39166e2ccc33783dd18a6056c8978be11c7e394c0a08b23067a3a943f68d531aa22efc8ad8ce6964728f45408bc31c122e4c3e78a8f17761ca470b8f5b1d4a2a8c3f68d5119cd44b666890e122f2358c7cc8e3f02823cec5398a3d16722cd45998bbb0e523d6c7528c4f041235248968d54a2cb36ec2048a271c3628f48b251b3989e3c5a78ac60314553e6612f8b8919c22ce459a8cbb225e437c57780091cda3b8a8bcca8122f1456e0df8f5aa25f2e246708cbb197a437c6ec8a17181a3964571516d9df2381c5878b0d216e41bc5c28a3d15022ce459a8b331df219bc1ee8d0122da28f454090e11d8a44843a781410ade406a8b6ccf922da2f848448e531d8a30fc3ee8bbb1ac63d6c08c8c4f225d45b65c48ce119760d243428cbd147a2a0433783dd02b63e247628a3d15022ce459989db1ca62f447ad8c4f1a9209e46b58ffea1c31c0c7c6917f8a2a15bc80d4f8996722cd461f87dd1ac604647c4817d1dc5394e3818f8d19993a4e6c48ef91c0e295c5bf4ad19b123be470390450cde0f746808ad11d26341c5858e52a27729ec5ac8d231c5e05b4739502b9d12255476f4e538b7233b48394dad984e32ec65e90df2103285c5d08e591d5a30345714ea596ca2d8c6c38e091ad2351c68b5089950205044ed90889d27362477c8e0714ae2dfa824cc0714e5383e53e83ab1c7e383c8014b1787423c5a720cc5f1c0e0f741a785511fae29cc4df8d3f980e3aaa6cac4dd1bfa36546a250458cde0f746808a5716fe2c345878e4720de42dc68385b89a1f341c2dc506fa0de28bc6594ad18cde0f746808d070b722edc5138d891df2381c8df8e0923a22b4452b8a51148635745bf8ceb16162c345878b33166a2ce45b18b65171234846708c8320de2e143e18d0f208a) (ReplayFast.packedGroup 6 0x9144cb8f1f1e3a3e3c561900a9f132f945dd8a4512ce3e247de8ddd20023c8c05285fd18e635ec46e50b782ee46fc70390b71952070c6498dda99b3021c4cb8f22a16f17048928d34a12f02dc7404cb199623f6a5d9cbb71e2d34166a190a5160e2c2468290a5223e2a046a18d89151e2eec880915b1bde102483f908c9a0b2e148378c8319623f6a846ca4515023b143e7874f17862f94682908ca0ff2f9483f515b89ba2eec8df8e071b1229146138dfd02ee285c5d08e591e5205044ed8e3f1e0e2e5c6bf834915c630348ad8bb31a693ca65228fcb1eb639342958c07175e3ab2880cd43195a33847ed8d8922022e52558cab116f12ece522852b15023c647c6917e9b0729145e18a291b0636346a28e4d0cce35a40058db922662ecc5f68bf9205a3ca26f1cfdb0c5a2e52852d0a5208a381c77c8c81196a391c6f1906e99ab2aec566840ca18729fc8614efb8232097c77151659ab62fa48058e6522c94296852866f07ba34048df8d431b12291477d814519aa425c852866f07ba340468385b9216e33648218725237e350c77c8e091df619ec52b8b7f16662cd45b18b89174a33846ec8c3f1bb2429433783dd1a02295c5bf8b8919c2410c68385b9216e336484b8b33166a2e945b191bf1b123bec0058a67225e0a7c5df83dd1a02341c2dc8a5718a61c947048be5048a35a46b68ecd0e4a1a146a288231baa32a2766ccbb12620eac7668d4510463754654512f9b76309c6c4800b053e2efc5bf8c530e4a19bc1ee8d011a0e16e433d912f17c224c48d28c4b1bc200246ea8ca8a34b3b348d28c5f139e35bc7eb8bcb1c4e01cc74851a58e4a351419d8c931a5130fe5398c07119230fc39291a4987f36ec1228d69187e208c6ea8ca8987f3a4c6c68d45197630ac62189bf12620eac6ad8b810ec63f5a66accf914fa42ec5e88ccc9d9b0a7c622867b188626fc7488b811fae2f2c3b18ecd123235ba6ecd0a50cde0f746808a5716fe2e2467090431a0e16e485b8cd9212e36246978725237e350c6ec8efaa34b309c6c6833b192634a26ecca7d0b7226cc0a290791c7e301c65d8dd9234a36ea821c66f07ba340485291bf1a8636245228efb2086362433783dd1a02341c2dc90a5216e289c70d909719b246fc6a18efb1a5e3be452281450e1219bc1ee8a5716fe2e246708e3f1e0e41e465d8d63180e3352821ccf90a562eec78b4cd598461a141a4915aa0a332ec6705097a14a19bc1ee8d011df6425c33783dd1a0242948df8d431b123bec68385b91aba33ac839914319f22e246708b371666414485b8cd9148a34bc66a509796fe425c8214ea58b0630dc7594cd58f8617045db85b9028a08941ee8a7d17d638fc6398f1720f232ec6238c4f19aa3a942e090df001237546544ea592ce36ea66acedf1d1240ac6218c5f1fae33bc3ea8c8b1dfd41468df8d4320a23be27e8c145199542967038ef918ad3bee77d866f07ba340468385b9214a315c77c8e07216e336277dd0451c0e3be46408cb51bc643f68378e46a1ef2f9487b50a5a14a19bc1ee8d011a0e362487e8efb18ad3fd65418b049df7295c77c8e0716fe2cd45998a511b32338465685b90e4a291433783dd1df62e946688ff50e4a2eec6138dc1225d3fd66dd8a7f1952323c2658be51d4e08247fa8a729df7295c77c8e0716fe394477d8fd119aa2d8c5288d9919c232b45dd8a451d4a265c61f87251952070c6498d28987f36ec1228c3f1eba132482e4dc1948a14ac89950a58cde0f746808d070b7229446cc90fd214a315c6ae8ceb20e619bc1ee8d011b12295c7288b7f1a0e16e477d8fd119aa2d8c59a8b33237e2eec5288a8f1b82021c7dd4dc19d4a370433783dd1a022c846708d2f148a34048928cf91952070c6478c930996437c6aa8cbb07a241dc8994dc19b76259c6e050a59c0e3be462b4fbb9b122eec5288a45132e3c8c7dece111f7a3eec5128beb2149370653f8be7148a2f0c5128d131f1240e48158edf1cca37045258d31022616b455d8a78a1832adc3a390c09c272adc54484312182384c803504ba096346e68d8ea6974b1c943f691b49e2b2ce459a8f14991b30c47f15133966238fa6bac8dd1f2e45c42e28e72a36b3a9c8da8ca89643170467c91258a562edc5228a7d17d63d6c8924cd994ae2dfc5868b0f22b341bc5c24d1397d624847c68ccc9943360467c4ea392d63a8a6b4d08b1ad130fe1a885531a61473655b85df1ce5357e3e18e6699531f0c76b4f89860e3f2466650fda1fa315c52a8ef91c0e19bc1ee8d011a0e16e485b8e1b20a22a0452b8ef91c0e2dfc33783dd1a02341c8df8bbb1b12291c7c482610a563d6c4ed8c8908121ca46dd8ca91d493e265408a571df2381c5bf8b0f161a294433783dd1a02341c2dc90b720de2e1459c8b37166a2ccc8df8d99177636245238cf902b63e2420487291b763a946138d5f0fda47344ed8f071726358c61f81191dc634f47534f898cde0f746808d0719c23624540866f07ba340467c815b1df2381c8df8a5716fe16e45238f890cde0f746808cf91502295c77c8e0716fe2cdc5998a471abe322438189db1f1a3f2c71f8ca119753e266dd8be5207232ec342834920fe3e2476250fd98ae3be48228e069953469c6548d28a39b3f2c8e68a7321fa128a8afc1191dc547367e58f5b14e6313c4648ceea0ff))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30a46f48d5a998f413c6a38e09028a2d945b18cc718522e92663ce29161e2c2c6f88ce90b92337c61e8cc721d628b45868cb31c8e30647c54ba59bd2356a81bcfff0f5a3baa7c5cb29187a302c59b8b33161a3acc25183b31ad63e2c7ff8bc704b640da663cb371666309c6038e35198e3aca821c50b18563a32871ce09161641cc67590a1048a438a677ce091366338c8ae8dbb1caa450c725515d82be457260cd04f1a8e38240a28b6516c637a46ad850b1782306460a8b5518163a34373853119863bac35c8f43149246ce8d98fe69ce72d945b191671ce5435659a8b3321aa37c467485c919be33bc6278c3d161e2c346ea8bff13ba1f0c7048b37166a2ccc7538ed90e0a29246458f1717823aca86ac5971d4d39ce54189d51c12219c6a08a711ce626ec55b8e56a2cb38244d98b6516c64592845c725195133be59b8b35166633bc64587051d4d459653f91649aab2ce45998afd0fcd35e66f88ce90b922cdc59a8b331af22a6466f895719de322c3828d549af338a46f88ce90b923f3c6bc8e09044a2d945b18b3716662c3c5868b0b211617046f88ce90b923f3c86a89571532337a845cf3f170a2ffc77e857d0a6241bc4568cef189e255c66f8b412116410c5c48ceb1aba2e942dc8d5b1a0e30dc7528d01182a2f046038eb921d6126c0438beb2056342a6eccfe711592e9682790f51c12419c69184531dd92e266418b0b21dd38268278b6516c6361c6a3506795662fdc8335043a09e43d45b28b6318ce17ac3ab8d5b1a462fdc559902ea1ab413c1c0886718a6350477c8b6516c62cdc5998cef21aa22b408c82e30faa34647d98deb1a3a319c36090f51a8e356c691888f1aa2358c68586bb016e2dea6a8c6471e6b1a7453850d5966e2ccc86a8ceea37f30a471a515b96ae3bc283fca830d7a419270dce491c3538366418ca719c23f6a7f8d0cf219928be6998d150b91345e57e8fd318ad413e728904f1be2345c6bc5071961638a48384da7940238a67148da69ca3295c7284a2d945a28a44ee8a2f1fe13b0e5ac86031d85360e6408cb521f93f3680a8fcd072540a67f290289a1f3f8c2984fd19fca02d26b4cd011ad23f446808c8314a2343a6b4cb9514a2343a7e8ce49230a386a800cc0b16ba2c9a78fca7d14d62a84551901b03c6385a794c7031f1a29f46664ca7995a341c6dd4d0f9a1e34846ae8ceaa30b2f546e8906ca0bf301c7a25163991e458a7c4ca47177642ea589cb131a8937762578eae9c27352c5f28e131a46291c5b08b571a9a37746888a671e6630ac17c8c33209a427443d8c671c9a25147c4905f024a46146534f8991fa2de44748d26a16f3064638504d9a9634ac7998ea9209a348a881cabb22053e4e5358145156e00dc79281e31c093cce27f900f1b722d847994bfb97f63e4a6c4cfff0f5a3bb2784c4af1e1139e619c8e78a2032bf476c4b8b986e228471d510995fa2e625f3cbe7136629fc4b391091cca436273dce7d08de39ea6cfccc31745427e3228ed69c271d1c6958e12a11b19140bb8d4b09fe2fac5858b7f211a19140bb8a7d14d62adc01b8e1705be335c44f8d7f1bb604940048d6b1baa3eb473684cb1dae293c77180911d5d4236691908d1b0e35346ed80091ad6375466184cb1dae2e8c633869b07463abc7548db90aee21ec7278e4d106619845fc8e80a1472f7c8514e01950e3492591cbe1108e4012545ca8b148a2eec2048b231e2d37c66f88b651c02295c5bf4edb95fa3b6a700cdf11c02381c77c8cb5213e350c4ee8a5514a62e2c6cf509f9c0e3be46408cb51be244b48378b85213e289c8808e1b14ae36245228b61216e3e247038ef9190232d4896906f170a1c9426e8d43104e309c6db8a17174239646388bc1181a3ca457181411c7e2e5a7c4cdef17763e245dd8be514fe2fc439284dd092639445228bc31e3e40047e88d6909fe31dc55d8d83014a044c706907c9b07360c1838fc91995360e7e884ff1ad22f9453f8bf12006403c6158ed71756360a7c4cd350a563d6c0a08ccaa16f381c77c909f1a86295c6c48a5f196242dc6f78a7f1f1142de6c48e07213e3be48968a272202386c6408cb520de2e146a190b6a11b0a347fe8d9b1de144065408e071df236248808def17e22eec204907f2119440684f8e071df2320465a912d20de2e148808d4322b544067038ef9220132c66588b94a13f381c77c8c569cb7437c6108e5aa08b199c6ac50a58896415a6f8cdf1214a3be48228e06a14b42945838b091be2391c8378d4320a933966a28ce51d4d3c0660e8c709be342946f88ef91c0e2c2c52b8b7e9aef05dc6bb8c271e012b4661c8fe29a0b3db43524c1b9826306c81e4df194fa37c468290a51a8632b46708fdb17762c24583912d20de2e1452b8e511b12291452f8ad1217633442e0909f1a8646fc79a8d511729427e6f78be51f123c7c5ca84dd200217046978ca90dc22874007909f1e7a2e8467d8e1f16b630e44648d7d206540068868bab19513e3e3608e8c9be334148528d43195a33847ed8b09160e44b48378b8509fe350c52b8e5114be2c2c6c48df1216e2e543928dfd001237546544df19bde2f947c48b9509ba1c9478f8f1d19a232a40078ba11c3e443462f8667139e393c6b48d4d1b7209ec0c48de903d637c278ecbe5177629142958f5b0282333278fcbbb148a) (ReplayFast.packedGroup 6 0x38241c0829f16ca2d8c75c8b591aba16e46838d0107ba438c5d14eb99ab63ae47c28d1f17f2453c5e88aa89f0b313c8ae8ce91be243d42e480750296337c7c28e549e2b413c7148b0d161e45ac5c2906f19d23cfc3a28d5d0b72341c680915d18be37c46a38e09129a17245b28b631616392c78a8b7317fa2c34587916b1e7e1c1459a8b331dd12ff67e78bfd0ac63e646ad85830cce1a5468f90eb1a1612e404388791d0d2ff68278e291aba16e472a8d07161e2c348b58f3f0e8a3c545b98e4b170a41bc2be86d919a634041ee915d1a8e38245b28b6316162ff47048b6516c63ae48de8c7718f6109c62f8e09129a1e744cb8e8497fb356c8718bfd026643ac5f390a1185236227ccce290ac6317c704894d16ca2d8c5858eb9237a31dc63d879d1d163a1404384b921d6232468f4fe18f5a3ffa78ac09d1e292ff66f88d0107ba438c1898ce90b92347c6188bfd19be2d5461a8fe0a2d735742dc8b39166645ac6ae85b91a0e34041ee8a611f32469c84c4f99a09e37c467485c91f323f3c6ae85b91a0e34041ee8d4714c22d945b18e2b1be233a42e48f991f9e35742dc8d071a020f74530909516aa426284acdf119d2341c68083dd21c61f0c4ee915d0b9242545d18b7305e223142b18c8f21aa337c61a8fe5189e39dc2e08ed69cef317c70480d71caa16cc73b4e2b9ab642648278b651a8e2d8c70491bd18ee31ec683829f13ba462468f8eb922ba317c1c08b55187a0bbc5bd8c67076a39544ab85c11fca38aa8b5ce4b15fa2d642bd8279191e45928d3cdf119d235742dc8d071a020f742e48f991f9e469c8718b5913ba382461a8fd100ea418c68f4fd19fa235528d3d04f16b2277468083dd22ba317c6a38e0907020a7c5b28b631ab6462475c91bd1a3e31dc63d91a7187a01d46aa82ef016a2dec6338fe4a34f298484c50d5948a38242308ab90716103425c8d1f0b0604cc86a50e394c2438a7ccd04f13ba35742dc8d0722ba351c7048f9915fa45946ea8597234d3e667258f990dee418c68f4f9993ba29145e18b3516663e6485091631dd22c942cb84cb198635ac8b54f9996ca2d8c6ad8be91f32062463d900e9f3329fc5f88e0913662d945b18d11200631ec0898f9918ed438e2859098a2c72cd4599916322c9457659c8b33161e2c348ae90e3225e35742dc8e4b15fa2d642bd8279191e45947c3512f961e33ac5c48a2d161a32cc5c28e09028a2c2c53e912f0e4a3494839512f9be233a42e4912f1f9e2c3c5c48a2d161a32cc8da8b84a25f413c871915d19d237c46a385c919c62a6466f8b55225e392c87b8e09028a2d945b1850b174943de87b8c3521b636ec614909ca1ef413c6a38e09028a2d945b18de91ab5436e70489b316ca2d8c86d824521ed44be8ae8df119d2172454c8cdf16aa438c59c8b33161e2c3457e857b04f2323c8b28f8697fb069c55c8e090ca62ff2646cf39191946d659a8b332369438e6f88ce90b922a6466f915d16aa2c3c58690e30a1644bc6f88ce90b922a6466f90e31af23a947c58d1e9d4b45746a08ea51a0e16e46ae8ceb13ba30d48ae850b16aa3824585914320e630ac84e4ea599f21704752512f9e7e15f45d150e3a09e2d945b18d471ab638240a28de8a3132efc005914e9d7338245b28b63123e46f486c4c19a28633e27c5c9dd20c638228a7cbf91116453a752cb550a162e8c1788c8f1951331e54480371c5d440e8278b6316ca351c8b38a831c12219c6838e4b1a3e177c881901721b1457682790f51a4600dc8ae4c0396ca2d8c601515da09e43d46918a831c12051428a901a9d6717941eb8e2e99df38244338b6516c6177c8de8d5721b130fe63b85e518f532462e087c3192235228b2ced915d22e62739ca89094e401a59bca89200d3e168278afd1c122ce45998bf720ce1f5c6918f8516b215ea6bcca991af143567048d411616435472a8e570b7229141c58d5d1e2e33ac5db9072a1ab1b740a28a7d0ca6401c5e98bd1205e29dc78b4d79a09e35e46748df11a8e43d470489b30b92338c5b28b631616337c61e90d51f9e2cdc7398d2316aa45948278df119d2172466f90f51a8e35e486a8fcf166e39cc61f8d22a2cb45946ad850b19de425475985b91b76357486d915d19d641cc615909c9d67341c72a849916e545968278d471c120e045b28b6318de459472a8e4b076a18cc8de8c7718f60bbc48f8b7aa2cb338c6dd824522c9425684a809d0406325478a4e739a8239cc2ef84fd1cad353e3928ed6966f2cdc599807516ba353c6aa4cefa09e33a46f890f51a8e35e42e490d51f9e39cc6918cdf187a38242308ce316ca2d8c59b8b33161e2c345858cef21b630fc6dd90a11caa392c6758b89145a32cc72391430a5629148398cd5180e31dc7598c7b022a247c7dc90431ab533be8278ce91be243d46a38d790b9243547e78e731a46337c61e8e09028a2d945b18cef198e3a947c58de9183241ec6ad90ad0a163ae2677d04f19d237c487a8d471af2172486a8fcf1ce6348c66f8c3d1c1205145b28b63166e2ccc5878b0d19de38a46f88ce90b9243547e78cdf187a38244d98b0f161a2c2c6039189183227728c4cb8520de2e248758ceb010e4622677ceb3115a04545ff8fb913ba33bc87190431bd2356a61fccc71c12051453e8beb19993ae60028e8c9d4b38240a28b6516c6)) (q (ReplayFast.packedGroup 6 0x145480d4a6196162d9485f8ce91ace2cb45958a6118ce15bc66883211b0211446b58d28966b2d946748d67166a2f945428e09028a333259ad0f116ca2c2c8798e09028a2cd45998ee9099635ac6674b638c323f8a5b2d04f1a8e2d945b18d5b196645747148cb3167238240a28b0f161a2c2c723907120de45ac5868b0f1c8e41bc5c48ceb1aba16e467489dd1e7e1c1459c9071150e37c470487090b922cd45998a3f161a2c3c723906f171233ac4ee8c2b20562e9c70481451c7d28fe72a8a3f1d623f3a8b5ce0121d5356e6ad8a7d22d540be12d8ffe95432a84551902ea24705148918b7c9f1f29f4673515da2ba2ce470d8a871be238240a28f8f209e28f467490f51c12172463380371a46392c5ed8bd11e2e313c55090e319bd392e5438e09028a33327c7c5152035438e61a8b551a1f343c746515d971233ac6ae85b922ba38a48278b8919d635742dc8d071a020f7487a8e09028a2c2c8718a7d1f1d438e8758a7d21c6348c01b8e4b22ce30ac530902b02b635c484c5167974e2f848034e4ba09e35742dc8c2b19d229f46f890f521c6348c01b8d471c1205142e48b351666392c6738ab722ce2e9c7e7902b0d0a056c672515da2ba3952871cd5d0b72341c68083dd21c630ac530909921b730d45aa909c9f1f2fac7048145199940ae5878b0d1e7e14c477e902b168230d47c7502b8f9217ac6e64cb3a09e38a46a38b6516c62c3c5868b0b1966356c8158bd117d6436c2b78c73167237c47048ce90b9235045858c911c522ce46f88e0919d217245858d071caa12ec2c186671f9e347c8758e1b147a4732648c5b91aba33ac5c48c9120e6386c67c82f9026628f47e791cd1a3d31ce723906f171243ac6398ceaa1b738a45858beb21b633ac6ae85b919c643ac333915d1ca9338e59c8e09028a386c54385152035436e59c8e09028a2e2470d8a870a2a406a8aece09028a29f48bf502ba05638240a28a7d200d40ae8278b6516c633a46f88d471966356c2e4902b1f9e12ec59c856f1caa16e46ae8ceb1712457470d502ba09e38a45b28b631a8e32cc6ad8b391c120894585915d1c362e246758d5d0b72341c68090710ade39542c186670d2a347c8758d0b177e021c8155071a0e22c3c58689dd16e2391a639cd5d0cce39542dc515d9c1205145be4cb39c1205146f4516b97da38240a28ccca39b1ca487c4b39a09e351c704814516ca2d8c59c8de91ab540be53e902ea0bf30f482f4b39a09e33a46f88a9916722aac2e48cdf21ea47346918b0f22d633ac5c48a2d161a32cc5c2915d1c120514585856f19223954639904f186a142c5aa8ce91a8e172486d8ce298e741cc53e8c729673413c6f88ce90b922a6466f8c3521ea4734691850b16aa2c3c8b58ceb171228b45868cb3170a45746a38ce31672324472a90db22d633ac7048145161641cc28a90b4a1b70be4099872518563f3c86d8dbb1c6a002436c8dd51cbe3232648cb0f171228b45868cb31c8e317c704822519d2172458584bb0cce3f3c8398bb717d6021c7444b399c12051453e917e9fa32edc78b502f97860514803901b17a62f340f1902f146a3c928e6ca891c120514582516796c62d948b38a83178638244338a450bbe473480b82df18f63c945f98c76a2d7413c8ae8ce91be2351c87a85c916ca2d8c6ae85b922d6348c7e88e4b156e2ce44dd8e551922356c25d858322052ce68278ce91be243d48b58d231aba16e47e88e4b156e2a0c6838d471c12219c2e48b6516c62ce459a8b3320ce459c7e78c69209e37c467485c921ea45ac6918b6316ca351c8b38fcf1fa235742dc8e4b1a0e2cd45998b0f161a1d1c44f8ee91caa2dcc2cb809d1baa2ffc2e08ed698d3335c63486fb16e602747748d3d1455440e8818fce9923413c87a86831a45419e82790f51a46392c55b8a831c12219c4ea8e2e9fa3413c6748df121ea45ac691915d18be351c70488670b922d945b18afd1532337c5ae8fd120ce356c648904f19d235742dc8d551caa37c42e48a9919be2d7457e90f522d6348c6838b39166a2ccc5878b0d0e8e1f1c2bd8b7304f2197c04e8c8f1f0e32547338aef1dc53246648904f19d2351c2e48b6516c62c348b38c031f9e42845949163196e46fa648c9d514e1419e704838116ca2d8c8338c7718f630fe2f28cef85de2dea833c867156a41fa6aad04f1fa237c467485c91532337c5ae90f522d6348c6ae85b91a0e34048ae8c5f1a8e38241c08b6516c62c3c58686191aaa09e405a8f8720ce356c6778fcf09da30fc6855067898230d47f24fd1a09e37c467485c91532337c5ae90f522d6348c6ae85b91a8e2d945b18c670d0626ec6ad8e55186a18647e84c3f816e2dec35e8c3e99df413c57e90f522d6348c6ae85b91c122ce459989dd19de419c36e838b19223952677d04f16c62d946748df11a8e459c6838e0910ce172459c8b351666337c677868316ba15ec6a8916d0cbe2dcc72a8c951df545ae8278d5d0b7245746748df11a8e17245b28b63161e2c348b58fa1016a3c545ac8d551d723f3c8a786f71f0a356a8a7cdf119d2172478a8afd161a2c3c8b58fa1016a2d646aa8cd306263cfc2be8a1d22ba453c54d8c2f02d22e628a7ccdf168e2e8a75cd04f161a2c3c8b58fa1016a3c545ac8d55189e2bf459c8b330af63cfc2be8d5d0b72341c8ae8c5f1a8e) (ReplayFast.packedGroup 6 0x34045ac8e5f038633d45d183a3180233e2650cdb10dc228740078c9519162e846968e6b1942439c6738f4b197638c44088d450cce013c8304ca197520f746808b2d1656319c2b78ca0962b359c6b981451bd13ebe5728c931f5e3b5c2428ffc95cb2b9c57281c31dae19147824faf95ce2b946ea8ffd02ee3c0a70cce191a462ddc6b390f1175a33ac5b28faf1b6336c476b4b1399e22c4a70cce191ae605145448b049f5f2b9c57286e103863df464981771bb538665b28d671a8e43c470c911319d643cc32281771dae070c6498dda9b872d945968b3f16562cf45cc8dc3001e34b47ce8d8109823b4a6d8c64521e533ee6b38a8919f546866918b771a96359c0a28cf30ade28ea72ec2452389454661591511c6131166c5909d18fe2af463d919d051a3bb28cec8c51986340c2cb919d1b9942766198b5721392d965b2832117520f746808b87188a359c6b9814520aa300467c81f11cba332c8d08dba9cbb35cc0a28d9394fa145480d51a19a5200246618dd518ce00dc8d08b76a12f381c5d483dd18be0be4104833119ee29cc7eb8bed17f2425a600cd671ae6051453e917e988329545298218988f311c80d4c4596ca0c846798c45188247146008d4b0642364c6794c019a2a351c53e8c0119f6348c72e8c97189a36c42598f8d22fd36c66d88c651a5e2d9469486d91e7a322c0048faf1986309c8898ceb06422cfc59e90f3162a2c945d18d9d18ea361c588903e9b6329441924c979cba351c8898ceb14a6295481d8b7f09fe33cc2b78a6b21e22f9480388dd028238447cb8f6b1eae3d4c3fc83d9192e3d9c72e8d47222633ac8e28b87190636c45348d47158a361c8898ceb207647148698acd20a643cc2578a631bf2152c862894520ad29a68018a691a42299c1228bfb20a643141048c9e9b6340ec27f8d4718ee35ec6888f3321a630cc6d89052992f325c8788e5d1a8e444c6758ac51576361c7ac8f3321a6414c17c917d21e5325e63b8d7b1a22434c82990f3192e384c8274c979e3a08628bec28d22fa12bc5928c971d5d3d6670887f902822fc470a8f59200533ee6a3903b0ade29ac67d8d47222633ac69480091cda42bc2b78747156e37dc66b80891c223fd2857d11515fa2c548794cfba1e22fc45f28d2b200e38540a08e110ff2400c68881131e622ad470b4a2f99d228ba826d04d209d394667d8e50a18b33a48624d0999d219bc68490af1f9d33766748cdc9a47348c827503ba076413a6d3cda71e993c0e6748f029efb33a47be4e299c523f625b3cce916cd3c4e6748f129e2333a47884f8199d23e027a4cce91e913c166748f049c9f33a47274f4199d23d02699cce91a65351e6a3904e96ff33a45bf4ba999d22ea2600ca7d028a45fa72ece5d222946867768ba3164a0aec76c50bb948a42ea6c9ca7d028a45fa51dcbe5150a401a80ecbed0c66407451d8e7c96cb2d946c9904f19d22d945c38ae1234238d40048fa718022c2c0a28c9311b600247d88d191f5237548828a89199a33a45f58a57211a38a45c38beb1e963f746758a8918d635742dc81f1210e05145968b3f165612ec74b8eaf18ce406c62390eb163612bc58c81251db23fe458e85caa1d738a48758b86a10f43248438afd1db21914875508d96fe381c77c81f10b72432a882c14522092c2e27f8d732076359c6a39113006e33ac7ee8f4b17d62c2c59b905311ba05047088fc90112237c84684bb07a236e48628e370bca4582846d04f1ae6351c8898ceb1616414c71a8c9311b600246ea8eaf21e6413c6b98d471616414c6b3903b238a2b9458c8ed922022a3c5328b25211a44526c9d04f170e2a246c98f4b1fba33ac6a39113028a42845f28ccc9a4b413c6a39113028a43c45f28b369b272a246c981451a49364e6b98d671b3e43c28b0c6bd1af5432e5c390cb1e95421e6748ba907ba34048438fd2a20b413c6a38b87224e345459b910517d64582893cd93224d44166748d67166e2fb48238b7f1c0e3be40f885b91ab946868278b8717b646848278ce918522f6c60b8a5716162a248938d151ace2cdc01b90531a8e2dfc0a288dd028238447e484ff0112237c6dc91050d7a2ad45fa8e371d7a39c47178f5f218a317c0ea884918c236fc72783c11afd44168278d4718ee35ec6d885e5222a0f5c88251a19e963f746758d472226051459b5105956e38ba893cd4b028a449c67b4b37806e2cda585c08723892d965b28d671ae6051453e8b0b220a2d946b38d1516ee29f45708dd519863e9c6008f91234144160048e3517b6333287dc2e519bd2c2e5c38d671ae605145858a7d1ace35cc0a28d2496173d2c7ee8ceb199642826cfc967238945ce04391c496cb47145c38b651ae644645bb8e071df207c42dc8d5d19d63f747a58a8f14ca259c8788beb028a38e48b98a7d21ce45240048c671b3d2d965b290f316162e1c5b28fdd1e9647144b390fb21e1367e53d8d9ea1f72bf432281771db2070c6498dda9617413c5c38b651fba3d2c52b8d47238a2b945709115161619145478a47010e259c87d905321e2352c0bb8d231bb600246ea8cc31f4e3b646008b251746319c88281411c223f2404488df21192c2e8798b6599d233ac52b8b7f1c0e3be40f885b91ab933a67288e2919d22d946b391c516162e1c59e8b3519f6021c12290eb21e2298453e8e09028a))) (q (q (ReplayFast.packedGroup 6 0x35c0a28d1517520f7480e8e3d22d13b0e8e28a6321763b0a70ccb6517520f7468091c5170e38645978d671a2a4344633856f03d600dc67c8cf716ee07c42dc8ff11aba33ac7ee91750c5a43247a582f918563112868cb65165e359c6b981451b253b0e5298a55043144566b38d73028a364a597ce19217e47148748cf3219a2cbc70c856f19e52cbe597911514fa47146b98709028a28ec803901b21e22f6c3a78a6502ee2e4c8bc834520d23b0c5bb4b2f965e351c53e9113028a45fa597cceb165e10248784b2fa1d2433485f91c5170e3f7452b917514ca18b48298f4b1bfa324c46d80091cda3e946b59115165e2cac6a484771e2212bc8688eaf20d2317c19882d322f2393c02d82351f8239f270cd0bf238a2e1c5968b2b1c32367c6b38d4721d2433467f8d9f1ace43a48668d471c3229f485f91c5167e45d427388fb19d642846ee8bad222605dc6fe8c27028a002450b8377198639645d08f9f217a339c5d38811188e199c3f289cf1aee30347308ec90a9e46848104cffa0a633fc6338e5d0812471272ed0f102ee39746b38bad217a366c7fe4e5d99d63f743168f4b0fda397267fd1c519fe47145c38d39028a444c6758fdd0c5a3d2c3f68c271bfa35846498d8711b6461a69cc17714fa38e46708b871c6633ac7ee8a5716fe34e47038f4b1df2309c6fe81f1142e16e472c8ba11c1533fe20490f09cbb44446fe51a196da3dfa85ecc67006e42f46914d9f9c3242fc6fa8d151b3e16e40f88ef91c0e2dfc8d090c91cba07ac01b8cf716ee33fc33391731bb939766fa8d9f0b7207c477c8e0716fe42fc70c91a1219234546b981451cba37d46cf85b903e23be47038b7f217e38648d090c91a2a47148488cf70cce3a145f591929d0b35cc0a28a7d200d397672e8a7d19ce45d46758ba7184a42fc53e8ce722ea33ac5d3833f238a09140438a331d0a377272ed09119ed3a167fe8b3d942e46b672c8ba1188d45d68e28fdd1dee45d2623c811188d37768e291939b4e45d639490cca12335cc0a28de8a34335cc0a28d15234212ec6f48cf6a34337d42dc81f11df2381c5bf91a11ae6051468a909114fa33fc67b8bed200d42465bb9091146645d48c984770996377478851a19a2a07ac01b8cf716ee12ec67f4d9f9a2a386485f91c5170e3fc46ae8ceb1fba1ca431684091e96367c5c38d5d19d63f748e2862d1e961ca46b9814514fa38e46708177184e37f40048a171a3239645d091a11ae6051471c8ce1165a2cac3f68e0b18ce3a5a8d0d0c9223246845968b2b18ce46b43f28d80a343339c65d8811188e35cc1c08d1518a6317c3f28667175e31c467b8c0d17da2fe47648c6d1d01367e87890c90fda367c0f5803719ee33fc5bb4d9f9ae605146c94c47988e3ab28d6cb2d16563a5a70ccb87217e41545d483dd1a02471471c8ce1165a2cac88a8fd31ace07c46b985b9028a3fc46ae8ceb1fba1ca4316840921923d2c6dd87ed184e37f40bb9193142e114472c8ba11c16319c74b4e0b8fda29f46738cbb1022382c623cc0d188e39825b2cb651c3246b46cf91a11c3246b45428be516ca2cf47428a8517ca2cb45958e5d150a2f945968b2b1a8e444c0a28e6b1cbe003c6968d8118ce401a735d1150c8a3b5c370800f192a34b473591b11b6a41a462f88c9139e2a448624e5d99d639746d8800f1a5a46c46c0905318ce35cc0a290189d0b442c6758e5d1d0a3c748d491969e3b2a146798c4d222a3c74620819720fa05146b98c96967b468470c91ad150a2f945b291c5167a466c59290f3048a33ac89c910b1ca246c422880c7191e33d46868ef0a33738648d68a8517ca2d948cd8b99001e34b45968b2b1b02319c5428be521e633ac6a39113028a40628cdd10b19d643ca6cfcd9f19d6466c8658d47222605145f28a85221647145968b2b110238a469c8c671b021144647909ea197295c5bf8e071df207c42dc90caa33747145c389671e95367e5c38fdd1b3e3d2a885ccf31a8e15bc88591129d0b414c6b9814519992a468e28b3d2272351c72891130dd612e42b1894d15223a1443c8e4ea34346b470c8b65170e468470c91ad150a2f945b291c5170e466c57e8d251fba295c72e8d9f1e9643cc7c981451c22370c6a58d7301121aa48298b1319e643043228187193a44ec8274f93806e38645428be5200d46866918b77175a33ac7ee8e5d1b3e3d2c82991a1236211446478db0962746c43f68ded162611426e1c8dd1c221fe46f990029a4b38648d68c4d1a4a33aa8cdce19235a313488a919b1c3246b45428be517e22d945c38b2d167e2cac59e8dc314923e4c6758fdd1b3e36c47a5800f1f3a34b46da8d810cce3b4a8cdc03719e6466c6928ceaa3371d1c55b8a85170e3f746cf8f4b233635cc67d4f93a22a351c7c99112a35b38646b391ad16ee42466b38d151b1642445468d7310ce05145f280371c0a32fc6d18ab5155a38ba8d6ce1916ca359c68a91ad157a31fc5ab8d73028a2b9467a8ba318ce28ea8d6cd671a2a362c6b9814518f646b46338a3aa35b2b941468cf51dd938865ac8e20a32f2d9459f8b3d15fa2d6472f9197001e070c7ce8cf5235946a661582f9235243ca70cce1916ca2ea471c8ce1170e2c545b28fae962b43c45198d671ae634546ae814501ae41546758dbb1fba07c48798b1519ee29f46508ba907ba) (ReplayFast.packedGroup 6 0x34728c2ca55230930fe3418c3e97bf2f7c70750f9977a43e28bfca7d22fd4536190914c9e0f29047834b0595062c1256cc51515b141b65f58ccca14729fc8514bb3947a2eca83eca8520f93926724906c998b433c3338cc516aa0a34776857d118a3d1c6819174998b433c6158667198a38e486d8daea2eb15946e64e39840606b47778b6b1b9933164cf85651dde33146e650bf8e523c6a877d0ef19052e366998b8d0b912d9627f8c771a8d33ce27f903b1a6d41fe55a907e9acf359471d4df1a19e37c26faca171a063a3251dc3ad1ee52fa65f481891a21473e43d91cf1d513c465928ed8a1d315dc1988eaea1532bf48544b8382ee2bf43228b829c670be475750cfa19e38cc67550cfa19e43a46918f11147637d46b38cf316ca42fc71c8ce114ae45d480e918116fe414c8788e070fda309c77c91111a5207c46338a17192616e472c8ba111b63abc58d8e0a9c6737d46b38b651c6642fa874cdf51ace2d9487490cd150e386455b817f006e35cc4338cd714ca2ab480d4d7394ca37d46b380371ae62d9487490cd150e28ec6798d47217e38e467084ff2076444c6dc8b7f19d6381c80e91811df243c4615866703e216e459b8be1197617545734a659c322d946fa8d6721d243340bf8ab7006e2a1c5358a6502823844044805b19ae2a3c70b84a1172535ce8678df51ace2d9487490cd150e38640f58d73028a2374708903b01123c446918ab702fe39c46ab91609e2337d46b38b6521d243346a38145222633ac85f9181203a43c46138a3b19e645d482987ed1c22016c5328e191c6a35ac7888ff31e0e41a26b9cdf51ace07ac5f68b6521d243345439006a19f433c6b990cf18ce37d46b38b9f16fe381c77c81f10b722d945d68ceb203a43c48ba9053230228ec67987ed184e43a486690bf1a9605145438e191c7233848a890c520c631045918cbb1022175488d8ffa9ae707ac67b50cf9bea359c5cf8b7f1c0e3be40f885b916ca2eb4675901d21e243a486690bf2302352c0a28a87147633cc71c8ce1200e2fb45f090cf197537d651d8b65217e38e46708df51ae634540a28ba9222a43a46799119225643347038ceb150e3be480e918103e243c42dc900717da2f8465d90cf8baa309c67b866715cf46b450b8ffaa35b308c8d64f1189963abc75484af08ee3c4288ad115175334546b98a3b1c322d945d483dd1a02319c57390cf15ce319c68a8d73147638645b291c51df207c42dc8d5d19d646046209063175e471477c81f1170e2d9482a85b91aba33ac80e8dbb2302309c8ba8c6721921fb48884bafa23243145d781eb22a233da867ccf919e634d40f885b91aba33ac8ba9181188207ac864906319ee0be486751c59bea381c5bf8ae718ce34546b98e1916ca2ea41ee91c51bba37d47038b7f18ce34546528df51c0e2dfc6338d73028a34545b290bf184e2e9c6138c670fda44425d3d0c922ea33ac0f58cf70cce38d450b8ba11a063a3460e8e3f1d5a20445d34ca5946607ac01b8cf716ee30ac3338ca5188a43226eecd5d19d645d462081eb219233dc83187ed219d47166338d1516ca47140f58cf71bba42fc5968b2b09763a5c86387f30b2e1ad43738eaf1b9a15dc2578f811cc630cc6128e8c9bbb43240438ddca19f45445394ca5848a4712573cc671ae6051468a8a65147638645b28ba907ba340471c8ce1238a29f45738b23194a29f46b981451646319c68a8a3b17520f746808b2d16563bdc8678fdd03d616e46758cf703e22e9c67c8c2520f6065c6d3907d0cce28cc74b916f08a13296866833d021605fc5bb8ca518ce2e1c85f90551c7233845968b2b15c234546fa8ba907ba381c6b18b7f03d6432467b84bb222e049468c85971d5d2b8677c81f10b72357465d8ceb203a46046dd8c231c6a002468c8e970fca3602652ccf919e607c40f590c90b7233dc6ae8cbb184a33ac8c082f9188944465968b2b222238d2532ca6523892b9e6b981451646319c68a8a3b16ca42fc5d483dd1a022b9c6528ae1156233ac6ae8ba703d616e467b81f1184a33e48508d730e1236f2850cb7120f6065c6d3907d1022199c850911b1a512ac66b9870916ca3f7477b8dbd2199446e50b8ba11a06446c7564a3b9c322d9451d90e9219a2ac46b9856f19cd2ac68e28b6514c628ec87490cd150e38641308a410ade2ac470c8a3b16ca43a486690bf221633ac2b78ce709fe45d48298a5716fe381c77c81f10b7240748789181150e098452090dd1c22016c6de50dd9a8e15bc6138e3919c243745918db9197632f46fe82f916792ac6620852b1e323d6c7c683391562406a673ca8704c22904384814519ce3b0a885ca3b16ca43a48668a871c3209845208c53217e442c52e8a5b1a8e2f44889856f21761c240a2901b043228e45c94a3b9476357489f8d671ae605143848e1916ca15bc6238d671ae6322c2b7814521ce369a623d0cd148209845438b93203628e47614a3b9ace35cc0a287091c322d948e28ceb1fba15bc77b8a651d8643341308a8719cf2e4c51c901aa30347145c38fdd1dee46047a54c8b991643246b38d730702051468a8b65217e29f42b78ce714762e9c850833f1846378450b8e591742425c623501da38a3f7477b84092199322e6b38d73028a38645b290bf0ade28ec8508177184e378436c8c8b1d8615bc2138d671ae6)) (q (ReplayFast.packedGroup 6 0x8b461750a39f4a1bb2805cdf1235e33141ee8d0120162bfc50b8ba1184e2c046388ead0fca00247d38d4b1fa6345470190a3001237545949001069a3b62851ccdf1a962a6c85c500ba19e00246a58b29198a0f7468091af1fa62ffc57c900121712fc686790b30db237f2777cb5d187a3f7a5b8d0cf198a0f746808d070b7235746758fdd20e63d2c6884a2d957a332a564d0cf198a0f746808d070b7235746758fdd1dee386c5648a2d16122dc45c24b799a8e13fc6338be91b72441e1778b7aa35f433c6408cb5225a456258dc9d514e13e1e8678b09160e3e1a835cd4709fe2fa46f48db89aef13746bb4b198f9e3fac79250e5977609148724cc59a9640ec5174ca3a19e34043f68ca3194e37bc6708ef920ea358c66281251d5d328e3f68321194634a458c8af50db2285c7a08ba11602351287ecfdd1e962e5487e906a963333147578b19163646bc76b4cc58b2e1c146ea8bb4a0b72c9482d4bb5a19e42cc2e08ca899bb433c6338b610bd6130436090b91b1631ec56b8507106e416466e8c291c6a3ecc0044cdda19e42e45cf83dd1a02352c4338ab7194e33845448def19ae3be444f8d6320ea04947578fb30b2d416682c8df0973f2e7c54c8cdc959343bc70d4f339d52132c6b591be94d7433c55b8a8919ae05fc7068e1a96cb348c5bb8b9f1a6528b65838ced99da43ba861d0cf1a8641546c150b9a17237c26f9cac71b0e351a5a6d0cf16b211dc8128cc31f662e8c5a6915a9a232c2458391589ccb3cec5394be99be2352c68a850b1532337a828d0511fb53bf687e9074a1af2f0c5db8f60957b37c486781451a9640ec51783dd1a02341c2dc8d5d19d63f7454c8d1519be2af44ee8be5150a351c70887f909fe237486b8fcf1dfa33cc5f48e651a2236e46f98d2312ce430c8778f4b216614c484d50c3a1fa430c83950d797ca2a146a3824521ad3bf66f890cf157a3bf487e8d831df2392451681451a96351c6c38a9916ca40ec51783dd1a02341c2dc8d5d19d6345466f8f9707b223745358df31e662b246918c3516aa142c5da9073198a426c67c86e70ade20346618fe7220e313c5bc81dd1dde1de46b14a6b9dfa28b40a28b6517ca2a145358e110ff205045f8900b2146298c81a8f61159e3d62861cc2b05f2436a87ecb09160e43f25dacbe514d638443fc814117e2259c5da90c3206a3d8277ed0cf028a352c5b2903b145e0f746808d070b7235746758abd13ba2f945428e110ff2320c82a8d4314a234845848b0721663bf4669857d189a37c477c81451a96351c6c38a9916ca345466f903b145e0f7468081411eae23746f98f331592348c2858c3516aa441c5ba8c4f1c72317c37b8a4d14e531368058a6314a638443fc90a317ca29ac0a08bf1206a3d845678f58a1370be48214abd9be22af40a28d4b09fe33cc6a38d4d1a2a426c7e78c4d1a4628dc514900f20060be45aa850b20861b9c7dc8cc311b62dba801ca9919bd28a60a28d47157a33cc27f8c7714522f945358e110ff205045f890a3206a2eec7b08acf1eb12dbe7778b6f1d5d31360a28abd19e613fc6a38c7717ca2a145358e1101121fe40a08bf1189a34ac55a900314ea385c4558cc6a1372f94542824521ad28de54c8df1219e05146a58d4720762af451783dd1a02341c2dc8cf309fe31dc68a8a3714522f945428a6b1c221fe40a08bf119be426c6f88145157a33cc27f8d4b1a8e31dc6a68d1519be2d5451b8141159a403c285919d1776290c7ae509ba016428c81a909b1776259c6708f61196232ec5fa8d431b7233e461284bb21b5467686781451a9640ec51783dd1a02259c6588d4319f212ec8ce8ba2a173345485c4cf396c235346a34abd957a2a646f88a8517ca38443fc8e6512ce05146a588dd207634446f98d2319e60f745618a3717d213fc5b28d151a8e337c7e78db90a16413417c90430dce330c5ef504da19e051468081411962350c77c8cf90976413443d847714e63f2c7e94bdf96ae2e8a51bca2917ca29ac70887f9028a40ec7e4814117e22eec5218f5b146e34445ef8f591e5e40d45678f60946f28dc5148a27144a2f945428a6b028a237486c903b1be62b0c7cb83d91f92012c7b58e1102822fc42958a3506f236147f4902d0a2a15bc81c83ab14a210244b38ecf1c22200c46e8f711eda051481d8f971f9205041f684a9119e3cb456a81991e5e40445658c850f9e385a767cecf1ed23d94557814f201a2e02767ce7d1d9e066479682df15ae3c9c5658f2e9fd33cec81d8bf11eb63d8436e8ac915823fa286cd03b00422b060c48d7a957f2afc56090d8952b2a1c1728bed200d357e2e08d5e949f2d5c5d1504799ee411c5174a4d8eda2ef46b74e459be22cec66f8cdd173e345266cc4531e922d5c7754a6f9c7e32ea7acca7f189a3d6270acbd3199929d653a8a6f1c2944f651e913ca07b1c9481e50a5957e429272dc25b1cb53fae41688551fd538965418c6b1c492e2e61489051715306e3928c1a948f291c5da8cd8963f391458f4db3949a36ca818cb0320612e465818b9095f72bec5274c5595f6315262cca9518b12ec654a8bb096ef2ddc2e44d159a2a17227ebcfd71c99452653e9148a39f132c8e750db8a16436a82fcc0b20bd410e61a90429f7b2edc7de4ae398462b8a75bc4931d6d405e5419016a0cb2a0c8324d1d98a6) (ReplayFast.packedGroup 6 0x320c51687251c362a043948c891f2a3a2a682cd051ce940d66a58d4709fe247c2838db91a462fa481a4c4d9be240046a58d151a8e13fc5b084af18ee3f3c4f8839f1b72348c5f48c4c9e8b40c47a24a598d8242e277fcd4b107a42e271cc4fd163542a68548c129e3f28b44ee8a3d14fa1c0c4ed8e531f1a3d6c5e68f1ea003433c51689dd1a9633141ee8d011a0e400471c8def1b76383477c8fd3151e290c5dd8eff172e296470d90452346316c5408a2d13ba2eec5218cc507ba43848bf81411eb63cec6278a73187a44828d1ccf9220e42e2822ceff172e296470d91851961441e516815b150227745e18d4709fe2a6c5ae86190a2a441c80d88dd028236cc7a78f5b202a41146dc8bf917da3d8252cca2d07720d2466283dd1a023f4c77c8d4b15fa423c6588a591be228b44ee83b91486352c66283dd1a2a29f45f5856f0a2a381475181411f9e3cec539854b19d2468a52cccf90b8244243708a1d1eee296464d90b918aa2d7430c88c0a11f308c8474eff9be228b44ee8d4b1776290c66283dd1a023f4c77c8d151a8e13fc77f8cf91a3629f42b790e11f1e44cc46e81411f923e5c62786dd06f23d9c7b788df07b2337c5d88a73187a301c8908e1b15fa40f475b8c2b18be08240b38db91f9e32bc221900b029e317432b8e7c9a37352c65890b91a363bbc5a38b5d1be22bf451689dd1776290c2108cc507ba352c68a913306f229cc7518fcf2202152c5794eef945a27745dd8a43084233141ee91852266386c627837914e63bbc64791009a37461470d51219be2301c51689dd148633141ee8d4b1a2a45e48908d630e523f3c09282090a96346c75a4c5b9a9642e2579ca1d19361bb2751ca2d13ba021c7514eff9dfe32c45798c5b1c7e23747088fc90112237c6bd4c5b8c322d7454d8c53145a27745dd8a431a8e38fc8c281412266386c7a790150b822bf48848c5b0dc228740078f77192a326c5688b631a5a3e6c4608d871b0231541b1825f1bd604646c08ee102b622ec3f18ef295e7352c85c51098b82442277fcd4b1dfe319c7c788dd1c223f2404488df1af642e277fca2d02b6352c77f8af32172441c7c788dd1f92237c30c8b5d145a056c6a58d4709fe360482282ff018e36e45688cf52016361c63b90a316053bfe6a590b9145a13740ad8421198a0f7477f802f0c322d7451684dd02b6108466283dd1a8e13fc5b18fe31b722f7460b8c1d187a2f8c2218a7318e228b40ad8cc507ba3dec52c8c510faa358c65788cf0a0a2d4c516815b07d6441c7b94b53a20e3a02638c90d18e13bfe77f8c5102321f546b18caf119e06640178a2d02b638fc88391709af7319c6a58d47207613fc360883d1b72348c805907f0bca35ea8b8cf971e59298e4ab8fe2a0a341445ca4ad196be186456850a396b20a3466d4d6196b63f8a854d0cf198a0f746808ce1195a15bc67c8d42a11f0d2419f84dd15fa1c9484790a89b4b2bf475b4b27867e3a4c6068ae298272af4609508fa07a1b84606908e98272f94803510d89ba4432883cdf11a9600dc6918b591a2a351c27f8a9903d6337c6dc8619208938e655e8ccaa003433c5168adf15ba352c66283dd1a02315c83a8f031fa633846618ca714fe400471c80371a462d645d1500194fe319c71ccabd17ca401a516d0cf198a0f746808a2d1c72329c7068ce11593344483a4fa7873e2ad4541808913aa38ba71ccd4b1a8e38e46c384f71f4e2ca466283dd1a0246bc7e98ac915fa3ff40048dd51db20d3480090b896071af46914e399be238e47d38b71198a0f7468091af1fa6352c68a8cf316be29f45f58ac915fa41bc7088fc90112237c5818df11a963e9c5b88e3920de3f2446f8cf31a2a351c27f8c291b72441c60b8c13198a0f7468091af1fa63e9c5648afd16be2ca423b90251baa2c9c1a68ed8a20f3f3c046891f220d2c0e5818da51f9e11dc6b08e3500121b647d590a320662d1c4838a62960737c46a58cc507ba34047d38b711c7241bc708808911ba29f48d78fd316be33cc68a8d47207613fc5818cdf1c6a1b645678d2307ae2acc71791710bca3f3c5a98db89b4b352c6a384ff1b4a2e146dc8be91a460f5c5598f0c9b4b37c46a58d151a8e13fc66f85891b4a33141ee8d011a96351c5f486c11736348a6d2cdb9123e33ba786c5071c5d2e16046891f17ee3af2677c08d19dd41be5f58a7d200d32e65f58cb9200d326670880891c5d2c0e8678cc507ba34048d78fd31f4e341c2dc8d5d15922bf45af8b2919d6302c61c8b0316522c1c65b8c98960743bc7018b0320de2e1457c8f0d04b636925cdccf909fa2e6a581cc0b165234047e98aff16063c3c80085031bc1380e6058e029593433c5b88cc507ba340468385b91aba33ac5298fdd1dee29545648bd51ba22c7a786d0011e1a3f945c880751fde3c3a71cccc507ba34048d78fd31a8e334c6c38d4b217233141ee8d01235e3d647e94c4d96b2366a669cc671a96351c27f80371a462d646cd8c2903d636e27acccc507ba34046a580370ade348c6f38cf8959f40d40044b6396ba30d45b1503596b2330c5d14d9b851a429c6cd8eea9c071b6465b8aff16063d12805cf6517c640ec01784431d2a2f2c5fa8e431af53e9e69490cf17e2309c66283dd1a02002450b83771f4e2e848058af51a2e3df457f8b0118e23ab43f28e0294c7)))) (q (q (q (ReplayFast.packedGroup 6 0x290c5dd8ce11a0a05047ad8c4f16be433c6f88d4b1a2a28b44ee8cc507ba340468385b91f56290c5dd8c2f172a3f6c6708d0502823d6c77c8f3b1be228b46a58fab13ba290c5dd8c2f172a3f6c6708d0502823d6c62790011a2a36347e781771ffa324c46d80091f5a3e946eb854b21063ba279dca73037e337c79d8cf9189e3f2446f8e110112237480081771ffa002468c83b915d62bc465d8d7b1b012d7e7bf918d895e04946c38c5523193eae6f890011a9634546c68fcf02ee3ff450b8ba100123eb47d58fa51ad61b646eb8a2d1a8e36848868b5e985f37c48678dd71db240046a58d151b1a3f3c51689dd1a8e350c8968e1b185e05dc7be8ffd17aa002436c8d6b19623e947d58fad16be3682617d0cf18ad2d7e25781251b0e315423b8b5f1a92473c8198b4b185d375e8678cc507ba34047e98c571be2433c51689dd1db2352c66283dd1a023f4c8968e1b147a350c6eb8d151b1a3f3c53e90011efa3f545ea90e1196245e46d58da0a1df05dc7fe4eed9a9600dc6918c671a8e3bb4527828d1b0d3df66f890cf1a96350c76c8a2d13ba44b470d90011a2a36347e781771ffa2f5450b8cb11742443276cd0cf200228b466283dd1a023b647e98f7d0ade3f542e08ca90386324c8c88c569efb37c48678d4b198a0f746808ed91fa6350c6eb8d151b1a3f3c8008a2d0f8627746a38c5702ee290c7fe80090db20ddc6b58dd51efa2c9476b8d4f176a2bac6588fd51efe41bc25781411b0e3cec8e78a729efb433c6628ed9145a40041ee8d011fa6315c0bb8ffd001237548b24ed9a00228b43e18adf15ba2bf476c86e10386324c7fe81771ef936368678cc507ba34046c690ef1a2e28b48b290ef145a2b7c56e8f7d0dc143be8678cc507ba34048008d8d21de350c87f8fd2a1df43bc52f8a2d13ba40ec6588bb7151e290c75180871f7a3c8c17a80bf1e623d3c5cb83b9200228b44ee90ef1962297c5478a431d46021c7de8bb71e460bd481d80bf1e623d3c5cb90df142e340c72c8d6b0692308427f8d4718ee31845f5817714fa2f0c7308c0f178e38546108d4b1a8e13fc62f808d1b72409c7468b432171385674489211f1a38545ec4f4f97d62edc53e8bc31c7e44cc16581411f923e5c7a785e7202a3b7c7448aa5154607cc21b90d71e4e189416f8f36a1df40045168d8d0f8637f40048dd51a9d36368679001145a27746a58d4709fe363461390ef02ee13746fe86d9142e35ac72c8ba121122f445f68be11b7232ac867900109fe351c8448bed1b722f845e88bd31b1a43bc6fe86d9145a13740bb8c2713ba33141ee8d011a0e16e477c8fd3229633848a68cbb1b5a361c62f81330cce2d7c81f8a7319f23184626837922ae35ba655cd43223e2e5c51e83491cc21ca472d8c0f181a04347568d872172050c5ad8fdf195640fa844d0cf1be2363480090ef1bfa33141ee8d011a9628b44ee9089225a3f4c6698e53001233cc81a8c831fb633845af8d070b722eec5218a17174239646b584dd14fa34547d388dd028238447e48f5b0112237c6278e39198a0f746808fd31a8e13fc5678eff17d22de467c86331b7138e669183d71c7238bc67c8ab302b6337c6cb8b271fbe35ec65d4fa794fa3332729cd4b18ce00dc5678d22a11329f451689dd1c36394c8444cd3a19e13fc6a58d4718ee361c6c6900121de37f40048cc314fa33141ee8d01225a3f4c66990071c223e9c6e38d22a2af3e344a850efa19e33141ee8d011a0e16e46ae8ceb21de363451689dd1c36455c83a8ce1197a37c466283dd1a023f4c51689dd147a29f46a58d1521c23ca467c8bcd17a22f848834cbda112433c8008c27145a2b7c56e8cc507ba340468385b917c232f47ff8f410db145368679001145a33141ee8d011a0e16e46a384ff17da2f846dc8cbb06921a140868e5aa11328f453e8bc3151e2eec3948ec5191242243e78f5b229a3d72883d1071e3e337a8abd0cf18ad36368678cc507ba35a48678a7d145a27745e18cc507ba340468385b91aba33ac7ee8d8d219e28b44ee8bb7200205dc52f8cc507ba34046a384ff14862f54043911f1f7a3f4c7918c61017e31dc5af91571be233141ee8d011fa628b44ee8bb714fa352c68a808d19723d6487d51579b7230a481f91569b1b32c45ca8f4b1a862a3c5218bbb1fb6386c67087291a0a05047088f5d1eb6016c7628c890f9e45367f58e169a0b433c8008177145a33141ee8d011a0e16e46a384ff1c7e32ec1dc8c4d1bd236e2626ca2d069240046108cc507ba34047e98d4b1a8e3ffc50b8e591d8204346c390b91eb2364a8a5cfdb190628b44ee8a43229637c466283dd1a023f4c77c90011bfa285c5d080091baa0ddc5168da118c605dc2108d4b1a2a351c6268d4d15ae40d47e7910d220240240928cf91c3632bc6b1823522f20b4c3ee8d04a29733141ee8d011fa63be48008dfd142e2e846d08c6309ba452c51689dd1776290c7ed8c83200237f450b8ba11b42318c0bb8cc507ba45340ad8d8d1c363654539872918be0bd47168e82a29733e48a58a2d13ba290c7ed8c8320023684631834f17061c947ca882d1c35452e65782eb229639047ca8c5f0aa241247564e41a00237f450b8ba1145a33147208b83945a27745218fdb190640046d08c63198a0f745c18d771c36301c540872914e60bd48094f959fb6) (ReplayFast.packedGroup 6 0x3dcc62883191dce358a66ac4ff1a96351c81d8f630d7a36e468a8a9919be30d46e58d4d1cca3f3c55e8cd51a96351c6a68d151cca3f3c55e903b1ec6372c54c8cdf13aa13fc35e8db91db233141ee8d01148a2b34627800b210a2c1470880891a1e30a46c68def14d633e42e087c31bd635645928dec9a1f30d466283dd1a023b646878e8d164a1b9c0028dd51ad6429c6c68def14d6357c67c4cd593ba33546fa4d759a5e3b6266acc291b1937d666283dd1a0227748618d8d19f2406425d8df4959b2b347a98f511db22adc52a8cd50e5a227c693508589761bdc8424dcb95063b644ea8dcb0112384428a8ef49ccb40ec7328507073e3d8a732ced90bbe2a0c55b903b1cca198c7b183d71aea3fd277ac9bb1506406a732d03b1db2177c55b8e651ec62a0c1eb8d751fe939965418ed9156e3d7c5e9903b0bbe27546ba80371c0b14547024f8799e23be466283dd1a023e1c26e910d1d5a33e46038e64986f3d547ab8cc507ba351c76c84ff186e30cc5398c77214b002c5df90a49adf3d547ab8d6f0a0a316477a4bdd998a0f746a38ed909fe2f7461b8c3314e631dc2258f5e9c4f0be46a58e8d186a42e255eca7f157a2f946664d8f8dc2003c6c78ba1164d406661490a69e6b1af479a4efd9a963bf480c82ef1c4e277277ecefd1a4540661da858905de295466283dd1a02341c2dc8d5d19d6294c7ee8ef720322c7c51d88dd1bd140666f98b57076a3b64522852b20322f5a8e7cd6b239d3ace5418eb2a03346bc77c8cc507ba121c6ff90189c4f352c68a8e270c663f3c6f98a9919be2d6c00e8487081e317c76c852b148a0ed466283dd1a02341c5f68a7d18262b6428a8fd711ba05046dd8c531eca3d6c87e8bc91c862e5a77ecdf3076a3b6455b8a8317da3bf280ccd4b1a2a18cc7e78487198a0f748d78ef914e621ec1da8d011a0e409c7c3907519c232b453e8bed18263f5c6dd4e279db214ac52283b517ad28ee4068a3a97af29f45f6900702823f247ad88df17ae2b526c6ccc507ba34046538e0d1b192b5675e8ad51d013bf677e8d4b2002348c71390191a9633cc76c8cc507ba34545fb8cdf05de30e45bd8e81123e2f5c5fc8fcf166229cc77c90c3148a14ac7ad501982824062598ccf30b122d5c43d9027166242b40cb880d22e245fa598ced9148a14ac7ad4e2791be3f2456c4efd9a9640046918d150c663f3c00e8487081e317c5ab8cf31fae314c87e8ed9198a0f746808d0721523f6c6418efd182636ec5cb8f8f12623704165899311ba2f247b28e26a1fb331487e8ef9182637ba87ecc2307ba29cc6578d2b180e00ec0b88eaca15333141ee8d011a0e16e46708ca719762af47c74c5398a633141ee8d011a0e2e546588fdb215236ea7ebcd4b2002348c68a86331f9e0074243840f18be2d5c6798fd720a243f43448fc91f1d3f5e76c8cc507ba38d436c8a17174234ac5398fd71df2350c86191af1962291429589bf1d5a401c5e08b309a5730ec43d9032a1fb3b6466283dd1a02341c2dc8d5d19d6309c82890fd132637044988bc91c85414666283dd1a02341c2dc8c27184241425fbcbf7034e2f12516cbf707162f126c8c5c11c3529666a58a58a19f04cc6874c57a19e315a706d0cf1c19329e8678ca6a25b433c89650b3a19e42ca856d0cf215937c66c88df09f9f3f3c6f84d07a19e341a7a3d0cf1e8d3ece8678fb29683433c5a04cdf99be37c25ffd0cf17fd39568678e549a87433c6a14defa19e37ba6ecced9198a0f743338133171d3ad66f88ed91a963454627838b1d6a376466f50019be2433c27f8d4b1a8e33cc8008db907ae3b6455b8cc507ba340468a8a2d1a560f5c76c8ab72076177c6ba90069a573f3c69580891c22401a695ccd71c5e05fc44f87471a56328c56e8adf1dda46fc00486d9142e37547a08ba12116447c8868cf89947351c69582f91db233141ee8d01235e33e466e8ca31ad229aa516cdf1219e352c68a8ed9156e33cc1eb8a2d19ae177c7e78d471c5e34ac3a384ff200236e466283dd1a023eac6f88d4b1a2a3b6455b8cf307ae28b466b85df1f9e38bc6a3874702fe13fc8008db9198a0f744ee8a45200e05047e58ea9176e3d6c54484bb0dee2e3a544cdf1219e352c68a89dd1db20e2c66f8b5b189e351c6958c33198a0f746808a891be2352c68a8ed90716337c5ad8c4f186633141ee8f33237e21ec0048b8f19ba3f9a544cdef14d633e42e08cdd19913aa68678ed9198a0f746808d070b7235746758fdd19623d2c6a18e1b1df233e453984bb10f63aa42cb87051baa2ed48678ab718ae3be45448a7319ae30ec44f903320b6358a7d5d1af19f212ec66e8d69194e38346c64eeda19e3b6466283dd1a0237bc5358ca319f136366708d1120e935a66198c291d1a00146b58e34945b02247089006a0030f5c76c8ab70bca38bc0448e11200d3b668678ed9200228b456f8add198a0f746b48df12002352c68a8d8d1f9e28b44ee842102ee3ff400483771926330c46d8eed1f562edc5f5906f1f92179c75f8df1145a27747d590011a9634546c68fcf02ee3ff40048cc31dda41bc0a08bb714863d6c6278fad1f4a375c8c68d469d7f3dfc7578c4318be3afa6b4cd691a523d0436c4fab9be23eac8008d4b1a2a36347e781771ffa00247d68fa506ee28b42108c2f1bae27746a38b951fb6)) (q (ReplayFast.packedGroup 6 0x3ab4805903712ae29cc77c8d4319de2d5c6588d290012330c5d1500b99e6247c17790291dfa33141ee8d011a6a33e45398d43195a402c6f44de7a35e3be467c8eff1bce2f7c539907717f22efc6b78c61149e330c8124bdf9872352c6ba8d2316ae3bfc4ab8fe30afa2e8a7a8ccef196140de7f38fe3001215f481b4ead9eae3b648c4891f05de352c6ba8d231dfa33141ee8d011dfe34d467c8a731a8632b4835900b99c223747e48fdb19de237c5ca900b16f634a46038b9718be285c3428ba11d593d4e6a58d151db240ec5168cdf187233cc1778a451aea348c8148f531ea23bf45ab8abd198a0f746808a5517be3b646a590291a2a40ec5168cdf19e60bbc77e915b20de2edc61c8ed9148a352c6ba8d2316ae3d6c6278c43149d2f7e5ef8d4b1aea348c61c8b5719e633141ee8d01182a2f6c7b18c2720a22374658802f1eca350c7218ef919f22f2477f8ad697bf38d45ef86d916ea34ac8198eff171e318423b8cf90e5a1034693810b190d310e7f288c4a0df308476c8d4b1aea348c61c8b5719e633141ee8d011dfe34d467c8d4320de32b45cb88dd19c224c41658f6517023f2c6218525142a29cc6cc8caf10f610840bb85771d8e409a8adced91a9635d46918cf31dfa2d5c66283dd17be2dd477f8d351f9629cc695915b0db23f825bacd4b1aea348c5ab8ba297bf0bc46b58e34a05340ec6a58cf31dfa35d46918b57157a33141ee8d011a0e345476c8d8d1b7637bc4ee8ef919f2291477f8e25145a337c2c482ef187630e4796cfcf1bd214547cb8f2d18a240a46a58d751a463bfc0ad87ed1d36031c67a8bdea05332c45db8fcb1eb629cc627887b205130ee4ee8f5719e633141ee8ed9231229cc61d8cef1962056c464895716ea0cec0638ea115e234fa677ccef1db138966a58cf31dfa33141ee8d01157a37bc67c8ef91a0e36ec6c68d751a46345476c8c15182e38945ed8c17182a352c6ba8d2319e63bf466283dd1a022af46f78cf91dfe3b646c689dd148a3be46838dbb16ae34546118b97132624c47c788dd1f923d9446f8e4317962f2456a8e9518be247c7e78fcb1eb629cc43d8eb49c4b32c47128fcf19df33bc7e28a469c4b27745db8eff16ae2b5e76c8a45198a0f747e58f5b14e621ec1e88eb4a07705046f44f639f1e4142677c91f19dd41be6a18abd1bde309c8378cb09aeb351c76c84ff156e35d44b48f6319e640ec6a58f6319e60f5c6ba896902822a0c76c8ab7157a33141ee8d011a2a2b5c01b8e251c5e177c3a38fcf235a33e48378f8f19b946b676c8f6319e62adc6ba8969006e38940bf8ad702822af48378c86a07736e43418eb29ec735d44b48a831db2352c68a8d4709fe31dc7b186bd0d0640ea7b1cdb91ec6351c6c38d7502822a0c55e91ad198a0f7477c8d7512d22a0c76c8ab71c2233141ee8d01163633e452c84bb1a9635d40a08a83006e38146a38d87117612ec7dc88db1d5d381685c8c351d1a2f6c7024e119ac6227c37d803719ad46b66a18def185238d450b803720de3e3c6588b9705f224448d68c569ec73f3c2ef89d51bc92c6e76c8d7512d22a0c55b87471376275466b4c879a8646bc6f7912d1962386c71a8c87211540ee6ba896915063b6455b89d51c5d35d601b8d7515063b6455b903b16363d8c1eb8e2f011238446c94b1b9aea2a0c76c8ab716362f4c4ea8e2f011238447024b1b9a96351c5628d8709fe2c6c6dc8d151cca3f3c61b8d751db22adc66283dd1ebe31842259065178a0e2c0d390c3210a3be480c8bdd1d61419683280891c223bd427f8d4b1a8e2c6c6dc8d1519be30d476c8ab71aea3d7c2258c61158a361c61b8c291cca3f3c66283dd210a3ac48534ef58a2a3bd2758cc29142e324c68188db1c762db475850659aea2a0c76c8ab713aa38ba58dcd751db22adc58d9064a00330e47014b1b811238446f44c379aea39945418ed9156e2af46a384ff1b1a27745e18a45186e36e43418b1b17da400463b8bf317ea385c7af844b1be602247088fc31f8a41bc74a8ebd0c963b2a6f9ca83156e0b7c7174b1b89fe351c61b8db90d0635d476c8747163602247088d92986f2af46f78ef91b1a277466283dd1a02341c6dd8d751db230dc6f98d4b157a33141ee8d01194e33846c689dd1bde341c6dd8d751a2a39947e786e7000a34647c380371db21d1c58d80891c22364a7c3ccf9097629647c38ed913ba29145db8f5b189e37aa7c3ccb118563b645228f869be737cc6a58d151cca3f3c6ba8a831db22adc25d8a591d1a30ac658803720de275464c4df399f21d1c4dd8b1b011238446c94f879f0e41d256bca8317b600dc8004d75806e35d456b8a831db22adc6f9874719ae02247088ff49be735d46f98a83200213fc6a58d470bca36e468a8e651f9e2af45ed8cc507ba34045f08beb19ba33e46a190c3235e37bc5cb8cb10d0a0be46a6833b1926437a6a6ced9148a2f445ed8cc507ba3ab46038b8f1eb533766198cc507ba34046838ed919ba12ec746800519e235346c68dbb172e32c4342815b1a8935360028d6b1c6935d601b8d75157a352c68a8e651f9e351c6a6903b1ec6372c54c8cdf0a2a13fc35e8db9186a275476c8cc507ba340466a8a5919f234d48618def148a30a480c8acd0012285c0058b8f1f5a39b46819085160a2bec71d8b8b11ba31b45b58b6d195e) (ReplayFast.packedGroup 6 0x2ca46058e350db2285c6498d031c763a3416a8b431e8a380c57f8add196e3c126a3d0471a8d32de5948b0721de05dc1bb8cb708424022819cc3908ee40ca5efcb5b03d2409c7ef847717bd29c627e850714e12afe6a38abf145e2e348768d8a973f2e7c85c4d758d822e7c85c4d4b9a96351c6ba8d2319e62fa45278cc3157a361c5ab8ba2957b352c6ba8d23051a293c6618d4b1aea348c6798be91dd62d5485c4a4f99e600243738a4f185238d2527ca4f1a9635d46918cf317d22af466283dd1a02341c68a8ed91b1a36ec6f789dd19623be46158e271b723f3c62f8dd90cce04cc67c8a730ade109c7e58e78949f352c6ba8d2319e62fa452790c316ae2e8a861cd471b0e293c6a58d751a4633cc5f490b916aa0a347754a4f957a293c6c689dd176e3b645228cc507ba34046838dbb1a9635d46918cf317d234542be90c3182e30945cb9133189e0e2c66f8b551fc5430e4628d03157a293c6c689dd176e352c66283dd1a02430c6798d151db236e462f8a7d17d644946898cf91d1212ec0438fce949f33cc6148e3519e6352c6ba8d2317d200246618a4f19e630a450b8d030012330c6a58d751a462fa46a38d87235e3a3c61a90b8a35f352c6ba8d2319e62fa45b590b916aa3baa6dccd4b1aea348c6798be91b71430e6a58d751a4633cc5f48abd1bde30a45f590c318be46bc50b8d031b7146be6798c291c69430e6a58d43195a33846ba8d23157a37bc8618bb7225a46bc6798be914fa344c6e48e891b3218b48df8e1b0012124c6ea8cc31e222e8a6dcce8d186a42e2679ccf3028213fc6a38de91b7133ce76c84ff1a96351c6dc8cf318ee38744ee8f55171e35d46918d15148a2aec66283dd03d628b466f8b55214a305c7ad90a5182e13fc6a58d471b723b646798c77157638744ee81eb145a37a47e488df11ba3d9428a8d1519be2fb45c78d751a4630b47e78bf51b0e33141ee8d0117e630847908f8d1a6a33e46a18cad19622e5c67084431d02317c0ea8caf03f22e048db8d9897e7429460b84ff1a96351c6dc8ed919e631dc55d8e1d13ba07ac5168de911ba35d46918d1519be2d545f68b8f17ea2fcc55e8cc507ba34046838dbb1bde32c489290d719f236cc77f8c4914c604045ed88949eb729cc77c8d4319623e345db8d351eb63bfc6278fe31f452e063e0852517013e3627f8d471b723b6470e89dd1bd23e34522852b17763c62790cb551dfe298c7d150a589fe352c6a38db91db233cc63b8abb1c3a27740f58a2d1bd23f2446f88dd1aea348c68a8cdf17862fcc5228bed1eaa2e3c6168fcf17ea361c55e8cc507ba340485285fd17763c847b08db3189237042218e8118be38342578da91926236c7574e0d9c1a37bc8548cf91a3a378c6c850a59c3a2b7c56e8abd198a0f746808f4120ea1b646708e35194d3d567aa8f5721492e3e6a58d151db213fc6a38db919e631dc55d8e1d13ba07ac5168cdf18162fb45228bc317ea2fcc55e8cc507ba34045c78ed91c3a27747e58d4b09fe351c6dc8cf318ee2aec0f58a2d1a2a337c70e815b1a9635d46918eff16aa13fc6a38db919e6361c55e8cc507ba33245aa8c271b3533266f78ef914e6255c61e88c919912e3e5c78e1d177627725c7cf5b1ec214ac5c78bc719f230f46038def1652309c60f8e349a3b340477c8cf91a3a29ca60fcc1f142d30b655d8c2c9c3b13fc6a58d471b7242e40f58bed1a9635d46918abd1b1a2ca48d78cc507ba34045aa8de91f92237c70e8eff168a33e47cb8b71184e380c6db4e1d9a9635d46918b55157a36348d78ef909fe351c6798c7717ea361c66283dd1a02341c2dc828d1b363bac60b8c27184215f45b88e1d1fc6338465d84431d020af42078a7312ae33e27cbcde91f2e0f640f58a53198a0f746808d070b7235746758fdd1dee3b6452a9125081e2c7c4068e7a99e707ac6a58cf31dfa35d46918b57157a33141ee8d011a0e345476c8de714ee2ae466f858905de30e481d8d8d1b7637bc4ee8ef919f23bfc8358e2518763cb2835c1411bd140ee6a58d1519e63b646ba8d231dfa33141ee8d0120763bfc67c90c320d605048d78f51184e3ab47e78d3516ae34a436c8d2b1f9629ca7a8cd4b1a2a3b646f38ab919be35d46918cf31dfa33141ee8d0120763bfc67c8d43218641ac0a091af05de3d446588fcf20de456a81dcd4b1aea348c5ab903b17452f7e43d8c30a077352c6ba8d231a2a3b646f38ab919be30e46798efd16ae33141ee8d0105e215f46b58fe3189e40ec5ef8d2b19f23f3c62b8d431bfa3d4281dcd4b1a2a3b646f38ab919be30e46ba8d2316ae15f48198c6105e235ac66283dd20763be453990ef17f233141ee8d011a0e16e46ae8ceb1a5241cc6f48bb91ade050281dc2f11ad643bc62b4de79a9633cc77e8cc507ba34046f390c31df233e481d8a7317be42e281dd03b1a96345476c8bf9178a352c6ba8d2319e63bf466283dd1a02379c8618cf9207630e45fc8eff16ae293c2be90331fc631846278bbd1add2f1666f8a191789379e6a58d751a4640ec6798efd16ae33141ee8d011a2a3b645168cdf1872379c6a58d151db240ec5168cdf20523d5c6798efd198a0f746808f531f9e46248058c271ea2350c77c8a7317be33e2805d03b1eae3b646a58d151ea63f3c8c48a2d19be30e46ba8d2320522d5c6798cc507ba))) (q (q (ReplayFast.packedGroup 6 0x13dc80c80091baa3ea455f8a831fb6320c56489d519ae43b41a28e1b17be45ec65487c31fa62c745768dcf16e52be65c68c7f16b60f5c5388d091c6a1b64695903f08ee2d227bccd47081e30fc83f8c7e96933f4c5218d1f06f23c5a5efcfdb1906386c57e917a9f37142c5cf50ab947a2f0c0bf8ab721552d1e2858b59174530c66848b1913b93f7e00281e9186a142c5aa8c311fbd30660999043173d298e61e8a629bdf30646f74b4b96962d1c6058b29185238d436c8a171ad63e6c6818e8f1d1a1ecc5ef8c29168e2d2c71a8a171a063a3474787b316522d247018adf06ee3de460586d915f200247368b3b05f204cc6468f41084236845b68ff71e9235dc81f8aef002e206c77286b91e8535de6158e3502ee35dc6948a17181a019c72c8ae31aca00147474bdf97be3d246128f450b52302257bcaf715093aee75d8d4a977f2efc6a5510f99e6443a583cb071a953cae7958d4a9e6b33cc79a4b17962e352a8a3d1471a9529c66798a709d6733cc7594d3799e634da537caf714dd364e57b8d92a1cb43946a54fd19fa2352a7c4cf891a9530fe5f48c3ea0ff33cc83f5123a246352a545ca8b1a95380657b8e009f1f2bdc7c750f9a1f2352a71fcaf71c7d45fe57b917e96032c048bc4f0796023c1a5d9cbb31a9547468e88d4a9aa7354c6a54b0595ee2c1274fce9f1a9545268a48d4aa287450c6a5501799e6405a855d0ab1a95454e8a98d4aa0fb2bdc83e4ef995ee38fa78bcf171a95418e8318d4a9e373c6c6a54d3b9a763be2539ca731df13f4e7e98dee9caf395c6f74de995ee37a26b1cd631df133e667c8dee9d573aac6e450799bde41e46a54ccd95ee33325becaf716f9388e5f48e229bcb33cc6f24ccb95ee332a80dcaf720353b165808ec4a00f2bdc8034b7b97d22dea744ceab1d1139c66798e7099132c046444e2f99e638ba66bccf319ad43b64dd85b30f8e33cc8768cd7156a2e345498a971ba52d6e5ad8b9ea0032bdc5824f0380123c0c8004f4796aa3d1a789c28d1e2542de41e8fde9e031b045b14ef99df237ba53fcd4b148a0e2c5dd8f169bdf37bc5f28a7e9a4700dc6914c17982e3c02608cc11216d31fe63f8d1494ff37bc57b8a7f200e2aac65b5047a08e467a6f7cdef225a360c6408d4318ae352c57b87c302ee437c00486d9142e37547d48e591a9e45946548cb1163a2c945248aed15d62fac71f85cb1fa237ec5cb8c4f18ce30847608e6116a2303c7f38f46a1bf2bdc86f8e3f172d44b65808af71a96360c8968e1b15023f3451e8d431902361c71f8c891d8a2e5c3a787cf1846401480d907d179e2f446338a9f1bde29ec5078f1704b6313c694902f05e2002450b8ba31cb22b8c5bb8c0f1fce337a7e6caf71602352c6c1912d1c36361c6408d4315023f346f78e3f172e0d243428e5b21be002436c825b142e39645718aa1147a1ca46078c2721022f0c82a8c6717262bdc6a58d871b0644b46408d431c362a047e68def1c7e2e5c51e83490d0a396c86f80090db2096c7d48a17174239645718c0d1d262ba4550905518ce303c1bb8c5723662eec78b8c4f16d229b453d8a0f1fce2a525b4caf716f92e4e5c9874f0f9e2a3c5dd8b691e4a3c5c53d8c4f1fce337c6f882f915792a565bb8cde9543352c57b8cc3147a2a6c5508a951f663c5c4be8b4f0f922f4466c8cf71ce6348a536cd4b179e2f445368f170b96313c5b58b511f0235847a3505595ee364a7e6c4091c3544f67558d4b1502354c5db8a3d17862fbc89e8e89057a3f3475d4d83a0aa360a6c3caf7225a350c70d8e01196141566a1905496332c046a58bbb14863c5c5e18a8f0e523c6c5408c8916323b1286dc4bb21b52af667b8d14a17f352c51e8997177642fa60ccd4b18323f4a73ad0ed16e6233c73a4edd9f12352a7dfcc350d823efa63fcc7f1b152f7e5a48b4b168e40fc5ef806f1db931fe63f8c7a949f00240bb8ffe97d30e046a54cf390ce352a876c7871a95411e4d98d4a95ef05146a54eab844a352a580c7091a952bfe57f8b011d5545ee7ed8ac91906459470d4d299ad634a27f5cc291c692a165f28a8519993aee5478a810e1232247628f1b0f9e3c947f58eba977f2efc51e917a9dab351426e907495eb309c71a4e999c3e41d25ffcbff15fe3a625ffcdd517fe2bd457b8ed49613001467886e7161213746a24d579786352c3848fdb151e290c6418e1b1bc62a0479287cf1d893c0e5ad8fb297e32fc42108dfd001237546a750ef95be2b7400490ef1e05456668a8fce98ff2d8463f5147810e451a65acc21205d473e8e790ee9e5720341d68f2a9903320465a912d22b12b267ed8c8315914206342825b2102437a858cb5d0dc228740e18cf51b8a40cc7c04d379a6634dc8588d5718f532de6a5814514fa4012811cce11a9605148114b699a96051453e8bed200946ce8d98d4b14862eec5b4906d196146ce82a8d1096d30ee41a485d5184236846fe8e5b00121b6450b8b6d1986396466c8b691e8e303c5aa91b29fc72d5485c4f399fb6295c5cf8d331a8e34545bb8c350a16362c5aa8c7b051a3bac2be88c51e723f8c6818c3120da2e52583cbb7017e021c5218f1a984b30940868e8ea0db352c0a28a7d20d930c68218667026630c2584cb09160e2ffa57ccaf915ea3d0a5a1c6e719862e7c5aa850b174538ee6148b9f186a) (ReplayFast.packedGroup 6 0x12bc55f8b5b173e345468083dd159227745218bbb1e2e313c83a84af157e30e47f28c671b252bbe56489dd14862eec78b8c4f15de108452b8d151a020f746998fa508ee2afc02e8f0b19ea2c146e28b769d4f02d428f821d1d4e11dc55f805d1e113a9e7538fc7024a31527e3cbbb14863f1c78b4da59a1230c470d87251b4a423c6f48abd1c4204cc5bb8d1f21f209146dd8b97006e3e3a7d2cea70b2e132c7d28fad1cda3b1c6a487ad1dc139c668083dd1592277483a8a431ce244045df8b011a3e2dcc603854b041204948258b9ea2032b2421084dd14ae34cc7ed8c831c361c946d2910105f2003c0e18eb3174233d45bb8c171b8a42c45a68b669ce32b2421084dd14ae0f747ed8c831ce230c45ac8e1b0e4a2bf460d8cc1143a003c0e18ba119ea30447a186b91de12c1e68a8d0107ba2c1c5cf4aa39fb6320c70d8ac913ba2e545d98aa31aad37966f28c7e960f295c68a8d0107ba34cc7ed8c83159241d45838dd5191e386c68c8c311bc61fb40ad89dd1776290c89e8deb189e3c5a89eca571a2a34041ee8d331fb6320c5649075160e37546478e1b1a3230c46f187ed02b644f419d8a2f0c323efc69b4a2f94ae345468083dd1a663f6c6418ac920ea2c1c6ea8c8f1c3634646188de30fda13740ad913d121a39b47d68a2f1b162bec210915f151e2dcc74d87dd18a21f5473a8d0b18c625847bf805d18f537ae6f58e9d107a04645bb809f16e534de6f58e9d157a319c41e811916ee2dcc79a8d36991f17042498ed6960f41d452b8d151a020f746998fdb19062b244118b0720ea323c7ed8823159244348368b94960f287417f913d1862386c2e084931dad44f683a8ac9221a378c2e084931dad378e7ed8b951592277454d8c831c36378c5d98c4f227a2af436084bb1bd5323e56489dd1776290c83a8a571a2a34041ee8fdb190634246188e1b176a323c5838fdb19062b2468a8d0107ba30c470d88230b8241d452b8d3309ba35143338de915792c1e5ca8087160e3c6c5c68c6116b630e48134a8f8d8237a455e5185950627548874d539592354c4ee50bf959242fc4ee4d159fb634545649075230a2a3c7bb8d8f1a0e423c53e8ef922b22e5c6dd907d17ca411a68ad06d1729411e0529046a30b3f6c6418e1b230a2e545478f771592277458c9159a2b245fc6f48cf70cce33e2547ca8f22fe33e2547cd8f1592277483a8a43151e3f6c68a8bab172a442483a8d8f1a2a3ddc56485c1092627745dd8a431fb63c5c6278edb001e2e846968e1f1bd62e548a390591f9e45646b8883d224e2dda884d10919363f425d5c5c10926387c5d58eda9a2b3f6c6418ac91c3646145ca815b159227747ed8c831c363ddc6c78b191f9e416468a8b7d1ae22fb467b51859b1e2b244ee91d123093dde6c78ac920ea10847bb84dd200e056c3f6910d067624347da8fb71cde38fc611833f06923dfc7609009095e40846b88b409c7f3f6c64190751eee2b246c790070fda369470d8a87221a208c68c815b13ba2eec5218d071c7e3a7c5cb8be51b75401e8bf8cf89eef3f6c8368b94a30b3f6c641918499372bf42e08c4f001e34b450e8c9b0dc23ddc53e8beb200e45246338a7b1b02230408c8c549b1f2b244ee8fd31b1e3e2467c4d8f9b1e3f6c8368b949b1f2b2483a84211fa62a3c7ed8c8313ba13740ad8d8f0fda44344118171121a2e846ea8cc31f5a39b47378afb151630ac5da915f1c3629fc78390ab1ac62ddc1ee8f9b213a3c4c7a38cda951741d46c78ac9221a208c7d68afb084239b46ea8171176a457c53f8de9157929fe7ed8c831c363f4c52b8d3307ba3c1c6b1515f824a457a6c7cac902b63f4c83a8d071fb6320c6c78fd31a0e2a3c56489dd150e29fc5458dba94ff2b2461883dd13ba42fc7e78bbb14863be453f907921563c5c5cb91591be223245bb8c4f184637a467b8f9121c5363e70d8d8f1592056c4ee90e51f9e32a40078ba11c06387a6c7cdbb1952363c77c8b969c0737a43338abc9dc33b8462a4e719a662d947388d089c433e6c7104c2196aa2ca4610902f0db2380c7818f49168a366a747c82f0a623a3474787b31ac92bfe57f8f409ce326ec27e8e71156a31fc2c48a709ce32a0c80b8e71073e31fa759cd471a6626ec83f89d518fe34dc7598c3f0bca0bbc53b83a11e56388c78b8e489f3f3e7c5648edd13b93e7e7ed8f9f159227745db91429f3f2e54613907502ee3ffc36c8ac913ba2eec5218f9f1a8e295c1da8b17159227745dd8fdb19062b244ee8a57165242647558b95184e38d436c8a1717422d8462f84870c663b548408d090e4a40c483a8e1b20be36845218b01024a34ea5b0cfdb1d562e546138e350db2295c84c8b5516c2367455f4b1796ca41fc69b8b8d162e2d6c5b051439f3e351c8a18eab16c93e7e6148ac913ba3f6c83a8a4317763c5c62786dd173e30d47cf8b9522862d947cd903796aa40da7cfcb9f186a391461481771ffe285c6818f9f1fb6320c5648bf11b42386c61882f91c7612bc8408d6696c3295c84c8a2f1b162b244ee8b6118f60bbc5bd891f1a1234ac8198b489d57295c84c8b55159227745f7840f1d123aac3168d991486021c78b8d0906f243bc6ea8cc317be3bc47e9828d1a3e473c55f5143959227748a18bb714ae34cc4dd8f7914ae30a456489dd1a662be45628ab5157e)) (q (ReplayFast.packedGroup 6 0x329c6704d079a02341a67ccd0119f12e566808d070b722e546ae8cea95bb364c6808d070b722b745ed8dd51bb52b7656e8c9315ea3574675906d20e5375668080091baa1b642b78bb519f12f6e5ed8add192634046708d070b722d725edc9dd17b63404697817718ce2ca454c8a9d0ade33e4605917f18523ffc0048a171f66340c61a8e8d0b0641e2605cabd19ee337c6918c0b1fc6330c7fe4dcd9d1a37346198c351e9215947d94cc380121b646618c051e852f6e6808ce11a0e16e45ed81771fa52f6e56e8c9316bb32d45374fd39a023f4c68385b920da2d745ed8c2716fa357470d8ceb1fba3d2a5aecd010ade33e454e8c671ffe002436c8fb316ba3c045688cf71e92366c6914d019a0245fe1ee917f1bd2351a6edc1771bb545fe670917f15ee32b47f58dbb1caa2b246ba8b9f16c615f45a38b0516c93fae5648b0516ca2e7c7f58b46a16742cc36c8e3495932b245828b6495932b246f48d4695932e7c6708ac918563e6c656917f167630d45aa8fdf1ad6426c684904316aa3e6c3738cc31745410e8218c190cce33e472a8e57191a347c747902f22a636ea84dcac91686426a564cce1195a45fc5648e55173e31bc6658dba95932e7c53e8ac91a12436c5ed8ccc95932b247cd8c65206e2e7c5aa8f3d1dd62e7c1468abf16aa3e6c5318b9f16aa30d46328f9b1fca255c6d2857d1745298e4628ba29dd73bac5319023199628ca79ecce1206e32b48bf8e55199636ea6d2cf3d1b49298e61a857d118a330c79e8a631a0635f46129025157d40de5cf8c6f98522ca47cd8c6f1676302c61a8b55206e366c55f8f45167640bc6108c9316b53d167478f451da2239c6044b5b95ba351c5ad8c29149e2e7c81f8d471f362c145b24feb85e235ac7f55153848a454a747c57d228a3a3a5cacfdd1e962e545288d111a4140fe61481771ffe285c68186d9207e3cf46198e8d1fce01bc5a584bb15a235f256ecadd15be3c12670cce115932b244ee90751fb6320c5e18b191c352f0e5e18ac90e4a32a45e18d150386324c57a50759786345483a81c319262bd283ad07515922f0c3928ca8a0eb3f6c6418e1b20ea2b244ee8a3d1dba418c8c14a3d9592277451e8d1517863c5c62784dd200237f46d08a171ad62e845df8bc31a2a37f40048cc3159236844ee8a3d20023e7c58083dd1ac634040928fd31f9e45545bb4bbfa30606fc5df8ac5221a4264564510d87ba340467c815b221a365c7e78df116ee2d5485b4bbf978634546fe8a171742002456489dd147a3c5c62784dd20022efc0df8a731592277468a8bc3177e37f450b8ba10db2295c6188b8d173e44345ad90331cad29ce1ee8d0119f2056c8868d971f9e37c45bb8b55107a3f9a8c1cbc3159234546d0918314e62b1484c83dca3072f0c68a8dfd142e2e8436c8ac914ae29cc1ee8c31171a44345ad8d2b2305426684c8c30a307347c67c4a73978634545648d0114e633e40ad91829787400456489dd17863f6c6418b95176e290c5d98fdb172a400468a8ac913ba2bac6998b77157a30a471a80091baa330c57e908b164a39c42e08def174634047cd83dc9767386c3168bb31502354c78d8b1919123b146ab8aa30fba2b4c7f68679038e167c5df8eba9a67295c69983dd1a0241d47ed8b951592277473890bf0b8237ba575cac920ea124c68a8fdb172a27745758fdb172a2fbc0468e8895d739c42e08aeb160e2bf46f781771a020f747cf8d091cae464483186d906ee459468f8f7f164a34ac84c50bf95922c1c57ecafd22c92c1e68a81c3192605dc6ed4e71959241d468a8ca90386324c0bb8ddaa117459456451919a2a464483a5099895e2afa68acfdb1a2a41b45ca4e89959227745db80871d113d0e7a186b91dd5345668a8d0107ba295c84c8d331bd22af461a8c2b153a422c6848e71160e3f6c6418ac9217e386c3928a8316ee2d547cd8e2118d63ce47ef8c07158e3e0c6788c8d20ea2c9c7474c6b95921c9468a8d0107ba295c84c8d331bd22af461a8c2b153a2c1c6358b551f36388474c8f391fbe04cc5638cf1191a3a4c7474a838bbe2a0c4ea8de5156e177c80b508b9a2a34041ee8a571a6639c47ed8c832116386c5438a4516123f6c641908b1c3639c40bf910e948b2ddc68083dd14ae42645aa8fdb1906386c56489dd148a34cc5be912320c62fb46278d1f187a2af2584cd151a020f7452b8d33161207ac55e4f1797763c5a584ca571a2a34041ee8d33006e2ddc52b90991686426a845cd151a020f747388a571a66422c5bb8b9f156e2b243928add1612461444f8b73059a3b5c0078dd51742165c54189d51c5e31fc6998ac520fe38cc55f4c7f98fe179455e907505f2387a719c8bb1c662af28c2cd151a020f747388a571a66422c8c28b76a21f39c48878aad20352c266338683157a30ac61a82f91d1a00142988b0919e22bfa845ca991592422c6ea8597038633d43708f75001e345468083dd0e4a2c1c5cf8e4516aa3bc483a84dd092643a4849901f111228c274ccac9208600146788e98987b30f4615850b219d39c65838e7122fe395a6d2cd7d1da139c65838d151ce2395452b8d0107ba34cc7ed8c831592277483a8a431b4a345452b8d0107ba34cc75382f91bd22af2753cd1520ea2b2421084dd1a020f744ee8ea720ea2b2426e8d151a020f745d08d4515de) (q (ReplayFast.packedGroup 2 0x2b7468385b919f233dc55e8cdf153a364c6918c2119c133e66c98cf917422b7457a8b9517d629f46664cf98ade33e25d0cd931742341c2dc8add185242cc6768e1b1b26319c7008b950cce338465a80090db2285c6818dcc974315bc67c4af598522bd419086670012285c5d08bfe99c329bc6704d019a02) (ReplayFast.packedGroup 0 0x1bd22bdc6808cf919ee2b7454d90b895bb)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x10004040000010000040181051000000000040480000000040400820420000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10004040000010000040181051000000000040480000000040400820420000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
    exact eq.mpr (j19.mpr trivial)
  have b17 : plus l z d 17 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 17 = true ↔ _s 16 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 16 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j3.mp) (eq.mp a))
  have b20 : plus l z d 20 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 20 = true ↔ _s 19 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 19 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j17.mpr trivial)
  have b23 : plus l z d 23 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 23 = true ↔ _s 22 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j4.mpr trivial)
  have b29 : plus l z d 29 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 29 = true ↔ _s 28 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j5.mp) (eq.mp a))
  have b33 : plus l z d 33 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 33 = true ↔ _s 32 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 32 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j10.mp) (eq.mp a))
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
    exact Bool.eq_false_iff.mpr (fun a => (j8.mp) (eq.mp a))
  have b57 : plus l z d 57 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 57 = true ↔ _s 56 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j6.mp) (eq.mp a))
  have b78 : plus l z d 78 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 78 = true ↔ _s 13 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j18.mp) (eq.mp a))
  have b80 : plus l z d 80 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ _s 15 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j9.mp) (eq.mp a))
  have b81 : plus l z d 81 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 81 = true ↔ _s 16 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 16 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j20.mp) (eq.mp a))
  have b84 : plus l z d 84 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 84 = true ↔ _s 19 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 19 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j16.mp) (eq.mp a))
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
    exact Bool.eq_false_iff.mpr (fun a => (j7.mp) (eq.mp a))
  have b104 : plus l z d 104 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 104 = true ↔ _s 39 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 39 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j15.mp) (eq.mp a))
  have b117 : plus l z d 117 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 117 = true ↔ _s 52 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 52 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j12.mp) (eq.mp a))
  have b121 : plus l z d 121 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 121 = true ↔ _s 56 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j11.mp) (eq.mp a))
  have b128 : plus l z d 128 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 128 = true ↔ _s 63 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 63 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j14.mp) (eq.mp a))
  exact peel_all [8,29,34,41,47,58,66,103,106,114,156,160,162,168,175,176,186,208,234,242,256] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b14,b17,b20,b23,b29,b33,b51,b53,b57,b78,b80,b81,b84,b87,b88,b93,b104,b117,b121,b128]) rfl
