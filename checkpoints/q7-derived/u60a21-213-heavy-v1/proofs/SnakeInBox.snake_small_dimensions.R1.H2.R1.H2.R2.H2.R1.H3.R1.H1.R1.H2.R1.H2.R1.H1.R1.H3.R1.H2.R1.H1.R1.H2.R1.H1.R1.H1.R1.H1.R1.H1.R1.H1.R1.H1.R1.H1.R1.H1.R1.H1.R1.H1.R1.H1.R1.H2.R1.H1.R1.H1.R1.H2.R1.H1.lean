import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 42334217674757)) (leaf 98416693764227)) (.fork (leaf 453979579121) (leaf 56498907))) (.fork (.fork (.fork (leaf 4538837) (leaf 53975463)) (leaf 139104127393965)) (.fork (leaf 4473335) (leaf 96210421899279)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 693292363247137775041065943048)) (leaf 85214231765019)) (.fork (leaf 53008689) (leaf 4587991))) (.fork (.fork (leaf 17044108140551) (leaf 172)) (.fork (leaf 1228113899115955198964373258352) (leaf 990405230067978467210733617168))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 46734412161093)) (leaf 120407194820635)) (.fork (leaf 4587981) (leaf 4522489))) (.fork (.fork (leaf 435992208065) (leaf 106115691372703)) (.fork (leaf 4555201) (leaf 1025081454921766890906921844766)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 713101823203226734181224775704)) (leaf 4210991)) (.fork (leaf 4374813) (leaf 47782756376))) (.fork (.fork (leaf 4424109) (leaf 68725987057741)) (.fork (leaf 54303183) (leaf 76424849481731))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 58219437)) (leaf 58006419)) (.fork (leaf 106115691372719) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 58384767)) (leaf 4522389)) (.fork (leaf 861672762837928402911926845516) (leaf 54712833)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 120406926254107)) (leaf 1049843277800734667185996464168)) (.fork (leaf 4235779) (leaf 4473271))) (.fork (.fork (leaf 4506083) (leaf 1010224360840251973481186525208)) (.fork (leaf 940910596906454227163330347068) (leaf 52642485))))) (.fork (.fork (.fork (.fork (.fork (leaf 4588023) (leaf 53332287234073)) (leaf 122608365592731)) (.fork (leaf 137997233119323) (leaf 4243757))) (.fork (.fork (leaf 62127843418129) (leaf 85221614641283)) (.fork (leaf 101716973658265) (leaf 16084238292916330507)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 140200551833759)) (leaf 118209782210711)) (.fork (leaf 437334549187) (leaf 53328528793617))) (.fork (.fork (leaf 130307497500845) (leaf 42414448713)) (.fork (leaf 68725718556749) (leaf 4243741))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(monoC true 30 11 (by decide))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 91, 107] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 16084304263614980227)) (leaf 4588031)) (.fork (leaf 105014032031895) (leaf 4522487))) (.fork (.fork (.fork (leaf 4506097) (leaf 4489665)) (leaf 58384669)) (.fork (leaf 119307280507029) (leaf 1138976170883411369896697168012)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 53762445)) (leaf 134705544077493)) (.fork (leaf 4325729) (leaf 54319569))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 139103053717709)) (.fork (leaf 132507057627309) (leaf 119311441764563))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 125908377215173)) (leaf 121510330736837)) (.fork (leaf 4530727) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 4309357) (leaf 70927023808625)) (.fork (leaf 48934106505241) (leaf 140200686117023)))) (.fork (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 119311441666201)) (leaf 54122937)) (.fork (leaf 1158785629363652716749034520660) (leaf 70926889607277))) (.fork (.fork (leaf 53565813) (leaf 46732801155093)) (.fork (leaf 457066963705) (leaf 66524279136309))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(monoC true 8 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 649)) (leaf 140202833862815)) (.fork (leaf 1124119076801860423673539772486) (leaf 4456897))) (.fork (.fork (leaf 4325757) (leaf 57269049)) (.fork (leaf 935920755438411884356153589818) (leaf 56629748359175)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 130304812884013)) (leaf 4555235)) (.fork (leaf 439213826761) (leaf 472235418401))) (.fork (.fork (leaf 66526426882073) (leaf 4235779)) (.fork (leaf 822053845287203943693542785036) (leaf 70926621089889))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 69823216607263)) (leaf 931005867666333555936184696888)) (.fork (leaf 4522451) (leaf 41743278143))) (.fork (.fork (leaf 43756789853) (leaf 1168690358751333830316596461656)) (.fork (leaf 66527500755017) (leaf 762606125262424593148619816980)))) (.fork (.fork (.fork (.fork (leaf 4571533) (leaf 85218258296859)) (leaf 4260129)) (.fork (leaf 69826572574823) (leaf 460154348287))) (.fork (.fork (leaf 58384665) (leaf 4555183)) (.fork (leaf 48934106603603) (leaf 4538849))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩,⟨⟨(endC h 11 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 53328528744465)) (leaf 911196408632676376074215096368)) (.fork (leaf 1178595087991454503741959667804) (leaf 1188499817268455153417690808416))) (.fork (.fork (.fork (leaf 42817151055) (leaf 138003542139035)) (leaf 46440415236)) (.fork (leaf 85214097530891) (leaf 455858856691)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 643)) (leaf 653)) (.fork (leaf 131403384741935) (leaf 4456937))) (.fork (.fork (leaf 55530505183301) (leaf 452771472107)) (.fork (leaf 80823433846787) (leaf 58384753))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522399) (leaf 1049843277800703140339202981928)) (leaf 58384685)) (.fork (leaf 4473267) (leaf 136904298930389))) (.fork (.fork (leaf 4407727) (leaf 4506063)) (.fork (leaf 138003407855771) (leaf 136904298930391)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 57432909)) (leaf 136901614280857)) (.fork (leaf 464449839883) (leaf 58384719))) (.fork (.fork (leaf 69827243728991) (leaf 4473289)) (.fork (leaf 58186665) (leaf 53286355050))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(monoC true 26 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(endC h 38 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 15971647750865510403)) (leaf 693292364427837485998026178568)) (.fork (leaf 100617059377319) (leaf 134702322065461))) (.fork (.fork (leaf 136905775456473) (leaf 435857973953)) (.fork (leaf 30238247673863) (leaf 4555259)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 125909316690019)) (leaf 95115071070253)) (.fork (leaf 25840603750407) (leaf 4538829))) (.fork (.fork (leaf 138003407790235) (leaf 62128917192783)) (.fork (leaf 615) (leaf 131403384938543))))) (.fork (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 1208304440598833875863278780520)) (leaf 461765157637)) (.fork (leaf 58384725) (leaf 4440549))) (.fork (.fork (leaf 140204578889951) (leaf 136905641074869)) (.fork (leaf 56628003266567) (leaf 70925010280481)))) (.fork (.fork (.fork (.fork (leaf 4555263) (leaf 7129)) (leaf 31339772813337)) (.fork (leaf 4407711) (leaf 48933972287513))) (.fork (.fork (leaf 4489697) (leaf 66528306044981)) (.fork (leaf 4587977) (leaf 87421577420827))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)) (by decide +kernel)),(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 3, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 64, 16] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 4 (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 70926620893241)) (leaf 45501833335)) (.fork (leaf 4473321) (leaf 70926889590897))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 140204577906811)) (leaf 1119161876109595754168954421316)) (.fork (leaf 112711552868493) (leaf 4342045)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 53332555702301)) (leaf 1109271653573455062324326301760)) (.fork (leaf 1143928535577249675705230868558) (leaf 125906229502117))) (.fork (.fork (leaf 95111044505613) (leaf 66526963769417)) (.fork (leaf 4424161) (leaf 85222151577731))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 69825364418639)) (leaf 629)) (.fork (leaf 99515801968661) (leaf 734096635537178628))) (.fork (.fork (leaf 673482905652448230117843501064) (leaf 55827081)) (.fork (leaf 4506055) (leaf 478275953455)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 4309321)) (leaf 4440493)) (.fork (leaf 118208171548823) (leaf 452637237995))) (.fork (.fork (leaf 107211712913411) (leaf 1158778375661147563935220793428)) (.fork (leaf 4506061) (leaf 4489713))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [64, 44, 28] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 99509359386645)) (leaf 53332555767885)) (.fork (leaf 647) (leaf 4424081))) (.fork (.fork (leaf 55450203) (leaf 812149115899509319876720771140)) (.fork (leaf 130) (leaf 4440541)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 633)) (leaf 123709890928845)) (.fork (leaf 53332555767837) (leaf 99513654517813))) (.fork (.fork (leaf 136901614280873) (leaf 140202699579551)) (.fork (leaf 1010224360840251973481320841240) (leaf 443375084243))))) (.fork (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 124806046703747)) (leaf 105015105904687)) (.fork (leaf 51132995575877) (leaf 53328528777233))) (.fork (.fork (leaf 139104664330421) (leaf 127008828055651)) (.fork (leaf 123710025162959) (leaf 140203773255855)))) (.fork (.fork (.fork (.fork (leaf 140204444672183) (leaf 871577492225609516479219892256)) (leaf 136903762026697)) (.fork (leaf 105015642808479) (leaf 62127843434569))) (.fork (.fork (leaf 51407077454) (leaf 128107668906121)) (.fork (leaf 98) (leaf 4440571))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 15 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 68] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 1178586625400023222798062420060)) (leaf 139103322218701)) (.fork (leaf 4571573) (leaf 140200551833775))) (.fork (.fork (.fork (leaf 455724622579) (leaf 103916265447477)) (leaf 463241732871)) (.fork (leaf 96218744217647) (leaf 693292364427837482149534138376)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 119311441272983)) (leaf 55958169)) (.fork (leaf 132507192107241) (leaf 901291679798411096616602468428))) (.fork (.fork (leaf 59930162520133) (leaf 125907840344261)) (.fork (leaf 4374791) (leaf 4473337))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 55040553)) (leaf 46843117578)) (.fork (leaf 136905641205941) (leaf 58384765))) (.fork (.fork (leaf 122606218076303) (leaf 113811198828687)) (.fork (leaf 101716973494325) (leaf 4489647)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 66528305913909)) (leaf 132506789159081)) (.fork (leaf 4506093) (leaf 4211027))) (.fork (.fork (leaf 96210421899303) (leaf 136903761928345)) (.fork (leaf 53331750395977) (leaf 1257824460501553204927940493436))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 140204578889967)) (leaf 4440573)) (.fork (leaf 44535388905489) (leaf 134702322573365))) (.fork (.fork (leaf 54696447) (leaf 24740957888517)) (.fork (leaf 101716972740661) (leaf 72019286777859)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 29139004465157)) (leaf 250)) (.fork (leaf 4211071) (leaf 440556167885))) (.fork (.fork (leaf 134702591025205) (leaf 681)) (.fork (leaf 24740152582149) (leaf 57072417))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 4473303)) (leaf 123709622509769)) (.fork (leaf 1247920940039705221736103870584) (leaf 886434585716887172541300916262))) (.fork (.fork (leaf 476933612333) (leaf 69826975162423)) (.fork (leaf 665) (leaf 55974555)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 54499815)) (leaf 25839664226311)) (.fork (leaf 68727597867061) (leaf 467671458581))) (.fork (.fork (leaf 4374801) (leaf 110512261177481)) (.fork (leaf 1168690358493065901385463300184) (leaf 4211019))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100, 124, 76, 44] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 2163392811492445440261135065858036871672676356)) (leaf 56171187)) (.fork (leaf 4210971) (leaf 131403384971311))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 4407779)) (leaf 4407803)) (.fork (leaf 136901614297269) (leaf 123709622395033)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 69827109511223)) (leaf 4596271)) (.fork (leaf 69823216672815) (leaf 62127843418185))) (.fork (.fork (leaf 4571561) (leaf 4227441)) (.fork (leaf 4309265) (leaf 65427989127267))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 4243781)) (leaf 47833655336967)) (.fork (leaf 140203907735727) (leaf 463107498759))) (.fork (.fork (leaf 4588009) (leaf 15976151900248694787)) (.fork (leaf 1163737994057491022556762914902) (leaf 931005867666333557035696324664)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 1129071441495734758279226654792)) (leaf 53331750412365)) (.fork (leaf 52212482138) (leaf 50467438656))) (.fork (.fork (leaf 67626206978075) (leaf 58384695)) (.fork (leaf 4505993) (leaf 438945358537))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 139104664461493)) (leaf 1138976170883411369896697167948)) (.fork (leaf 457201197817) (leaf 55530236715013))) (.fork (.fork (leaf 56630687899719) (leaf 851768033450220264447797690392)) (.fork (leaf 4424105) (leaf 100615985504407)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 70927023824991)) (leaf 452368769771)) (.fork (leaf 4588017) (leaf 51132995575837))) (.fork (.fork (leaf 136905372803241) (leaf 55777923)) (.fork (leaf 68726792233005) (leaf 56154801))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 443777786579)) (leaf 4407799)) (.fork (leaf 117111747322053) (leaf 1178595087880760525202285363292))) (.fork (.fork (leaf 94018647187587) (leaf 132507191861423)) (.fork (leaf 455456154355) (leaf 4506059)))) (.fork (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 458677773053)) (leaf 470758843163)) (.fork (leaf 4538777) (leaf 54155709))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 136903762043081)) (.fork (leaf 128104447402121) (leaf 4325753))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 105014032031887)) (leaf 4309253)) (.fork (leaf 4358513) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 53598585) (leaf 56924943)) (leaf 54680061)) (.fork (leaf 16079734143533146123) (leaf 1084492905179650891422031331382)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 140202699514015)) (leaf 53942691)) (.fork (leaf 68727060930605) (leaf 56335047))) (.fork (.fork (leaf 450892194535) (leaf 69825498701855)) (.fork (leaf 69826572574767) (leaf 841863304062557166928214507588))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 72018481422339)) (leaf 1158785629363639204299945443412)) (.fork (leaf 575) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 119311441764505) (leaf 476799378221)) (.fork (leaf 1223161534459014884902752075886) (leaf 4522393)))) (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 4276569)) (leaf 671)) (.fork (leaf 130303739076653) (leaf 4243797))) (.fork (.fork (leaf 42682916941) (leaf 4588013)) (.fork (leaf 4325759) (leaf 43431850270727))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(monoC true 23 9 (by decide))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56628540203047) (leaf 44535522664463)) (leaf 1084509830362490931464203714614)) (.fork (leaf 131403384971431) (leaf 466194883345))) (.fork (.fork (leaf 4374829) (leaf 822053845287149898848545570828)) (.fork (leaf 46734143692805) (leaf 4391293)))) (.fork (.fork (.fork (.fork (leaf 772530199529286403885239697432) (leaf 137997098901595)) (leaf 61029942616163)) (.fork (leaf 122609976598687) (leaf 827006209981051255601953849358))) (.fork (.fork (leaf 57056031) (leaf 475322802985)) (.fork (leaf 434515632827) (leaf 4522495))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 106115557138605)) (leaf 140200686117039)) (.fork (leaf 140204578660475) (leaf 55417431))) (.fork (.fork (leaf 4571543) (leaf 68725718491165)) (.fork (leaf 1059748007188411278803332268172) (leaf 62129856716879)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 1262776220732490710621275799678)) (leaf 970605442699177659059233914888)) (.fork (leaf 123709622509721) (leaf 85218258280459))) (.fork (.fork (leaf 4276601) (leaf 1228113899115955196763739390064)) (.fork (leaf 46732801122309) (leaf 127008827564131))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 119] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20, 12, 60, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473287) (leaf 1242968575382764907675556167798)) (leaf 1143928535060736335292688089166)) (.fork (leaf 461496689413) (leaf 55990941))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 4555257)) (leaf 56630151028807)) (.fork (leaf 4211023) (leaf 29139004497941)))) (.fork (.fork (.fork (.fork (leaf 119311441649815) (leaf 18144022454287)) (leaf 55056939)) (.fork (leaf 124805644050563) (leaf 54628696190))) (.fork (.fork (leaf 4571585) (leaf 698225385127853240133640929290)) (.fork (leaf 58384647) (leaf 40266702889))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 53025075)) (leaf 436126442177)) (.fork (leaf 127008828317795) (leaf 58384657))) (.fork (.fork (leaf 54352341) (leaf 43488321625)) (.fork (leaf 136905372803273) (leaf 140204578824415)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 56515293)) (leaf 34637770743823)) (.fork (leaf 631) (leaf 69825498701903))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 4440517)) (.fork (leaf 827006209981051255601953816590) (leaf 119311307448473))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(endC h 2 true (by decide)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(monoC true 2 2 (by decide))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(monoC true 9 6 (by decide)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(monoC true 21 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 56875785)) (leaf 955748349207967563039883952259)) (.fork (leaf 53795217) (leaf 95110776053773))) (.fork (.fork (leaf 42145980485) (leaf 56351433)) (.fork (leaf 140204713140347) (leaf 53385567)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 110512261243017)) (leaf 96218475782191)) (.fork (leaf 136904298930329) (leaf 1134023806189564056888371396682))) (.fork (.fork (leaf 44964896879) (leaf 4424141)) (.fork (leaf 124801482793059) (leaf 62127843434573))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 4268551)) (leaf 96214716899343)) (.fork (leaf 1079557465668652625655670014100) (leaf 87421577519247))) (.fork (.fork (leaf 4571523) (leaf 55024167)) (.fork (leaf 121509793341517) (leaf 1109252612881106658073752371264)))) (.fork (.fork (.fork (.fork (leaf 4424189) (leaf 33538661785629)) (leaf 1129071441495734758279361364040)) (.fork (leaf 931005867408065628105368862776) (leaf 4571565))) (.fork (.fork (leaf 4473317) (leaf 4276553)) (.fork (leaf 44535388905541) (leaf 4555237))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 767577834835439091427274276902)) (leaf 40669405231)) (.fork (leaf 42334217707533) (leaf 4227345))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 473711993635)) (leaf 87421577486363)) (.fork (leaf 58399683) (leaf 945862961526514563876414799934)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 66528037642313)) (leaf 136905372803301)) (.fork (leaf 911196409186092210184164016208) (leaf 120406925860891))) (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 742796666782183246296282071052)) (.fork (leaf 4538783) (leaf 451026428647))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 990414902064898750246649167888)) (leaf 45631544647683)) (.fork (leaf 827006209980988204657079271438) (leaf 4456873))) (.fork (.fork (leaf 822053845287203943693542834244) (leaf 5218911)) (.fork (leaf 4506001) (leaf 648721082183211673325238550535)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 112713163448397)) (leaf 85218258313243)) (.fork (leaf 4456905) (leaf 54893079))) (.fork (.fork (leaf 139105067245789) (leaf 99513654485043)) (.fork (leaf 4407759) (leaf 4489645))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 4 (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 53332287348821)) (leaf 4555181)) (.fork (leaf 4489679) (leaf 44025258081))) (.fork (.fork (leaf 4563499) (leaf 55433817)) (.fork (leaf 583) (leaf 137997233135739)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 464584073995)) (leaf 58384743)) (.fork (leaf 4489725) (leaf 43354087511))) (.fork (.fork (leaf 4538769) (leaf 460288582399)) (.fork (leaf 55401045) (leaf 911196409186092210183895384112))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 62125695688749)) (leaf 4456879)) (.fork (leaf 4243795) (leaf 1119166712108022117865006071876))) (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 440690401997)) (.fork (leaf 871577492225609516479488393248) (leaf 132506789388489)))) (.fork (.fork (.fork (.fork (leaf 4506095) (leaf 1188490447982663666200514658400)) (leaf 455590388467)) (.fork (leaf 713101823203226734181224742928) (leaf 911196409186092210184164016176))) (.fork (.fork (leaf 56548065) (leaf 4522461)) (.fork (leaf 99509627953173) (leaf 61029808201775))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(monoC true 15 6 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(incC true 22 44 7 (by decide +kernel))⟩,(endC h 50 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8, 32, 48, 80] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 461630923525)) (leaf 123710025179351)) (.fork (leaf 123709622509781) (leaf 478410187567))) (.fork (.fork (.fork (leaf 470893077275) (leaf 55531042086981)) (leaf 72018749874179)) (.fork (leaf 458543538941) (leaf 4555249)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 4440525)) (leaf 99513654485013)) (.fork (leaf 45636067449) (leaf 4456911))) (.fork (.fork (leaf 122) (leaf 18143888220177)) (.fork (leaf 56531679) (leaf 124807791796355))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 65427854876743)) (leaf 51944013910)) (.fork (leaf 1134023806189555049689116655690) (leaf 139104127590573))) (.fork (.fork (leaf 16079800114231795843) (leaf 4325657)) (.fork (leaf 4432411) (leaf 1188499817268455151218130681952)))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 51129505521691)) (leaf 1143928535577245169356555534414)) (.fork (leaf 70927023825015) (leaf 124808731320451))) (.fork (.fork (leaf 4424177) (leaf 47245819920)) (.fork (leaf 645) (leaf 140202833862863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70927023824959) (leaf 4374841)) (leaf 439079592649)) (.fork (leaf 4473239) (leaf 4243813))) (.fork (.fork (leaf 51809779796) (leaf 1064700371882249584611865968782)) (.fork (leaf 4497955) (leaf 135805324288227)))) (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 1158785629363652716749034913876)) (leaf 4571537)) (.fork (leaf 69827109511271) (leaf 4440499))) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 693292364427729395758477246472)) (.fork (leaf 66526426767385) (leaf 136904835670185))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276549) (leaf 113810124972175)) (leaf 62128917192777)) (.fork (leaf 70926889607261) (leaf 767577834835439091427274178582))) (.fork (.fork (leaf 4407775) (leaf 4538755)) (.fork (leaf 52883652708) (leaf 4473305)))) (.fork (.fork (.fork (.fork (leaf 54139323) (leaf 136904835899561)) (leaf 4456945)) (.fork (leaf 4260169) (leaf 679))) (.fork (.fork (leaf 130303739125805) (leaf 757673105447744466510940487698)) (.fork (leaf 1247920940039705215139034103928) (leaf 79724190736521))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 27 0 5 (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 822053844696854088489839919116)) (leaf 57088803)) (.fork (leaf 53205321) (leaf 54483429))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 112705378295877)) (leaf 4522465)) (.fork (leaf 70926621089897) (leaf 43433863553039)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 66524279119897)) (leaf 111610833232003)) (.fork (leaf 66526426865689) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 14844413698051)) (.fork (leaf 1129071441495703231432567619656) (leaf 26))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 58384737)) (leaf 4522491)) (.fork (leaf 68725718556701) (leaf 89619526868995))) (.fork (.fork (leaf 62125695672337) (leaf 62128917192781)) (.fork (leaf 70926084153425) (leaf 4227401)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 4571567)) (leaf 871577492225609516479488393296)) (.fork (leaf 29138736029701) (leaf 226))) (.fork (.fork (leaf 55614063) (leaf 70927023743087)) (.fork (leaf 135804250415255) (leaf 55630449))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(monoC true 3 2 (by decide)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 40] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 123, 75] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025212121) (leaf 457335431929)) (leaf 1005271996146377638875499642902)) (.fork (leaf 58203051) (leaf 4587993))) (.fork (.fork (leaf 4489723) (leaf 4391281)) (.fork (leaf 4424129) (leaf 1158785629216065251710269030484)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 54843921)) (leaf 4596271)) (.fork (leaf 53332690018337) (leaf 66528440148023))) (.fork (.fork (leaf 112706183635021) (leaf 124805778268291)) (.fork (leaf 767577834835439090877182820374) (leaf 66526963769429))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 1010224360840251973481320742936)) (leaf 673482905652376172523805573128)) (.fork (leaf 44) (leaf 4440469))) (.fork (.fork (leaf 4374809) (leaf 472369652513)) (.fork (leaf 473846227747) (leaf 43891023967)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 53332287348761)) (leaf 123710025162911)) (.fork (leaf 4506031) (leaf 136905775325399))) (.fork (.fork (leaf 54663675) (leaf 4243789)) (.fork (leaf 464718308107) (leaf 14844950634499))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 67, 91, 107, 11] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)) (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 53331750395921)) (leaf 443509318355)) (.fork (leaf 1010214688548219814063071363096) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 841863304062557166928214392852)) (leaf 4211047)) (.fork (leaf 53959077) (leaf 56695539)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 4465183)) (leaf 42336097181701)) (.fork (leaf 44535523123217) (leaf 4260121))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 26941189365777)) (.fork (leaf 54532587) (leaf 53332690001999))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 5021876)) (leaf 4210999)) (.fork (leaf 48051224604) (leaf 4456929))) (.fork (.fork (leaf 106115691307167) (leaf 4555191)) (.fork (leaf 48933703852101) (leaf 48934106603545)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 132507057823917)) (leaf 139105067180253)) (.fork (leaf 95117218521101) (leaf 134702322327605))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 70927023825007)) (.fork (leaf 66528440279095) (leaf 67626072694811))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(monoC true 22 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 4563499)) (leaf 136904298930377)) (.fork (leaf 4571529) (leaf 451160662759))) (.fork (.fork (leaf 42334217805837) (leaf 4506089)) (.fork (leaf 4555177) (leaf 92919001391241)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 4538845)) (leaf 911196409186092209084383756336)) (.fork (leaf 99509359501333) (leaf 4505987))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 53746059)) (.fork (leaf 139100905971885) (leaf 1143928535577249675704961974350))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 58039191)) (leaf 66526426882133)) (.fork (leaf 14844279480323) (leaf 4334095))) (.fork (.fork (leaf 99513654485029) (leaf 990414902064898750246649135120)) (.fork (leaf 437603017411) (leaf 466060649233)))) (.fork (.fork (.fork (.fork (leaf 4506029) (leaf 657)) (leaf 89620063739907)) (.fork (leaf 1188499817268455153417153937504) (leaf 475188568873))) (.fork (.fork (leaf 47834058006599) (leaf 62129856897103)) (.fork (leaf 124808194449539) (leaf 43435608825863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 53221707)) (leaf 52822711)) (.fork (leaf 623) (leaf 133))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 585)) (leaf 125909315919971)) (.fork (leaf 53332287348809) (leaf 53689057392)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 43433863536647)) (leaf 101717107974313)) (.fork (leaf 57105189) (leaf 812149115899473287231209766920))) (.fork (.fork (leaf 48453926946) (leaf 117110136316053)) (.fork (leaf 123709622493385) (leaf 1049828770395719859609753681960))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 1247920940039705221737177874552)) (leaf 4588001)) (.fork (leaf 57662313) (leaf 470624609051))) (.fork (.fork (leaf 57285435) (leaf 54335955)) (.fork (leaf 4325725) (leaf 70926620958809)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 1228113899115955198962762645616)) (leaf 56138415)) (.fork (leaf 120406926319643) (leaf 1247918824308831417896466317432))) (.fork (.fork (leaf 4440533) (leaf 4440451)) (.fork (leaf 99517413531813) (leaf 4522453))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨(monoC true 25 9 (by decide)),(monoC true 9 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 70927023808609)) (leaf 4587989)) (.fork (leaf 1242966761957119472988094644342) (leaf 39192829977))) (.fork (.fork (leaf 4358521) (leaf 1178595087991454503742496538716)) (.fork (leaf 56908557) (leaf 95118829920301)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 47380054034)) (leaf 841863303177095435342177665044)) (.fork (leaf 53823291506) (leaf 29140078338053))) (.fork (.fork (leaf 40132468775) (leaf 96217938927759)) (.fork (leaf 4522421) (leaf 4243717))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 812149115899509319876720754696)) (leaf 4473241)) (.fork (leaf 1049843277800734667185862017064) (leaf 51272843340))) (.fork (.fork (leaf 48934106603593) (leaf 827006209390692394298373619726)) (.fork (leaf 4440461) (leaf 101717107974297)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 931005867666333557036501762104)) (leaf 1084509830362490931463398277174)) (.fork (leaf 1228113899115946189564484649072) (leaf 131404458745903))) (.fork (.fork (leaf 7194383321030331514884) (leaf 53401953)) (.fork (leaf 52229017165851) (leaf 1218209169838954549289179250796))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 4538831)) (leaf 4260193)) (.fork (leaf 812149115309177476872504115208) (leaf 66526963769431))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 4456849)) (leaf 4268551)) (.fork (leaf 655) (leaf 4407683)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 57629541)) (leaf 56892171)) (.fork (leaf 443643552467) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 467805692693)) (.fork (leaf 80814775779332) (leaf 50064736314))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 4440501)) (leaf 454248047345)) (.fork (leaf 464852542219) (leaf 4342033))) (.fork (.fork (leaf 56367819) (leaf 4522391)) (.fork (leaf 70926889525345) (leaf 53331750363153)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 62129856897071)) (leaf 473980461859)) (.fork (leaf 56630687948871) (leaf 116008879808643))) (.fork (.fork (leaf 123709622493337) (leaf 103915459813421)) (.fork (leaf 53778831) (leaf 1138976170440675999679115264076))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(monoC true 23 7 (by decide))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129454243881) (leaf 577)) (leaf 4530727)) (.fork (leaf 4522423) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 4588005) (leaf 4243739)) (.fork (leaf 58384761) (leaf 42280214599)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 62129454243913)) (leaf 599)) (.fork (leaf 57613155) (leaf 38521659407))) (.fork (.fork (leaf 119307280507017) (leaf 43085619283)) (.fork (leaf 812149115899509316028228730888) (leaf 45099130993))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 53331750412305)) (leaf 58383297)) (.fork (leaf 50601672770) (leaf 53188935))) (.fork (.fork (leaf 53926305) (leaf 1109271653573446052925511303232)) (.fork (leaf 635) (leaf 51132727140421)))) (.fork (.fork (.fork (.fork (leaf 44535523155985) (leaf 106115288703129)) (leaf 67626341195803)) (.fork (leaf 53331750035473) (leaf 1143923699357457876775989264462))) (.fork (.fork (leaf 4243837) (leaf 18143888236557)) (.fork (leaf 58384717) (leaf 72019286745091))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 108] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩,⟨(endC h 37 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 4292973)) (leaf 66526426865737)) (.fork (leaf 822053845287203943693542834188) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 47832447000599)) (leaf 4301323)) (.fork (leaf 132506789388457) (leaf 4374817)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 4456841)) (leaf 53332689952847)) (.fork (leaf 56187573) (leaf 5014111))) (.fork (.fork (leaf 4424185) (leaf 5021748)) (.fork (leaf 4391241) (leaf 139105067032699))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 68727732084829)) (leaf 4358525)) (.fork (leaf 1168683104938148213610415063128) (leaf 62129856700463))) (.fork (.fork (leaf 4325659) (leaf 96218744414255)) (.fork (leaf 105015105871919) (leaf 673482904471784551806394269704)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 99517815234611)) (leaf 4505997)) (.fork (leaf 4588027) (leaf 4473299))) (.fork (.fork (leaf 140202833862871) (leaf 56711925)) (.fork (leaf 54494462076) (leaf 70925010329693))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 4571575)) (leaf 639)) (.fork (leaf 4276505) (leaf 47830433718279))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 122606218076311)) (.fork (leaf 55073325) (leaf 48930482233367)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 836910939368709853920291733522)) (leaf 802244386511814691661852196868)) (.fork (leaf 128106594902153) (leaf 139104933028021))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4522493)) (.fork (leaf 4309361) (leaf 1163730740281207899548793618518))))) (.fork (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 4366867)) (leaf 1188499817268446144018875940960)) (.fork (leaf 95115071037453) (leaf 24740957921293))) (.fork (.fork (leaf 106115288719541) (leaf 38655893521)) (.fork (leaf 139105067245805) (leaf 39058595863)))) (.fork (.fork (.fork (.fork (leaf 673) (leaf 70926889590881)) (leaf 53582199)) (.fork (leaf 18143888236565) (leaf 62129722662957))) (.fork (.fork (leaf 136905775554777) (leaf 4276487)) (.fork (leaf 54876693) (leaf 46574649350))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 44] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 118] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 127005338443943)) (leaf 53331750412361)) (.fork (leaf 673482905652448238364382035976) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 4243787) (leaf 4473257)) (leaf 4506085)) (.fork (leaf 473577759523) (leaf 127008962797667)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 4506057)) (leaf 4456953)) (.fork (leaf 58022805) (leaf 55810695))) (.fork (.fork (leaf 49796268086) (leaf 62129722466349)) (.fork (leaf 72019286728707) (leaf 139103322218709))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4260209)) (leaf 822024830477183337389646970892)) (.fork (leaf 990414902064898750246514917392) (leaf 95119232573485))) (.fork (.fork (leaf 4587983) (leaf 1183547452611514839356069757022)) (.fork (leaf 458812007165) (leaf 85214097530899)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 4260113)) (leaf 4473301)) (.fork (leaf 110511187435657) (leaf 432904823479))) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 66528037642343)) (.fork (leaf 57645927) (leaf 107212249784323))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4587997) (leaf 1109271653573455062323789299776)) (leaf 4325661)) (.fork (leaf 55528894341157) (leaf 139105066262651))) (.fork (.fork (leaf 767577832769376733023948816406) (leaf 673482905652448238364382052360)) (.fork (leaf 4243835) (leaf 713101823203226734181090525200)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 437468783299)) (leaf 53332287332425)) (.fork (leaf 4432411) (leaf 140203907735759))) (.fork (.fork (leaf 44535523156041) (leaf 69827109511255)) (.fork (leaf 5014110) (leaf 140204444672215))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 4555261)) (leaf 70927023743073)) (.fork (leaf 53332689936415) (leaf 57252663))) (.fork (.fork (leaf 4440523) (leaf 1247920940039705221737177612408)) (.fork (leaf 68727329169461) (leaf 881482221023039860632889884708)))) (.fork (.fork (.fork (.fork (leaf 96211495673899) (leaf 980510172086854270676569718796)) (leaf 69826438291503)) (.fork (leaf 62127843385361) (leaf 4465183))) (.fork (.fork (leaf 4473237) (leaf 4571545)) (.fork (leaf 134705812644067) (leaf 454113813233))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8, 32, 48, 80] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xea403e4b1981b61e7258bc4b7034d2c56483862696270c8c3b74b11906e15ba587c24d0d6d2c362488a58961705e452c4b09906a2962583c56914b12c161228a5896071abc52c4b018c0e146257fc6070cc52bf652c83bb0b01281e5038a5895f7132452c4af98372296257bc36114b12bd60118a5895e723dc52c4af18c3e2962577c31514b12bb63b38a5895d7121c52c4ae982de2962573c27d14b12b9652c86db14b52b8e52c81a514b52b8652c834514b52b7e52c890514b52b7652c862514b52b6e52c86990b012b6652c83c70b012b5e303807695ab161c52c4ad38c0e23fa568c60709d92b3e303843d06712b361bf8a5a9597011452d4ac9918a296a563c5e914b52b161728a5a9587296c014826a92fb25f452d4ac19116296a55fc7d114b52af62748a5a957729643148a5a957329641928a5a956f1dc452d4ab594b6124c52c4ab394b605ec52c4ab194b620e452c4aaf94b61ae452c4aad94b20f8c52d4aab94b602e452c4aa994b6170c52c4aa794b60aec52c4aa594b6233c52c4aa394b608fc1354aa194b61a9c1354a9f94b6096452c4a9d87da296a54dc0bf14b52a664528a5a952f174452d4a958596296a549c71d14b52a4630381ae951f29840864a8d8e1209da545ca590e760d843c085a100222a26199846694a3294426b82a694eb0c6c4e289c114e21a9445384ef125a29a42f38a7508892a16533848d112202bc27788bf14ad2a1e3e485cf092e2a0c27a83df150e294450d8a7905aa0fac153832709ae091c089814715092a1e14f836b054d2a162cb8a7a9507286c2988a7c950308e43518a0b141e1eba53fc531143a29f63728a7b930e0dca53cca4d11d2268c4d0822b02ca184c5294a7792aa29dc4a88a7104b529de4ec88a694eb201c1d64a73920225442b1825a94e30c6c35284ef117e276c105892894bb1b8c3834925906e15bc12f492990ba24a449189250fde111403f84069253292c3d080dd0dbe01fc3f78929088929be5338a6f091a224427780af14b929be533848d015e253c12d4a6d8b76299e0e88a6b8e7a082c42e8a6914d624944948a6694d729ac14086770e7a0b8410588a700fe26f42224a6b81ba101c3d08a4b12461fba534c9271256299e52587ef14cb1b7c3d04a63853e0dac1ef4a6187ae0c6c079869111ca1434062884501ae1e5a52fc3ad0889297652b89db117e1114105807e94b3216c52c4a5b8b1e296634783be94af276412d894d114d29561e7899f0d39294e1e78a370d39294643d8a4f9042293647483029497181c2844a498eba1292523c1690949291641284a49487136c2524a418386129251fc36f094928f60fa84a4947712941368192947312943c78192946f129419e8192946b14042c04a3383c21602518c6530b0128be1c88580945b014c2c04a2b91b61602514c7330d95289e1ff86ca944b034c3654a238c6e1b2a510c6cb0af20fe250fc6cb04ba0fe250ec6cb01860fe250dc6cb11520fe250cc6cb0e3e0fe250bc4a50352032a50ac4a50692032a509c4a5002a032a508c4a51212032a507c6cb0da60ce2506c6cb07f60ce2505c6cb019e0ce2504c6cb0f260ce2503c86d0b0128161b6858094071604017826a94031604458826a93ff16042eb826a93fb1604166826a93f71604393826a93f316040f9826a93ef160432f826a93eb0ce404b86ca93e70ce443c86ca93e30ce42d586ca93df0ce414e86ca93db118406549eb828a032a4f4c80d0195279e29780ca93cb084406549e38cfa032a4f0c0cb11421e2a4efc0cb058e1e2a4eec0cb08821e2a4edc0cb0fd21e2a4ecc0cb0a061e2a4ebc0cb0dae0ce24eac0cb08020ce24e9c0cb01aa0ce24e8c0cb0f320ce24e7c3190b01273619c848b0195272e19c81750195272619c85610195271e19c811b0001271619c87df0001270e19c84fb0001270619c81d9000126fe19c864b000126f619c8389000126ee0e48192937300cc0c949b7916a064a4dac5db032526ce1698192936301ac0c949af909e064a4d6c273032526ae36881929353064c48c84a4934f064c31f84a4934b0cc40c949a38326098425249a1832622b4252499f83261c8c252499d876a09aa4cdc59f04d52666146826a932f1bbc135499580de0fe24c9c85307f126463ca83f8931f12b41fc498d830a0fe24c5c3f90fda1b2a4c4c3f90a0e1b2a4c3c3f9077a1b2a4c2c193022a1e2a4c1c1930fb61e2a4c0c19309ee1e2a4bfc19303aa1e2a4bec8fd04d525ee0a5826a92f3218c13549778b3609aa4bac26b00ce16024b9c58304d525c6135826f0b0125be13580cd0b0125b613584a90b0125ae13581990b0125a6135863d0b01259e1f3878a92cb22743c5496391a61e2a4b0c5f70f15257e177878a92bb1e2c34180ca92b71e2c04480ca92b316743c549578f161bb406549558f1603ac06549538f16130c06549518f1623c4065494f8f160c24065494d8f161d7c065494b8f16120406549498f16110c00049478f16048400049458f161fac000494384d60b6c2c04941827609aa49fc80104d524f6292826a9277080c13549398cde09aa49bc3a504d524d600080790f1524ce000858b0f1524c6000827b0f1524be00087c1067124b60008725067124ae00087f7067124a600085130671249e000839f0671249600080650671248e000884d0671) (q (ReplayFast.packedGroup 6 0x2b643c38b5b12492ea65d483c2992332045ae8924991f2c540814c8d962217944e785a7164632045ae818a99172cac5078a09177e238c5f4cbe9038d3226588897709ca0562643c7ff0da9321611585ac9907281c2bb4c819412282c0ee4c7f846a20ac30e8105082a09dc29e8a87072531f657e8405146a1f1263dc2bf122a288a63cc9ed0ea531de5038751030531d60ae887498e7281c48887d909321b9c4634c71940e1df25e9c3330f092a3616a8bdb03c6055c14780210ab21f2c546869f150e2f4a637ca3714c70f3c53182a697332e643c24c6d82b63122635c15b021631245bf88e29867281c619846e98d3281c23682550932231c633cb97001531965448910986b281c2028c34942b1f2427a8a1507bd311e58d8c4698c71a7c0824c6186a6029a50aca3b1429317e56a87dd0b41285650a899f0d3a0a9c5a18c5d86d608ac14f4c5b959a246a62cc421079215343ac8a5498af2c940ef4c558e2a21aa522ca450a65314e23b8b48983b261c60e4c518d1a03b2627c1cb0ffe2e32626c2a100122692625c7a5092d3126503877c988f1cd43864c459412282c3264c43984a0f7c27a87c894f728745d68a7a98832cac48d4c3f892a067261ec4570da930b659d8c2c98432b642ba84c51842011a61dca83092d30b62ef8c2c98732cf434b4c378a7a1bc40fc4be197c21f2261ac46f18672dfc2bb4c318f2e1b6424e4c2f813e0f3c52685ac985b15444b64c2b94fe125a614c4210d3a309e3ac83c8984b11dc115829f06d60a9a606c40b181a14c2603cbf10a62102c19385cf07d6125c16a87a5180e19fa611c4351406043a5d0c4b517412a160c68a8497b32f6400b4a5194a215aa5edcbdb04ad2eb65d6859698432e041334a5388ee294a60fc89712060a9a60eca1b06e61f2415380e5120619fc44b86469813302446a4c1b818e000c21b8640983309dc60bc4e30cd92e0e57e8a3516161f145c182a3182b0ccc26f4c13886e000a5e4c61d08762f22608cb350c4226dc0dd4c0f87860d4c1cc4c0d854e1f24605c36b17c130261f48b9d1091301e51c83cf054e1f242a686470842240c44b4c058eca0f425a4ca8316920a9a5e7cbcf0145300e05d8c0182460cea5ffcb2913ad2ff6201854303992fee19985c897f31084529c3c90a9a1d645294bf784a216ba5facb250ca12fce199886495a727245694bf196920a9a5f7cb49054d2fb63588706942b28541534beb88d210525f4c6ff0cb52f9e30e8bc897cb094444f4be38c8e19fa5f0c3df09e92e165c2884497bf2bf43e24b7b95b22dea5d2ca510ad62e925eec3ef052e049402e854694b72c6c52d4a599146237252dc3ab0ce6296c08b8a5897b724345ecc287175b051c5d68a51048d2f0e051876517861ed25ebc61d0d3d2f561eb831b052e2ef65de8546979b18745e64bd38c3a0e4c5e8c53d08292f3e3b284970f6a173c346839311ba14f4409871b082a04cc3bd861d00722f3611a838700e12f2e53e877b00712f2611a8070978f0dac527809e978b20ec3894bc38a7a204c20a81330c3a2efc11a827500e12f0624a85fe977f22cc57285d8977b01743cb81250db212741f74bbb87de049402e4bb986a6052250aca39079e298e3e48a4d14c613d24ebc9d7141e28540cd4bb781ca20f25daca8903d12ece4228bb18d22031428688e4975f1b9424b4bad82261f225d5c14917530d4c1954ba7838228125d2c4f50f912e8e59d8408974315f4542c8ab03d6182c1e08a84973f1ed43b24b9d892a06525cdcb5f0c612e6619987d8972f10dc0884b9595b206425c9c12302012e463cb819f0db21e0a5c6cb8d12461fbc2038a6f08361a44472850d018a211406b8796971f269c1d0496d8f4625b414149cb95b6287450d832b0c620afc44d871709b22b3c4e489cb140929c653889d9114d2e3652587a101ba29bc20d869111ca1434062884501ae1e5a5c5ca6d114d2e26348879711ca035c286884501892d9e50389170686226c12884d900162d9a5c3c4ef0d4a096a5c2c0d70f2d2d6e5ad891e97072cac13a87dd15aa04ba5bbc33b16ee062a5c0cb730fb12dfe1a081230fe12df659d8575118d2dee57b878694bf24b452f8a6894af0c6c2f3837b09de1a9452b4b79938224a25bbc83b03452d8e4e78b7516c6210a5bac9cf146a10143884b738666247a5b8c9cf141a28244218b630fad2dbe37f889296db056c3be4b6b822210dc2854b6986a60f0a5b3c77d08f228125b2c83b06812d8e44986ff122d2d8624a84b296bf1bfc0e34b5d8b922d6e199801096b30d0c21b800a96af247c5aac333122129d653a8a5696a722442774a6d917e082a542c4d1150a1ee40bb8a6c950b2a140c3820b16a326fc4944a7d8a6229f25a7c3cf054e29345a6c29f06d52d2e5a1869c969308ac14f836b07be13d43e44b47884215341e74b458396028c3b287b50d1a237445184970a622a0c205832707d60e4c29e84150c3a1a7c0828276968723a43094a4d949a0592527ca4f0131299e0578a6694d71f545354b418c0e205259fc5a505252cf63798418967703bc3db4b39899a06f259bc365004d2cd647d862296670c5c3b54b31891205c2597c8310ab92cb611c86a296570f4c0554b29911216da593c42f02112c961bb803c964722e42f04b2185ba1cda58fc45902792c7610386709637) (ReplayFast.packedGroup 6 0x1c1c2ef8a5c9a5b00dc04f8b0315f212842bf87530452294a656c70713362cdc1c68979146e2bf407086d50aa2056c04f8cad16062bd401b800b122210dc1998ad900060c043c284a1018e15fc11487491a5925be33388f507a222dc0384a6994d234c44a0899b0d6a102469c87bd00e20f4463f87650ffe1bc469b81f90682042c09188170ded29c634e8b4304560a7c60584971146237434687b50eca0c4c1e88d3100e2250435a8d3894d332ac6738707071a29d418d83d7021a0dec4ee8a7705aa314c251806314be13bc65e8a9b12f22c4465c8a87072614f420a8a6914e2271c0c38a1f062623d437880a307a2313c0388ba912de25c45f8896d136633ec0f3832d15212fc65058a0d0df207e408586f707860d4c1958d3795fa1b540ad8cac97531c1c57e8a0b141a102437c81f90daa042c0ad86f7175232b2529c6eb1a59314e6888cab19ce25e44d382c9107a30742108c5314a6125c1c688a311ba1a343da876506260f4469880711336326263ccd11151a32ac3838979162229d418d83d7021a0dec65c89a715fa277453b82d5059220f460e84211962282c5048b2318f2297c18d83d708662c4453a810d06f632e469d86c1066e2c8c5888a7506360f5c086837b197228dc57e89dd14ee0b546588a0b141217942bd801106860ccc21b85c900160774622843b166e34dc34e8b4317e22d143ff86d502b632b263ccc5314a633ac24b838d0ffe228c46e868d0f6a03b41898d3118f22cdc2f2857b16ba193263cc7071336282c506840914ba1ef42a881f9013e042c21d86f71a7a002c2858c79195934f621b85489a772c8c5888a0b14120b7c38a857b16ba077269cc99b10821a541d84d37813e2b04564828b1a0626cc17e4d35962a15ec0088343066610dc233850b10d6279c3a94d3396562104207891a9a632c443338a3519722dc267ecad519f92e4e5078a0915e6312456a834117261132697ca5f09de271c65e8297030d33ae51c847719aa2fc46754d2d943e30e2695cb1b0e1934a658d842c9a4f2c44144857a9a4b307441e871b11ba1a343da87650146072c29186d90f2d348e4888a070aed29fe51787d696ab2d543c24a7b94f60c9c2e783eb092e0b5450a8a7e98ff345c63f81ca9a43244468fc3330d4134761af82349a37114c3da86550d19346659380f492470a044914c758d861c841cd8c749a2f0084536c28f149b055c606c1e317b72f6c05e8327181a0a7c526840b14da14c268acccd0b121e5a5d0cba10f2d344e19383ea9a231804687c08d125f131c546c485195716d4673cce7074632aa666c13914df29bc6668cc9151929b666482d494df28546664ce7807619b41ba8ce6971b2e3433684e3138a09da60bca6f182d2e365c68c179386061a673ccb104ed27064e08c1719cd27064e0827694cb2994537c923083629ba673cb8d14cb26fc0c34a4b94ca292a534ca6919ce249c495805a999f343466784ee9a1b3434536892f125134364968d0b114d32c64e38cb09a17342c68680cb10220ce2686cd0d0f161d840654d0d800220a419c4d0b9a1634340008555067134363c5830d0195342e06581530671342658d82951005341e59f826494bf2de410589c51382179c45f880714be229a682c92314de271c20d81869a072b2414584709a032cdc4344cd1941a28246684cff941a282c59384d299fb2cac5078a0902322c1c3954ca196322b645888ca10f0129864df89290416270c45388bf13e229842198b7b0d8133ee1b487310cc933e659d8b110aea02440238ced0af533de58880110fb215ec144804699eb16241974cc9934626846644cf39636200a533ca6704b52fbe58a821a99bb2cfc23889910c19332e1c68408998b271c13b8cc5020a26844d1869f199629fc66e869d16862fba665cccb0c3933c64f889ef036a2be42504a8581ae2a12677cb3f156a2ab447349d796521e444eb4ced978a068a675cb4505a9326645b8c9899d31a2c570886a99cf0c6c53883d7088a04341d68a57100d33964c2897f1336126c22f4ce3917e14a2538c92d129e29c412d4ce190fa19844b94cdf8e6a0ee266ecc6f14fd336e38d88dc976729dc3cb8bb301e5336634687b4978f2f1c1534b9f81461a345cf4cd7964e282c506829899ab26844d18a5299a710a455685b2993f2c6464f4cd1945e1c42667c94f197a03cc34888e50a1a031442280d70f2d3336298840b064e02f40f18157051e00842ac87cb0e121a7c13b861d1506332e20a84970a7a173c1c9492381ba101c3d087ef1246292a664cbf1198f31bc5a54cc5938e287453d8277064e041434f861d082a14f41c985cf07d6125c16a8a1514f9330e33d83949983138c1004a79884225fc4c189a1134629e452985ad04d2027c5648196997f0a5c24e8bbb9776151a65ec31b0d4a096a605c2a718162a0a65dc99906ae038265cc9db0b4e174c0a08928996f281c3be4cb5941a282451a85910e212d3653c8b4d054d32ce0e5852299632e340c34caf940e20fa656c83f0da9295602f8aaf0ea9293651d8a39045629345a18a549767035c5d94cab97421e5a654c4370685329e34a8ba2994b24e42c9874e99472c444f889ef0af632865ad8786993f1cec5bd4c9d80b21de42994c9b87e62b8c4234c998d2a102264bcb3b145e09544634c95967628bc12a88c69927))) (q (ReplayFast.packedGroup 6 0x338c4914de38dfe1fe451e4de18dfe003c5114ddf8dfe215c5734ddd8dfe13645024ddb8dfe171c5674dd98dfe1ce26ebc6ff02fd375637f85dc9ba70f3452b4dd19242295a6e7c72d171d37360988b8e9b9719145c74dc98946262a6e3c44912e5371621f8d149b871c6468a4dc18a2234526dfc14f12b136f61ce87429b77018c5484db9882234ea6dbc7ad1a7536d60958a3c9b670b3c51e4db1889628f26d7c3a715cd36b63e18a049b570e0c6ba4da9809235d26d3c573159d3696464867e9b4706b441e4da18eca028a6cfc0f3063536761eb810c949711745254b2b900e292e1d68a4a99ef2cec67b4b9396562e4a648cb231921308658c8c20986b2cd461a4d9b966a30d2639cb3b18e52d8e5888b6299172cd46454c55962a31525b8cb1116e134ce5648d329a072cfc6814ca59622329265dcb3b1975366659a88e298bf2c5462f4c5b9656316a6cbcb2b0009365659783e49b272cec4634d91967617b26c7cb3b0701363659a82fa964f2c9c14c4d8b964e10726c4cb270ded361e59387ba9b0b2c544404d83965e093a6c0cb11108535fe588857a9afb2c443c04d7b92ea1f9a6bccab9015935de597853496372c6c0834d7592b61d026b9cb110e9d35c658d84e69adf2c543824d6d967e11c26b5cb2b089935a659f86c69acf2cac3954d65965604ba6b1cb2b05a1358659a86089abf2cd43a94d5d962a0ee26adcb3508dd356659a88e2965b2cb41aa4d5796460e2a6aacb2303b9354e58a85a09aa32c8c27e4d4f967e239a4c5c98b0cc935364fa80b49a972c6c09f4d49967e15fa6a3cb3f018d351659785709a872cd447c4d41962a040a69fcb35037533ee59a84ca94bb2cd41b14d2d967e0bf24fdcb3f0c1932b6591808a92df2c8c1db4a699646219a65ccb23042d29c659383dc97532cec0704cbd967612ea69bcb350c412e9659a8024994f2c4410f4a7d964614e263ecb230d0d293e59d86e297e326243bf4d31962211aa627cb110a7d29d6588815894af26a43814bdd964e159a5eacb270485314e59386ac99d72b6c03a4c0b9646193260ecb3b008d2f3e588818a9a7726a44764a8394222cc44024a73940e15da68ac97d03b529e65958a7898932bcc6244c4596463112640cb23190130b61788c2c96f72c645bd4bbf96562efa64dcb3f193533a658a8ce895af274456b4a9195422a425c7cac3171d295659f8a5499a72c546694d2596561e3455a84a692db2cec4b64b6d940e2db2636caf318d9342e6858396997f2cac4bf8983065a2a742534bf7940e2bcc2bb4b4996922fdc24b8cbf03f131fe59d82e6968b2c9c44387fb037e159a53bc9c7030e332453b8797052e151c02e812507de127436c8523168a27743cb89c7030e0b5453b82970a8e017409283ef093a1b642918c7f00e2072c6928a5f1a2a0cbc36187210736057443a8a73086633245418b351622282c50485e50b4e34ec2bd86c100220ccc2e48c4503ba1ecc5978387179e2a5c53c4cd592f2169c4e3818713ba2a1c1c9853d082a33545918c1d125e32ac4bc85a71622282c50683f71692125c65f88a311ba1a3410e87b50626199c4cd8695116e2e8c6058b390c9e2cc43cf81f90266107469c83c312860d4c31c8842983b3444164883d183a108459d89c7030e33ac62985230f2e2f5436c810d093a2f7452b4cd585aa1e5c4bf8985199229dc5418297092e151c65f805d024a0fbc24e8d250db210842918cd503960fdc051876511ea1ed4333881313361a540a1884102661e7c45b8c0b966a282c5068ba31672193c0fc810b083a303c17d4b439622283450485a716c52d2659d8789146e2d245a1869d116e302c53a899b0d2a0e341414a759956271c0c3878914ea028c0e5852317aa04343cb86d9093a0fbc092805d0a8e0a5c52b8c4f181622dc51b8b4916861a7459d89dd150e0e4c29e8d3106260e342d386f117e225b253ac9dd150e0e4c29e841511ea29d460588b71676266c34a89790975302e45b8a3716922d0c34e87c91816293c4ee8a87072614f420a85510b96027c5818c7d12f229f405188f50cce266c6534a7d99561f246058a4f146e269c5a48b430d3a154404f8b0318fa286c53e8797174a2cec57e8b3513ba2a1c1c989c7030e072c62785231a6e1b64318849d0dfe0fbc212812500ba151c14b8cbd175225d44cd87c50cce1e7c63c8312975332ac51b8b4916861a742d389790b9622dc50d8a7d174a2cec4ee8a87072614f45d18ba90d2a1bc41898a7498f304cc40987b497ef193c4bc8b3b0f12266c64c4c7d934e28345048b7518fa2fdc1ec4a759622199c51a85a716e132fe54689dd150e0e4c29e89c7030e03b4378868d0eca237405188a303961e5c16a85230db232fc53b4cbd9956339c3838a3713ba29dc16a8a5f09de32f453a831b07ae04341bd87c918f2314c1fb8a7119ce29d418d83d7021a0dec4ee8a7705aa1c1c63c8c5307ee25e45888cb914be13bc65e8a87072614f46588a0b141a0e345348ce718f21c1c4ee8a87072614f420a896f19ce1c1c1c68a7506360f5c086837b13ba29dc16a8c7918a60fdc52f84ef197a25e45888cb9150e0e4c29e8cb1141628344a0899b0d6a34e403883d118fe1d943ff86f1195a1ef41a581f902161bdc1e1822306a60ccc31c83350732063c180884313f62cdc3838a371a5a) (q (ReplayFast.packedGroup 6 0x235c2ef8a4e971f15b45c74efb927e2a746dd4a7b8b9e29ec6648c2a9df3368466c83931cc22f4463c8c371cbe2f9c42081bf03f631f277bccd918a232ac0df8c049deb382c1cc8d5e9de702446c04ef193ea27c407c8d2898b311dc62c4eef9dc63b9c7768cc914b13bb650e8c63930e318a775cd9718b60fc45944ee9970a2ec2767cd0d1d9e249c4958e809dcf28742988bad930e2eb2772ca1d176d3b8e66d8d1119b22ecc770cda11db12ede5f18bb69dbf287476f8bb7930e2eda76fcbe317f32fe460f4edd9cbe3b6e46b8c989d8726144bf8ebf1cbd3b164a88a6713b225547348ec31d893b660e58c190a462ef65de8d2e9da33b445a74ed78a462ef2764cbbb17ae3b2276acb730022169c6bf49d393a2274c5f74ed393462684617cc85185e3b4651b8b4a9d9f270c76249bd94de30c45dd89511d862ec45c28c87198a3ada671cce3137a174c2f38140937b26f44944ecd99ea1bd463a8bbb1d973314764c52318613b1e4aa8951198a2d442918923186239945dd86f512013b165c58b509d8725446cf8b869d832bc47464ebf828625c44054ebd8f52362a75dc59907b6295275ccaf1045208847468b57196d34be4a88d2e9d6f39ac5c34b4192ae2554685865903ce2d025fcc9a3134211dc5fc4cf192aa254473589db13b224a45c38b8a9837273c4924d35966a34d2604cb2315b23022635cb3515e631aa5a0c05b16812a2e58a8a8a99472c646514c939632324a59fcb3f15f22c0c0da8c1b19e130ce59a8c329657016c22287ef114e0dec5954a4b80b611143f785d30082292a66fcb1515da337a64ccb3b13363262634cb3b18d12df65168b7c97bf269c091887f17bd35ee21b82c51af52fc655285b1009a17ca551caa30a2e18cc5f84eb5934e1bfc2128bde9d671bfc3598d4c9d63269c07e8bde9d5f269c1518bde9d5b269c04d8bde9d57269c2d78bde9d5317346bd4d039582340a672c695127e33925bbcb1915f2273c56c8b110bca1ecc5bb82669707269c2c88b829d4f2cf41134ea5967a058a751cb21141608c2750cb1f01a13a7e58f84ae97eb26145fa4c57930a315a74ec97f16620c8274dcb311422149a74ccb3d10393a5e4e98b1308553a5650384989d27281c41f4e91940e060a747cb390699284e5998a130abd3a3656c8b190f0d2e5658c8b949d172c6456c82669d132c6456c84a09d0f2cc45088208942f28445988674964b28345928a170d793a165068b25142e094a594cb29129222ba569c943086e133c5694ad7953e0ccc0ff8ad69d07250c25580f115a53a0602d84450fde179c5954e7f953e1bfc3358ad69cfb250c37f836715a539ee54f852115ad39e658c8cf095ff2c7c5048afe96032c7c5048b009cef25d433d81510d0939d64ba880f0d0933ae4c481230ffa33aa739c989086e147c6754e7193120ccc0fe8cea9cdf262437f866919d539b64c4813719d533363cb819f199a162431d4a858f2e2a140cf4cf58f2e333467a4c7598ea061a735c187052e0c6a734c18708361232733c25b0d82158c2194e6584b6158c0864c5d98ba0a9a660c2a7063e0ada5d6c37300721b943bd4d1386e60b545d68d1298c70dcc01c8bad0c592ebe5d78372976f2edc1b94d0f85aa114c68788a300a92f6616a803917b20faa606c2d50816344a52cca5905a9344668882c905a92a3609981f9151a204c076492f925e08740994beb826630345f54a4d949a168c0fc4c5183f231445464a6d84ee199c536835f18c5345e13b80711a2e20ac0824ba184ee1b546608ba097af09dc5eb81049cc70f3c04f854d0df5309e04f869d184e1bea642cc85013d2f6e5ed850508a5398632a84529a3b199c0388a6d1a39339e333807119ce23d41e84e5f8cce23d40514cab99560c4c3334c0580e230146734a518f921c1c52884f497c72f8c3e44e5d8f92012c0424c3d8072102c3164a6f94de30f2548c67b081a2a4272dc67b075d396633d88d89caf143c2f787429cab143c0f64e538a1e2332728c50f0bf9393e28780729c9b143c1174d3b824603a469d4a3d82461ca451e4a23824612c45114a058246108c5024e4b82462472724c1230ab5391e09185f09c8b10dc0d08a229c8710dc07d8a04959f10dc35d8ace9c8310dc0714e3f886e14ea71ec4370ee938ee21b83589c7310dc01a4e37886e0baa71ac43707a938ce21b83d895cf0ccc03d8ae69c630ccc1804e2f86660862716c3330ee538ae19986ce9c530ccc00e4e27866608ca6bcc0c1106635e24b9c0c1025a25ca712c0c1070a1d0a68ac0c105823452711c0c10e1d3886060816a9c3f03040f24b8f90de113c5c74e1d90de083270dc86f024d3866255820515cd385e25586fd14093856255817d159d384e255816c9c2312ac11d4e0f895620ba706c4ab1195382e1a9801b1a7538261a98515147935d61a982e91ae9381e1a984749c0b0d4c0b94a578b620a9452b498b8b62146c4c549598b6208544ac4e038b620c72700c5b10fc937fe2d886c49bfb16c422d4dfb8b6213024d2c517067e269255bc51700262ada6fcc5170a6e25626fbc51703ee2e3a6fac5170fc234526f9c5170f4e2a426f8c5170d9937be28b82629bdb145c2f54deb8a2e047a6f4c51710a9379e360823d0561379636083d7086529ae360889114d5248e45385d306f60502671c8a70ba6) (ReplayFast.packedGroup 6 0x19747d08a5112f6058465349459cca3cc47a689011cca297c61d8a15150e0e4c5e88c310a46072c72f8da117c230945068a09128a30ec50a8a8707262f4461885230396397c61a8c3b142a2a1c1c98bd11862148c0e58e5f18f628bc61d8a15141a28245798bf718d2002c3188e331f76378a61aca51186a30ec618852303962854543839317a2397c4bb8be1141a282417f8c7b15e629cc005832b187e38cc2238c23080a2d3c704899908623eac7de8d5e986b2f9c38a8c7b15e629cc61a832b187e3ebc70449459cce251461d8a15150e0e4c5e88c310a46072c72f8a0d141231ec7e08241056a308c7a38fc2928b294463d8fc10482111c6118b310972101463c8b4f1b662b344cc8dcb0c322f1c2188d5f165e10ec5f382ff12893f0e2028db29f8330fc7dfc15b1d253ef630c82bd178d3eee2028c229f73356c2028a3c9f6f2b845394fb5958235027d9cc3b1862148c0e58da1142a2a1c1c98bd117c230940f8865d12ee3ecc5f38c7b02b63a4c0058f2d165e0e1c21d8c79178e2a5c5608d409f6724ec1128ca69f63154430c8cc69f5f111c7d6c4311abd3eae61d8be1184a1e245d4898f19793ea62a28d8a9f4f28bc6368af31b360cac6348c169f4324ec61d8be1184a19744bb8fa11ae53e962a2810b1b113e8e3fd8dbc9f4330ec61885230396368450a8a870726282c5068b0f0e1630dc2ba8d8b02be30fc5fb8c7a9f3f210465c4f9d94be271c5dd8f029f373d5c6ad4f9995e229ca7cbcaf114e53e5615a8c3f14e53e4e2628f918e2a355a7c7c6dd186d3e2657c8f889f1b11fc1ab8cc69e5727747704f6f95e217947b74f3d9e7a3caa7c5ce6b1bc93b862e783931962314461b8ee09a63282c50680911a6129fe4e78a0d141229fa7c4c7b318053e1e7b188169f0b28bc7894f8395361ad46e04f8189ca32927bfcb070202392c6a34bbd996229bc64381cb1b422ef466c4f7d9e9e3d9c6184f7b9e9a24047324f79986e107c5f34f7795263ce27bac1b51ee73a547b8cb571e3d3dbe2628c0398063112690cd211ae13db654a893f1e4525164bb81f10cba27146278ca719a624cc2728937128a2caa7b5cc7b17753da66c88b811e3d3d564ee8f2b94b230c47b3ccd91ece148a7b0ca9312a2296466c894d16f227144918939165e2f846128f611b823c445988f2b1eaa3d427b0c9771ec13d9e6d081ca9ecb2cc425c8dc1153624ba799c9c71b3a30c47994f63978a364a7b0c9390cba253c4a689c506b635cc2728b2b153236ea7afcbe703953d7659884b91b823d6e54d8c789e57282c5048f2a9eb316f45b48d889eaf2dbc32d4f2b9e5602c27aacbe119922cbc5058a0f14120584112881b14a2318c7a78f111e5a1f1c3208bbf125e0a2c3ad8bc71a1e2bd41ae8d511936351c16187bf1606378a7a9c35d1aa1308645e8c209e572fec7958d549ea328345048c2319553d3e6648a1514b13d364e38cf518e928ee52c8cd89a6315d46c54c2f88fe0d5c3d88c2e9aaf282c5048c031aad25ae3278ba8989f313c4b58d3094733c9c5db8c2517f22f846188c3b0a46072c6d08cd914b228e451d8c589e9724e46534f498ada3d0a7a3cc951cbd3d165668dca9e872a4c4a08dc09e8326746e54f3f952a079a79eca3b1472317479d8b4e977b27745de8a589e77267c5a54f39928222646e04f3796962d1a79aca0b141217943d98d569807300c7454c098f6630225cfc52314b22e7c0e54f33977639aa798c9c516f2292e4918927125624b45254f2f952a3c8a5aacaf50f7e341c5aa8a8a98c7286c6314f2d97ca282c5048c811e570abc6a84f29950e0e4c658892f18f23b867708a58975b14c47938a1b17593c9e6588cdb1a2233647704f25941e28245858d6a9e47126c6dd4bb794362eda790c987175d3c7e1148e889ce728cc0368e729bb7276c4ec8dda94273b34480895512a2276c4ec89291cce2e2a4feca971add280663785309c0b33242984f1980b6342c70a4f1b95f23a22754c65d12ee371c3808a74951711b474a4f1d8a622f8461287891456294476dc9791db5381e30c8a5098f729bc6184e2f949236324e9ca0315ee1cec49280111512274c57b873b140624940088b731d162d842238e2f122e376464982290c721ea41a7881f097a27c463d8e071e3a28945218a2d1ab60af438a8d009e3b3c745888a1715aa00c45454f1d9b1a10c460b4e0795ee2dcc7458a251c5a2a247038f1d146e3aa40da84c51e3633a416c8f189e3b28345b48a0b1b16282457b8b731d162f4c7178bfb15123c745128e2f1c0a28044fe89dd1c1228fc5168d4d15ce0c446ba8a13009e23446804f1d944a381c57b8ce91aa6355457289dd05b2382461c8a2d1a0e340263dcaf716e63a2c5128c7a982f27747044f1b9c0e3c6c56a8311182e351278dcbef110a3c664f38ea71b71305e2dc8d749a9b2a9419982491a9929966828a65182e376a5cccd47173231fa78bc5cf130e344c5d78a150a613c5619b87891dfa177c4cc8a5518de0acc5a54f138aea364a788cc0519b2277452c4f0f85f234aa775cacd1dd53c3638a81d71e1731e46024f0989ca2caa783c71515ee22f47468b9d1826111c3a68d5913ce3152782cb371a9d3c0e7358b869e032f446d08e5f1e023bec63c4f0197a2368472f800d18f13bfe493892b1d0134464ee8d109dfb)))) (q (q (ReplayFast.packedGroup 6 0x2854543839317a230cc72f81cb1962321c7ce815b1d26002c6548fc1056a111c3158f5b1956318c5f08c251f96280c4a18d9318fe095469385f91b663f8c63c8a9b1b822cc46c68ead08262c0c39d8d949a6b29447e58a03128634d40308447165e3e7461d8c6317c2309419b8c5d142a2a1c6828bb1143e2a6c6e08b31049636346378b4f0826279c5a58ead1cc22aec5718add16062f1c75285510b7e2c6c60789fa9a6b31e432481d7178e37945498fb4981f2afc5c84f5b9fba3e7461d8a15150e0e4c5e88c331cbe072c6558c6317c230946588c871f823f2c22389431abe356c2188b311b6637043cf8f5a98673f747ce8c6318762f846128789142a2a1c1c98a5f138e3e0c6198a51181e3f7c7e08fcb140634d461d8be10c923f8c5e38b4f0c323f1a69acc791b42072c2918c31177639ac2d3815b1d26002c6548d7f0e7637947a485e5169e33546024c0f98762f846128f9d186629444cd8f8312823f745888c63142a2a1c1c98a5f138e303c7e08427007e111c6af8d5b16623d0c6e08ab5153e34d45988c3b17c230945078a090f3e359c5a78b071b9618645e34d3598f2285c6d081cb0a4630c45dd8e6b1bca169c0858af31a6a2d2416f8c04986730ec5f08c251f3a3e0c7ee894f129a318c0648a15150e0e4c6198b2f1fbe3f047e582b51fae280c6c98c7f0dce09541448b371d2636cc0058ca91afe17e47f18c79151a30140df8a69195a126c7f24c3398c63f7461d8be1184a3e747c18941142a2a1c1c98a5f138e303c7e08fcb088e0ad45018d5f1ab6364c6198b3104aa3d0c6d98de50f3e3f627f2c7fb03cd3f8e0188fe196163ab27efcb2f1f3a318c61d8a15150e0e4c5f08c2503e232c452f89c718f6321c5dd81cb1cd6368463c864903ae2f1c6f28ac11526350276bc1cb1dae39aa7ecce6b18f22eec5e6cda1196732cc6184c0f98762f846128f9d1f063f746318a15150e0e4c6588a5f138e283c5048c7b190e2eec0e58e6b1b42169c63c8c0f1bca3d0c5988be99ab62fa45df4c0f987628545078a0915aa303c21384471ace357c58584311b65303e5b0873b1afd3f767ce8c6318762854543839317a22f84612865d1962282c5068fdd1cbe32ac0e585231e663cc47e68c0f18762854543839317a23f7472f81cb0a463e747998f3112ee24e45f08c250cba32ac6318cb1190e3f047eb8c370e1635ca607ca51012630dc08585451b12057c7e08c869fbb3e746318c3b142a2a1c1c98bd117c2309432e8f831fba3e746318c3b181e2f346078b2f18762f846128f9d1f06318c50a8a87072607c47a689011e66148c0e58da118f219240eb8bc71bce2a4c5608d40979b3cc44bb8bcd1fb23f047eb4bcd97c230947c18a15150e0e4c5e8865d196229bc6438f3303963cc47e28da1044a2f3463c4fdd94a23f6c799852314de056c0e58e931b423e840058c7917ce0e1c7964fdb9e6205847e64fd997c230947c1865d142a2a1c1c98f311f8a03dc1128c37151a0e1c6024fd7856a057c61d8a150aea2df466b87d31b65303e60789771e623ccc7eb8a6e981f30ec5f08c251f3a3e0c631865d142a2a1c1c98c0f1f823f5c2238f311f8a357c07b8d5b0862042c6d9879f1519303e7ce8c6318762f84612865d142a2a1c1c98cb1141628345378c871e66072c7988fc51b4203dc61b8575021615146078d8a98673e746318c3b17c230945798bf7186624445988a891b82279c54f8d5c981f303c6af4fd79f3a3ccc29181cb1b4230ec50a8a8707262f846128f8318f23d340ad8e9312222a247e0842718c624045078a09177e2cc43cf8f431b66379c5798f9d12820184223803f084e318c61d8be1184a287c51b8c6f04aa10c42b68db91ac2370450b8a9f19fa3f527c1c9411f053f5666f8d5d1fa70b647534fcd9e6225dc7e2cf4b1e613e766318f9d1876297c4e38f03177630c429181cb142a2a1c1c98bd11f8a3f344e78c3b14be271c7818bbb142a28345048c7b1f8209045ba8db308da3a4c0058ca90b4e36027e2ce5f139e3f2c63d4fd196fe357a7e6cc3b1f9a294452f89c71e062eec61885230396368450a8a8707262f445f08c5d184a3e845f38c7b1f820fa47e8843b070e2f1c63c8fc71f8a15446634fd18bca32027e6cfcd1f9f273c61d8a150b4e2d0c6c08639034638247e4cbc519293f3661d8a5f138e3c0c5dd8c310a46072c6d08a15150e0e4c5e88be1184a032463d8fc102be0ad46988c371f96280c6c98c7f0dce2cdc749800b1952349c7e685f9165e2f9c0df851d19593f367e082b51f96280c6c98c3b142a09546d9844714be271c7818bbb1862148c0e58da117c230940f88a8707263d344808d5b1f9a3f042238d5f1ab6057c69882b518762f8461280c9142a2a1c57a8a73001618c465485a7086213ac6c08de314061e7c63f8b3706ba3be27e6cbc71f9a2bcc39d8fc89f9b399c560879f18f20a2c54b8d409f97169c0ad8d8116b23a4a7e4cb110b4e34d27e3c99b18762f84612878912f23bf27e2cac913360f847d7c6191b95316e4208c5a9f7b21045344c35851236027d9ca471abd3e8661d8a5112f22854543839317a22f8461287891db92516698809102be2d846c04f9d98c63d344808f9d128a318c7ce8f4d12023e847328fb31e613e867ce8f4d1202297c7328e671e6224ec61d8be1184a) (q (ReplayFast.packedGroup 6 0x30ec50a8a8707262f446588c8719f2072c2628be69eb73f447ab8c3b17c2309479c8a93155a2ad444c8fcf14a23d6419b884b18ba3d6c7e88f5718762f846128f3915262a7c7c188991f9e29447ac8b35142a3edc57a8a731a46002c318832b182a32a46ec8bfd0b4e2a0c7ab8b3518762f84612884b18ba283c5048b071ad6359c7438b2f146e3f6a541ca83181e38246c08a0318d13d6e5e38f0d18de2d3c5a58a2d104e30445d285990dba26ec6a78b371eb63f0467c4f5b856a31fa7dccb0b196a16447198eaa9f4f13e46a84cf998762854543839317a232c452f89c7190e31ec0e58bbb1b422f9c7358c371bca0b7c67c4c0f945a28f65818eb49f6f30ec50a8a87072632c452f89c7190e31ec0e58bbb1b4239ac63c8de519fa2bec08c842717821cec6a94fd198763d5c7e78a511eb22854543839317a2297c4e38f03177630c463d852303963f441e28f6f17cd3f4661d8a5f138e3c0c5dd8c310a46072c6d08c7b1eae3f3c5288f59142a2a1c1c98be118ba30947e88c3b1eae3f3c5288f5914be271c7818bbb18f62bd4539800b172e3f2c50181b518fd3f465e38f0d18de2d3c5a58a2d1fa22cc421c8c7916162f7c7568101187e3edc7924c3395ea29cc0058d3d1a613f467ab88271876297c4e38f03177630c429181cb1b4233645f08c25109628545438f4d120230445d280870c2e2ccc7338e6117ee0b640ad85a717d335d41954fdf99fa31e25cdc79b1cc13f6e6088b4a9eb330ec7ab8a15150e0e4c5f08c251e9a24047ac8f3911323e0c54f8a931fb63ccc6f3852314de2bcc0e58da118f22e6c7ef4fdb9eae30ec5f08c250cba3f6c7e64f5998763d5c5f08c250cba3d344808e651e6224ec4bb881b194d2e6e5cd8a729fbf3d5c61d8a15150e0e4c5e88be1184a212c62e8a0f141233f45e38f0d18de2d3c5a58b0b1ace2cbc3ee8c11078a2f9a7edc81b1e613f3e61d8be1184a1e2462e854b1f1a25e44cd88d717513c362e0899d11de3f727cec27f14e13f765628dca9f5f266c2b68ac51f5d3d5e7ab8fdd139e3f2c7ce8c7b17753e767ab8f9d18c63f7478689cf1f9630ec7e78a511fb62cbc50a8be1184a07c452f89c71cd6169c5a18b711b022d3c4ba8639195238247ef805908622b341258da91b962c4c30c8bc7057a334c6f24f579fb62cbc61d8fcf14a23e746318be1184a07c432e89c71eae30ec6318f9d1fba3f3c5288f0d1eb22eec5f08a0d14122fa461d8c631f3a3f747e78a511e1a3d645dd8cd91fb62cbc4a7894d142a2a1c1c98be1184a07c47a68901141a28244cc8c7b1f8209046118b3109723d7463c8939127a2b3479881e71b9618645e38749057a39846f3862f19a52fa65a78405184609047e08c7a9eaf36840e585231e6630c47988fcd17760bfc7358c0508761c545bacfb5178d3d665f08c250cba28545438393138e282c5068a091cd636747988fcd1272024c7ae8c371846042c2a28f589e1b3f6c61d8fcf14a23f747ce8c63142a2a1c1c98be1184a297c4e38a0d14123e0c7868fdf1f8e2f1c57a8649057a29cc63c800b1b4238cc0e58b750a462d3c6188f4917763e2a7e3cc3b17c231747d88fc69fb7318c7ee8fdb139e30ec5f08c5d1eae318c7ee8fdb18763e745f08c5d184a32c452f89c717d236840e5852318622eec7358c8716862d3c4cf8f49169637942188fd09eaf3e6c2028b4f133e2d2c7d6c5a7086236046af8b61088d3f6e61d8fcf14a23f747ce8c6317c2309432e8a15150e0e4c6588fdb1f5a3f6c61d8fdd1f3a318c50a8a8707262f8462e8c25138e3e6c7ae840512722d3c798899f1b3a2d2c73584311776357c7ab8c7a9f5b36840e585231e663cc47e6893901263e6c59884b91b822a6c546810b190e3d5c6af4f4b9e6225ec0b08f4a97d330ec7ce8fdd17d2318a7abcfc1088d3e6e5068a091f36308a7edcc3b1f9e29447ee8f9d18c62f84612865d1fb63ccc29181cb17d236827e7cfdd18c630ec50a8cb1141a28247e78f571f9e3eb45978fdd18c628bc7ce8c3b17c2309419b8c5d142a2a1c6828bb119b230cc12086a916de383c7e08bc50cb632546c98c7f169628f437387a9166e10146c68bdf0826279c55d8ae315ba2c0c7308d2b178e16fc5378c0f1a593d5e6d081cb190e3f0412082b51846325c7e14fcf9f5a3f746318fcf1e1933464e78cd11eae3632786cc3b17c230947ce8f831fba318c32e8a15150e0e4c52f89c71e1a2cbc7ce8c6318762854543839317a22f8461281f10cba3d3448089c70c92075c1c38bc71f6a39ac5dd8c310a46072c5f38fa71bce2a4c5608d409e1b31e46d081cb0a463ccc6188fcd1f4e2eec0d58f0d1cd63d0c6f24fa79e6208947e64fb594be37945498fb49f5b3f746318f9d18762f846128cb114be271c7d68be91b42072c2918c31177639ac6438fc11f4e111c6f28d5b16623d0a7d6cfdd18c630ec5f08c5d141a28247d68c3b142a1aa45b78bc50cb632547dc4fad984610145a7899f169632545cb850b1f5930ce5178a15150e0e4c5f08c25141a282461187d712863d727e8cfd117ed2fa65f08c251f06250450a8a870726283c5048f5d17d231e27eecf9d18c630ec50a8a8707262f445f08c2503e232c452f89c71fba30cc72f8cab039633642918c31177639ac7ad8b2f190e3f040ad8e931222347c69a8fdd1876) (ReplayFast.packedGroup 6 0x2a1c1c98bd11eb2397c0e5852318622eec7ab8fb717c23de45e38f631dae32ac62e8cc71eb630944258a5f138e3f047e58f0302be280c7f08d3114ba123c61b4f1594a225e478a4f799eb23edc7ad8f571876285454383931ef2273c53f8a510b5211cc5e18c371b4230140e58f6315ea29cc0058ca90bca24927bccf591f6e3d6c7ab8c3b142a2a1c1c98bd117c2309452f89c71cbe32ac0e585231ec630c457a8bbb14e639ac0058c3f19522e5c69e8f7919562f446988c37083e339c1ae8c349ef329442d48473186e339c0488d811afe280c4a182df1e0637947f08fb89787273c61d8a15141628340488b711b0228d431c8b611b662da47d4c7791b153ee65498dc0986b31fc6c88a0318693ede7ad8f591eae30ec5f08c2510962854543839318ba282c5068a091f6e3ee45e38cc71f8209040af84271f52308c5988bc31eb23edc61d8f571eb62f847dc8bc71f8209045068a0902be3ea46118b31056a31746638c2510962854543839314be271c5178f79192e364c4a18db30aea16445418c3718f2123c3d58a5c950736840e5852318623ccc5dd8f311e0621dc6e08a9b15192f0e528860f0b523cc47998523039636845e18c3714ba15145998d889f532854543839317a2282c5068e5f1956072c2918f331e62183c43b8a51186e15d47d44f79941a282451787d704821aa461f8bc51d261b9c6c94fb99eb23edc7ad8f5718762f84612884b142a2a1c1c98c5d141628345048af514e6002c61f8e33172e34f47dc8c2316623de45288f8d0c1e16a47988f330a46072c6d08cd9186e15146c58d890ef22ccc1568db314ba39842c8882318f13ee650a8a8707262f444e38e5f1956072c2918c31177639ac6ce8f310eae183c43b8ce714a230dc1ae8fb89ef328bc6c98c7f0aea0d747bc81cb0a463ccc798875710ee3f727bccbd11ef236827dcc5751b213ede7ad8f591eae30ec50a8a8707262f4465889c7141628346438c7b03962eec6d08e5f1cd63674798860f10ee294461b8a2f0aea364c0e98b690a8a362a7adcf591eae30ec5f08c2518ba3d6c5288f8d12f23edc7dc8a831f723f0461d8f5b14a225e47ab8be118ba3e34612884b15ea33e45978d3716622e6c63789991f5533e64bc8c3b17c231747c68cf918de26647d54a83978e3c5461d8a15150e0e4c76b89cf1f953b5e5e88a5f138e397c76b8a82973725e461d8be1184a1e2462e8a15169636cc1c68b03175225d47564fb99eb23edc61d8f5b14a23d5c5f08c5d1f1a2854543839317a2297c4e38f6318f6072c5dd8da11cbe39ac78189cf0b4e3ee45cd89c7177639ac6d0897918762854543839317a22cbc6468c3b17c231747c68a15150e0e4c7d584bf1fbe25d44cc8c79182a2d3c5838fa6991b32345f34b9b978e021c2cc8bc31bca2f9c3e382df17353ee64e78f5718762f84612884b142a2a1c1c98d37057202dc63c8b4f146a3ee25cdcca91af93e9e2c88eae9fbb30dc6024a83810e2a0c6f282f516ca2fda7dbcf5918763d6c52889791eae2f8462e8f8d142a2a1c1c98bd1184a3edc29181cb1cbe29bc7e084271fba3d647db8c3b1eb629445378fc102be2854543839317a2148c0e58e5f1b423d5c5f08c5d1f1a30944258af51f4e36cc67c8b03146a2cbc7568b311a6d3f765e38f15178736846128a0f165e16643d58c7917862cc42c88b4f13323f727d3c97917c230943c48a15150e0e4c6378cbb1672193c61b888d0a8a33fa67cc00718762f84612878918ba28545a58db3071a2c0c4b68b371a8d3d6e7ac8f5718762854543839317a22f84612884b18ba297c4e38f5b14fe397c65581cb0a4630c45dd8e6b1ec63f0478183e902be109c2d3815b1d2618c4488832b151233e44e38c3b142a2a1c1c98bd11cbe072c2918c31177639ac6558cd91eae2f84612884b18ba3e9c5cd8cab17a2282c5048b2f1fbe3d4c6734b9b982234fc5a58b3304aa33fc5cd8e0a99f32f1c5418cf9016e3f845168b4e950732ac5e880870b321eac6f28ce718f22bcc16f8c5e9fbf297c43084bf1fbe3792663c8ef104e331a7b1cc87196129fe5178a7f16e21aa41448f629eb73d647ab8c3b142a2a1c1c98bd117c23094425865d18ba3d344808f5b1f820fa421386811f6e148c0e58da11cbe33645178a831f9a3f6c0ad8e930c6236847ab8c3b142a2a1c1c98bd117c230944258c5d141628247d38d23165e34d47a6890110c212fc6194d359ea62f9a7edcbc71fc233e45978747010e185c5d28de71cc22ccc16c8a80950730ec50a8a8707262f447ac8fb70a46072c72f8f5b1f8209047a689011cca3cc44bb8a2f17c2309432e8a0d1412329c4a187d69fc32cc415c80b718f23f845a74fa7966202dc6078b4e9a472bd45178c1118d22d2a5cdc7bf173630da619cfdf1bcd3ede61d8be1184a197452f89c71e6630c47e68bbb1e0533e66088d37169623bc6374f5b98762f84612865d1eb63f345378f329eb7297c4e38f0318f62eea7e8cb3117493d667ab8c3b17c2309462e8fcf14a23d647e88f391f062ad454f8aad15263d6c1e284d519f230ec50a8a870726282c5048fb718662bd461b8a8d1a4630145fd835d1f4d33e65e38f0d18de2d3c5a58a2d104e33e45168c3b17c2309419b8a15150e0e4c5078a091f82057c21382b51a6231fc5468b37161635b45978d6699f3))) (q (q (ReplayFast.packedGroup 6 0x3fae51c8bbb1e29373e67e8f25190a2d1c4778dce966b2cd47938bb7183e3d4c5078a0918da18c45af8dd919fa32147f58b2f177e359c5208e869fd7304469b88ef1899371654c849b152237127f7c5751e55284623f835718993f9e57884c51fce29ca5c1c4c518fd3d8623f838d1751350e2cc88271a853ed62e0899d041d3fb67a98f5714be271c7f68fb513ba2e7c7988f611eae27745cf8f311f6a3d4c5c1815b1d263d5c51d8a0d1412002c3188e33172e34f45088c229ec32eb45f08f7d184a2eec0f88e6b1e0624e45c1815b1ec23d5c51d8a5f138e3df45dd8f0317c230944ee8a0d1412002c1958e33172e308c5988dc1156a2a6c7948591182e2d3c64b8dcb133229427b0cc6d196e379455c8a931ec235027dacf27176e307c7a98f5714be271c5068a0913ba2e7c7988fb51fde056c7f5865d11be309451c8be117762eb478189391a46308c7f882409fd73d5c4ee8b9f1e623c545dd8ced1fb225dc7f54fef9f6a3c9c5db8c1f1fde3ed47ab89dd1ea6297c4e3865d16ea2eb47be8bbb1e063d2c7c18a511e52056c5178e9315e218c463489e51bc53fbe6128be11fde2eb27dacf5713ba2e7c7988fed1e4e2edc60f8f5314be271c51d815b127633e46128a3917c22eec7818f150cae237c02b8a5d1c9a3ca45d689c714722eec73584771ea6283c5048fb51c0e2cc43cf8df5168e2ad44ce8b8e9c0f2efc2138ff1987e3a4a67ccf5713ba2e7c7988a3b12ee197467c4fed9ea63d5c52f89c7141a28244ee8b9f1e623fb47f88b8302b63a4c00586311c662e5c69e8b5f18462cc45088bad17c23df46128bbb1cd63c0c49c8dc115362a4c7948de50b2233f46f18b4f178e325c7034fed9eae27745cf8f311e4e2edc60f8f5314be271c5068a091fda309451c8be117762eb4781893916923fbc7e6815b11be3a4c691800b1c66308a5a4c9dd1eae3c9c5db8fed17f2296466c8da10396148c5cf8f3114be271c60f8a3917763c0c49c897d1cd630945f08bad08ee3d4c6828bb1141e282451d8b4912ee056c30188df00ae3a4c6fe8e4d0c6224445af8a8914ba3ca47da8bbf16621e7c6fa8b4715622a7c5538aad152626746b38de519c22b8c6ae8cdf038a03fc5898d4a942327747ab8f27176e10146f18c971f523b840498bed184a2d3479e8bbb1eae297c4e38d2f1e0624e45084fa9941628342a28fa897073fc44ee8f531eae297c4e3893b0356058411280f71ef23b845c189dd1e4e2edc60f8f53141628340858eb1021627747ab8f27176e322c5dd8fe117da3fd47f94eb1984a2fb45178ff514e63a4c57189e90ea2362462c8b691d612e0e5d68be11efa29446128bbb145e39ac7818f831e863ca46f28bf71706002c3188b9714fe378a758c4051d613fde4a88f549feb28bc0058631187e2e5c2238d931b1a1afc2028de29fe73d4c0ad8e9299173d5c52f89c71a5e3c0c5088f8319163ca27f8c9dd1ea63d5c5058a0d1476056c0b080f71d263b8400585451a7a362c6c48575021629445d64fef9eae27745cf8f3114be271c51c8bbb1e0624e47358477141e28247f788df00ae348c52e8e4d1e523ed45df8b5f0cb6356a7f7ca3917763c526a5cd4b17213ed6597864903ae3ed46424fed9eae27745cf8f310cba25dc78a8bbb19da3f647f5cca7126e079c2728c4e93cb16445858eb496eb3d5c4ee8b9f1e6224ec32e8f27176e2dd47ab80c91ea628bc4f28a2f1ea627747ab815b15e23a4c634800b065630fc60b8b971b3631fc5978fe3166e3ef479449e59fd23de25bacb751fc22fb44bd8ca696eb3d5c4ee8b9f1e6224ec0f8865d1ea63c9c5db8a5f138e283c5048bbb1a5e39ac7818f4b14223e0c5f6815b1e523a4c3188b5f177e2cbc32481d716e931564f28c549fd3056c2628e931fcf319c63f4fd992ae3d527f2cfe3182d3f1632e8f3112ee3f125a4cf5713ba2e7c7988a3b12ee24ec6534b1b8c322d3a619c97f130a083a69acacd1bed3d166128f45169d348e7ab8b31097237d47edca9b1e513d4e7ab8bbc9f4f1cec6504a3b93ba28ea7efc70b0c9e314a646c7351ae93eae68a808e9737105c69b4dcf933a373a7c3c9450aea34c45018f8699f324ec6534ced92aa3d52693c5e51ef1274e39d89d31a4e33b47464a838216282c50685451b121a4c40b8b691bb22f141cc8b7d1abe36341c38a1694bb1ad454d8df49f93273c5068a090b4e2d8c6c0863903463f2460b4ec38b9e0e4c5e88ec31b413f2e5058a091f953f865a68f3c973f3d344808e651e6625445cf4f1594be271c7358f031b3a3f327b2caf71f2528465088a591ec933b63d484bd1b2633b46bf4d27973a2dcc15a80111a4e364a51dc5cf07262f446588e5f19563b6451d4c8b870e322a76bc6e910823492648c5e519213d8e5058a091f971c546aa4a7f8d7e364a7bcc5cf07262f446588be71db23c42761ccd914b226044aa8957130a3b0c5a2849b03cd3e4e45e8f929f6f088465b4f5b98762f84612878918ba3d6c4cc8c6f185a2d2a7adc97918762f8461287891df93d6651785a716e13d2e52f89c71cd63c0c6ce8f4a9e4b16447924f579eae30ec50a8a8707263d647ad8fb71ef2273c53f8bc314a216a461b8da103963f2c7b14f7998762f8462e8f571ef22f1c6638f591f6e2854543839317a2309472f81cb1ec63b5c78a8c3b142a) (ReplayFast.packedGroup 6 0x2d842238fad1f86356a533ca671b3e39a45c38ece9f4f2bdc7d34a779bba18c277fceff17153f2660c8a8e99c72e344e08ce3129a248c4944ce39832333c6718b871b3e34fc5d84ce39dfe338a762cb891d893fa62e7839317a232ac72f8cd913ba29647628bb118322e1269fcc1917093b36766890112a2399a59ac29b14e93d2e45e8fca9ee3164c7984fbd8dd23ef277dc00d1df53cfe45e85c51aad3f963858a749e2b131445e8c029fe315d461b4fd188fa29d27a1c841097e29a27a9c1d7177d3d36420899d07c20ec27abc2b91b813fb67f685a71eae3d347bc8f530bca35fa5acc5a715e217945b68b591afd3d4e7a981a316ca2bc45b64f4d9ea63d5c7a68f431e4e2edc60f8a3915e21e2445b8fd10d2a266c7f68b6d001634f44bc8f3d17453d367a18a5f1e9a271c5dd8e6b1bca3f447f88c2517c222dc23b8fed0b4e3d4c0ad86951e2a3d4c0d18b6515e22db278acd8114063a4c7a1897914be271c7818f4d1cd637945498fd11282266c4ee8fed1e4e2edc60f8f57141e28240058631187e34f45af8f3d1746217c52e8df51e522cc444c856d177e2eb47f18b469e9b3d4c7f685a718da002c654873b1afd3d0e7ab8fd11e863fdc7938bb71fc22fb47f68f531e9a240452f8f151fda169c7a98c6d001632a439d8d7e9e2b399c78a8fe51fa20f147938bb7183e3d0c51c80c903e23d5c7ec8ced1ea621847f78f3f166e2bc47b84fd19ea63fb47ab8a3b02b6169c4e78d8103462d946574f4397763f947f68f531eae3c9c5db8f43184a2fb47e88a5f138e3c0c44c89411cd63d2c6f28a931bea1a6c20b8fed0b4e3d4c0ad83c510c22cd469f8cd306562ccc7f44fd19ede3de27a5cfed0b4e3d4c636800b19521cec6bf4f439fca297c4e38bbb1e0622647358f431e9637927f2cfed1e4e2edc7ab8fe51fa23df47f08bad17da3f247ab8fed14ee3d4c7f68f27176e307c51c8f57173e002c69e8d311e561b241fb89dd196206fc7618ed91ea929de53b8f549fa33f947a98fed1e4e2edc7ab8fd11ef233444ee8f5714be271c5dd8f031fca3e0c7948fd11ef239ac7a98fed16863d246f24cd1984a3dbc5f64b4385be2dd27f2cf531fda3d5c51d815b0b4e273c6c081a316ca3a4a7e8ca5f138e2eec78189dd1ea63fb47938bb7183e3d5c4a08fd1184a2f845f68bad1fca28bc5a18c590ea210c47498cd11fea002c61f84b91a463cac5cb84471e520bcc63f8d5f10822cdc59781bf14d13f967e88c251ea63c9c5db8bed08ee297c4e38bbb1e06250473589dd1fda307c7ab815b0b4e3a4c0058ca9172e36045018c7f1b26095462c89a71fca379454981b5190a2b041d98d410d3629746fa8f2916623e5a7f2cf531fda2bcc4e94fd194be271c5dd8e6b1e9637947a4ca5f138e2eec7818f4316623d244ee8f571f063ca47f685a71f2f3fb45078a091f2e2f845288b4f16163f427cbcbad1f2e002c318832b187e32a45af84471b022efc6c68a0308623f927a5cf531fda169c636800b19521cec6bf4b7595e631b46328c5e9fdf218467c4fe9962635d27f8cf5302b6297c4e38bbb1e062a4c4a6894f13ba3d5c6978a5919b236840e5852312822c8c59d8d051762287c5078a09143607c47c18dc11e522cc45788b6d001618c44888c131c7e2d7c68f8bbf165e334c79f8b13172208a478f8d71025234027e2c73b1d153dc65b68f7119993f465168f97187e3ab27efc6f9174533e65348cad09361cc40f34fdb9a563a9a7a8cfb31a0d3c567b78f789f6f2ba47db4f979f2e3d4a79fccd3157a0ca479f8d409e7b282c5068b390c9e3cac0488d8a9fd72c1c6a34b9f95e229ca7f6cf571ef63d4c7938bb714be271c7f68b9f1e62183c43b8f2b02b615147f58bed169a3cf45dd8e6b1e06309449c89dd1eae183c7938bb7103628ec43b8f2b1ea6056c2a28feb17da2d3452c8cd91e2a002c1958e331a7a3d447d48b31182e3f6c6e04f1583e224e47a9815b14be31b465b8de515722a4c6a080a91b813fae7a98a0b141a15d46c5815f187e3a4a7bdc9c71b3a3dec73589511eaa2eea5cfcfed1e4e2edc60f8f5714be271c5058a0d13ba2e7c7988feb1e2a1974301865711be015c70f8477184a2fe451c8e011c3a39340478a59177633647358f03129e315c67c8a5f138e3c9c5db8c1f14722eec781893913ba3d5c5fc8a5919b228ec7ef800b1c662e5c7a88c97166231647ed8df49fbf3d4c0ad8e9299f32fb45088cf9001638cc69e8fdf1e5615146c48f5116663f4267ccf5302b6297c6368cb71bca2ae457a8a9319f2350278acf5713ba2e7c79889771e2a329c7ab8bbb19da3f6449b81e709ca313a7efce0312ee193c7ef8cbb0dba313267cc08719093f6e2c88fda9b9f021c6a04b3598da29cc6f28ab9152621846a04feb9eae27745cf8f311fda3c9c5db8c1f1ea6297c4e3893b1fd6197430188df1c3e11dc5fc8a39011e2eec7358f03113229746fa8f29156a2a7c5498de5166a373c2138c3f18d93fae7938bb7183e3fac7ab89dd173e3cc449d8f27176e33e47e28fe119da3f647f88f571ea628bc7f48a2f1ea63d5c4ee8b9f1e6224ec627815b15e232dc005863106562e5c5af8c69182e3fbc24d8dbb1df62a7c7928f289fdf079c6c987cd1fdd3fa67f48f789fe32fb44bd8ca69f8b3d5c4ee8b9f14be271c5dd8fc51e05)) (q (ReplayFast.packedGroup 6 0x3fa46718c271cc627747e64fd192ee32f44b689711fa127864f08d929f9b368466c89f11f9a173c52c8ed515ee2ac46628393190e24dc4bb8da119b2336c76f878904d219745a6895312a23b9460f89f513de27c458a8bd113be2f9c7ca8b35186e39dc5f682ff14ea11f47778a07197d3bbe77788c109e2279463c84b903ae31aa7cac97719b2336c7728d73194e1c2c61b82ff17da28bc7ca4ab19682368466c8b4d19b63b944f889f307262f44558894319c22a9c66289f113be321a553cbe705360bfc61b8aa717d933861c98da1156225c45e88ce117ce0e4c4c0898519b2336c76f86c909ca2f7461b89770f122d347728cc5190e39dc5f688b711ae2e8a76acec7193e1cec76a4aa79f0a0ad42798e0d1d3a2a9a670ccc513e2277c6434ab189ca25dc6d08cd919b63b7c32e8b4d1dca27c44f98bd1191235cc17b8eef15622f9c59a82ff19c230da66fc4f318fd2f763fd8bdc99c32fb47c282b509e62e5c706850b19c210145534ce182163632553cde3193b151464e4b43880a28f2558c8bd1cea1c545ce8c13088e1d3467489e71abd39de5178f959f2a3c4a4efce0716e624446364cbf916e25b4617876914e632fc4888c7915aa2c1c57349e198ce3a52731ce6313c2277c6718da119b2173c1c98bd117ae148c7a48eff12513b0e37086791bf129860058d3d1b112cd64bb8b349cc7338c6d08cd90b9e0e4c5e88e6314b1309e6718fe9184e338c6d08b8b19b1309e4ee8da119b233147e68a59184e3b1c5308c869d3b27bc4f98afd146a37724fec6e913f929164fa89f113e62ee46308f0f1a52278c5224a61939e169c0ad8a611b012a7e4bc8ba29d8f270c7634c27962233146438af118ae002c5394c5793e2304c7278c569983309c6604b8b8b9e0e4c5e88e6314b2277c4f089291dfe3d245eb85229dff3bfc4968b8a9cc733c45dd8c3117ae148a7a4cf4912a2277452c4c2788ee268c4d08c27146e398a7a4cc311feb2eec75b4a1193b6276477f892897d32fa46384fcd9d8a277452c4c09965e21840738f11125e09d42f28c0899c7338c5d04cb195fa28d47214ce399c632c47e68fe902b628442d389cf14c23602508caf102b627c458a8a111c9e315c0058cb69423056c5b98911196d361655e83291b09315e4f88c131c6a386e5688ec09c9f2bc47274a6183462d947494fcd98322e145d88e6916a6253c5c68eff138224a2658cc191691393e7278ec09e1f27d44f88f0e954b304c73ace8d1c9f0abc7444b8197023a22750cd650f2235aa4d8c9cf124a32a4579800b196d33ae519858519d526364c689b10572183c7508e4f1ce9279654e89e498cb31945f74eb3954a3aca5c1ca2f17052d265c48a669dd32d4c7748e6899c73f2460c8ce316922e145d88d9f196230645d08fcd16322e846368c3f088e244468f800b1c6e304c5b2815b15e6306449c894d13ba3b1452c8d11199e2e344e08fe915b22b3c4f88a611e123a245428b371c362bcc636800b182627c47448b37187e111c5cb8b651222056c5038939129a277452c8b8d18ae2bcc636800b182627c47448d111dca288450e8c3f088e38fc5cb89110c6224e44ee8a59153228447fa8c251e91284654c8af313e23a244fa8a21143a2b645918a07127234444ee8b8d142219e47738be1184a33446dd8ae7065a24bc5838b0b1a02378c5178c6898af2cac62b8d111dca27d456c8a9f1272197474e8c890cf20a6c17f8ee718a23e145284a9f88ee30945f08ee7183e19e45088a9f15362b9c4978b07161632144778b469c37386c6888ee513ea28844f889f3143a31b461f8447001638fc71b8b97122218c40ad8af3140e24e44bb8a5915323b0c5918af3140e33446dd8ae7065a24bc5838b0b1a02378c5178c689d8711dc6128be1183e3b0c54c89390cf239dc46f8df31bea0cb405b892f168e2b545858ae69d873d247734e1b9656315c7728e1b13e227cc3ab829b05fe3b9c6288a510a8a3b0a70dcc890cba195c23b8c251c3638745f08ee7183e2ac45a1896c95632fb473c8ebb19093f367628f1118da002c6098b8d13822b3c4f88e069693299c69f8bb09a8724e433c8d73194e2c3c416860f1a85381e45e8ec093cb0cb46f94ec38aea14ca62bcf9718a20a6c3fd8c890c06015c7008e031ca2315c6568ec3165e357a7cbc10b0a8a357c691c1b71b553d267a4860311be38047018df318ae0cb4761892f03ae357a7a4c9771e9228bc7898b3518a13d26591897717da340417f82bd14ea357c385810b18a12cd63858b349cef35cc6538b0f105a0bfc6a1c53318a215d45f64a119a223b9449c89771d3a11dc6128be11dce307c3ab8ca70c06237c70f8a111bea023c5f689ad0f9e39e46268d4319093c2617c8c469d3b24e44a689770cba3a747848d729d3b2a64550893912fa25dc32e8dc11b7635cc65389ad065a18d4380875705fe3a746e38e77068d311e4fa89f1188d3fd67fa8a9d1e913fd66dd832d1e9324bc25c81d71ab52d0e4f889f31672193c299854518a13e0e5b58d9299a32a7c56a8dbb065a24ba761ca591666042c2758c511a1e1c2c14d81fb17b9338e7e48c1919c62e145d88d9f196230645c28bb1199e2e344e08ec31fd2169c4e789f11f4d3b0e7348b531dfe24a2658ca6b1bca3b3c7344b9f984a09a46208ac9178d3f0e2d389cf1b02) (ReplayFast.packedGroup 6 0x2e2c76789dd14b233646d08c1918be34447728a2113e227cc50e8c43170a307c5d88a671b8a2e2c76789dd14b233646d08c1918be2e145d88a671fd234447728c43183e11dc53b8cc31e222d246678e4d146e30a45d08a37152625047728c1f0b4e28844df89f113e6056c5b6800b187e304c71b8e3b1c7a34f472084471d1214cc7428b3716723eac0408ee71822314477b8e8f1cf2321456083b31be6196462a87fb110e1d2c1c78e031c4229c46b78b3316262fa27d5c9f116da002c6098e89166e169c0ad89f31c6e14cc61f84471c8234f471d8a3715263b9460f8a211f563b9c6088c511d1e39e46428ac1076635042a98e591522315432c4dc598b201646e2808117423b9c5b68431001624441958c3f17d2304c71b8e3f1c4e29142238e971d1214cc12a8d010e92357a6e2cb8b18323b3c5c28bb114ce3fa423b8b470ada316402c8c5f152625045a48ccf1b8a37d432c869b1b0a2a14522832b19c62e826f9c49b1be60bcc5344c119442042c6c48be91abe02747514fab952625041e2886111323eac6084a7799862e2c4ee8a5919b2368460c8ecf18be39347f48a77174131560df87fb195927f64e78d8094ef273c53b8af1140e27bc51089f113e628742a08cb7001618c4488832b182638fc7218e9d1a3e3a245178c171de2340253bcb49199e3c4453b8f6d0cb207c45788a0713ba29644f78a2113e227cc50e8b851762299c5498a85157a0ca44fe8d6f125e2cbc1a88d0f18aa27a4671800b1222304c71f8e4317a63a2477f8b070f7e341a4f4c9cf13ba378c48b8631196e27a46c04a7795e2281c4e78f1113ba296458c8d111dca27bc51089f113e6287423b8c2518862e1460f8bb114ee299c5f6894115261a5462a8b4719c615b40058c131c7e390c7448ec71a023b9c604808106ae2e6a62acaf11d3a18c45394cc39716277452c8cd91b4227c45d08bf795e2393c5ab8b6c9f93273c4924cc1912a0a546e84f6995d63da269fc5a702b636040d18b65195d3b1e51a804318b21d442188b7f195d29de4f789f314e628bc53b4e4d97163fa42e783931c9a3b1c69f8ecf137a2bc462b800b14e539364ee8a5919b236845d08e4d19822e2c4ee8a5919b2368460c8ccf169219644df892913863f245258bf7171626fc49489c313ba296466c8da11f92292c4bb8b8b13ba296466c8da1183239347f489bf1252270c7e48a4b19862e2c688865d1886256c4ee8a5919b2368460c8b490c06333c4ac88df1fd224ec52e86791dce1ad454d8ee5183e37c432b8e1d1bfe309423b89f1163231547888225194a21046998bed1dd632145a382bd167d330e4ee8a59125e2b546888ee50cba310c60f895b1692180c66789590cae3874612847719862bcc50389f513de27c44f98e07171e2b546888ee51886307c612847715e6281c4fa89ef13e227cc7038f11044a32945f68a2f14e638640058631187e31645a38c131c86377c2238751133a15b473c837d1576373464289e111de38bc7734b8f9e2208940ad8c6d194a002c318891117da304c71b8ad31bbe2a247448e791bba2aec5858285190a25d45a38533171e278c4778d5d03ae3b9a5fbcaf317163fa449d89f1191208947888e7516e624445fb4d3f9d9e26f45d98ed91b4224ec4ae8ee31dbe19747f28c37199227c45e88d3f15e624ec4ae8ee31dbe0fdc7728c1f17663b646d08b4d134626844c2897f13e22f4477d8c7915aa381c5f3849b044a339422f8ebf17da25d44a94d3f9682322440d82251dce31545f34c4995e615046238c610656312262acaf31cea22f45b98c1312221d3462a8c48994b266c45b88d7174539364ee8a5919b236845d08b8b1982277452c8cd91b4230644df892913863f245258e4d1d9e317c6678b490cb225dc2728ca514ce34fc5d84b49929a2d22726cecf18be333c02b8e4d170a2ec4533894d0b262a4c32c8d85150a2ba42a08e9118ae002a660ccc11b4233644ee8a5899832e2c7678cc11832317c4df892913863f2452589dd1fd22a745fe8fe8953b2e8452c893f13ea27bc4f889f3140e2bcc636800b0c6238dc5698e43153a197477d8fe5125e314456a8c9d13be377a54ecc6d187e111c0058e3716ca18c4579815b140e25dc52c893f1a223b944fa89ef13e227cc6128c43170a2ec45338a99153a3f946a18c511dce151464e810b1bc636ac51f8a431ac20c446ef4f95880a36325bfcb7f1b19277e5858de2953b24fc4f888df153a37cc497849b1c0e3c424a9ce19168e2d2c3a886bf13c1386650389f513de2c2c2c88e1898bf37945c48d9e98432bdc6104bab975614ca70cce191d59381e5798e07117a304c3a68c5e998333046d08cd913ba2962660cb1517162e840ad8af118ae002c65b4a95893624fc54a8f2f1be6330417983b314d134867db8ae91a413bae1f08eea976b33a45da8d5897df28d4579840517ee18c44888eb515122b945f749378062285a632c15b18922bcc6324ab1961239ba77fca2f1a01309e55f8a8497172e2c66c8da113822e344948c271dfd25ae4cd897912d53b5677f8928973737d45cd4b5b96b62e52580cb011cdd3f3677f892895232a5449f8a909cc7266c2a58ba8945328a47524a9d927e003454e8df29fcb25dc07b8fe4984f30647744a9189362a424ebcc191dd135966b589d71ac9338e5788c829fd3))))) (q (q (q (ReplayFast.packedGroup 6 0x34c42ba8a03102e2f146c94f599eb23b9c5dd8c310a46072c6d08c1f14721b2449a8933150e0e4c61b81bf17a93d667738bbb1fb230ec618852303963684543839317a23d6472f8bc31dfd26de7738bbb14be3f6461d8c310a46072c6d08cd9183e28e4064894f150e0e4c5e88a0b141a26dc7338af70e7632044e78c91124a2f9c31c801116d22a245b98d5319d224b456a82d913ce278c59b8c791cc236240b38c3703f629f47ac89e89903253c52f89b71cce1cec57b8ee717763f64618852303962a1c1c98bd10b4e35fc0088bfb19022f9c4e98fa094fb21040df8a7c936f3b9c5dd8fd9187630c429181cb17c22a1c1c98bd1136e29444df8ee717763f6461d89b714a23e244e78c911dce2eec7ec800b187e32a46c28d8118c621cc67a4f899f323fd47e18c62937f3e844df8be7178e17947c449b7936e3b9c5dd8a6f186126de7738bbb1fb230ec5f08c1f1f32002c69e8b9719522a1c1c98bd11862148c0e58f6f17ce2bc47ac8da118ba28e419b86c9126a24cc2d38d311b0230dc50181bf18fe364c6348b37036a2ce45a58bc718a60ecc4db89bb14a93bfe61b89e994a2193c4f44bd58fc614745ea4cf5950e0e4c7738bbb1fb230ec61885230396368461b8bd117ce2f8462e8c1f14721e247c68cf493d33b9c5dd8c1f14721b2449a89330df214745ea4f679da630c452c8f669d973fb44e28ecb16f1338e7f28c369b0b111c6af8d5b086210146d94ecb810220247654a919f822bca765ce6514953dc67f68a5f138e39ac7818d9d1ee2379278ecc891e463e0a6cdc2bd1abe279c6744fa59f4a30da579c44715e61c546cd8f1c97db25344a781e69a1f3dec7988fed14be271c7358d2f1e0638144b08593175a37946368b650fe2002c69e8e33187e28ec5068a09184610146d984311f52357c7958b2f05da0a6c59a8d0f00ae07ec7288cac9c0b3fb452f89c71cd63c0c6ce8e049bcf3fb452f8e671bce381633c8f309e3b29dc6d94f178346169c6bf4bcb8b4e35fa64dc97516e13d0e1e28f429f670af457d8ad519fa109c5af8bc10cb635744f38d5e9eff2bec7bf8cfc973331745cc8b4f133e2d2c7d982551b213ece3ec8b9717a6142c7d98c9a97332c0c5168b989def32b4534873109363e0e7738c1103cd252e171894b0e7d3eb612a8fad0862280c7c18d5e93bb277477b4cdb9796336a7e1c9dd1f8530364ee8c0d1e3a3c5a794c9dd1e512f664ee85cf17b2381461e4d1393ba344a5dbcbed176d2fe65fc8bb69bcf3b2c6f34db193ba36c26dac9dd1b6936ce4ee8db29c1327747044de393ba378a732cecb1cc9343e4ee8d0e9cb327746064e679d96399a60fcc1f176d29664ee8a58950f27745434c1194be271c4a68eb69dcf297c4e3894f1d6d3d664ee8a8707262f447ac8e5e9ebf3d7c2914f8b988630ec5de4a9f953e3e2a71dc9dd150e0e4c5e88fcf1cbd26fe4ee8a8707262f447e38e5e953f3fb452f89c701023ada7faca5f138e3fb40408c7b1fe932be4e785a702b636040d18b65195d37166e280f7053634726e2ca4d17ce089472f4b458b0a39ba7cec0a51f392d065178c7e9987330c6a34bb3960a28ac5cc4ee5949624a27abc6791ead3b7e2a882b314a92c063c489991dc133d645b8cf49bab3754580492d95ee3a2a493c5e51d153b662a8838d149d3b162a88b4a9a233a541a78e8898eb120c57d8d4699eb16a42fd896c92d71ef44b54be395ea29ca6aaca2d1b253b864bc86191df939ce58286491ce619046a34a1596a62e2c5d88e689e673ccc7984ef7981a2f842984bab95e22eac74a4f4f98c62eb4788ccc918063c447a78f7b15e2056c65b800b19522e5c69e8ef71e9e336450a822505360bfc6558ee11f0a294277bcf310b4e36044e78a3b1dee1a546988a5098073d3c66c8da10396148c4e38f7d177639ac6218337142a33247bd8fed1a0a2ec45f08a5f141628245788f0302b62d6465b8f310016164c6098be51bca393c45e8b750452300c6aa8f2917222cdc3d98b2f11a22f1c6878ac9157e1aac6964bb799b62edc7f48be318953b2e48086f517763b2c67a8c7499b7336c66c8da11a223b647624f7b9ef63fa2495c92b124e24b47404ee397c230ae4e38c2b1fd125764e08b8d1da9330e737849e9c9b2b6c5198e429d93253c7648eb697172e145eb8c869fd3173c1c98fe917163b3c7268cc312ba3b342d38af70e76328a4aececf137a25747718edf0f121b247728bb31db236845a68985130227c44f98bd115e22d044e78d3e96832fdc5f385a702b62db47b6800b168238dc5a28533186e15d45f689791db93c8e4a08a991e4529de2188d5e988f2bb44708c4699872e2c6618e4d0b4e2bdc39d8ca29987277452c8cd91b42330c5788ba099872e2c6888ecf13ba296466c8da11832317c6618a771b8a2a7c5a48ccf1fd23c447b686590d9203247268ba10b4e26fc4f889f302b62db40058c3f182638dc71d8e3d1a7a111c74485331d0a2cdc59c8ee7078a21843988cac9dcf3b9c6088c511dee1fec4438c5514e238865978b331abd2a7e5c589dd14b233646d08c1917c22d246678fe91e223db432c8789019239342d38a2113e227cc50e8ba102b62db40058c131c6e38fc7448533166e2ce47d58e7914a2266c34a8a9e9f572cdc680857518a231541d98bc69b8b39342d38cc31e22) (q (ReplayFast.packedGroup 6 0x2ec46648a5919b236840e5852315e2056c65b800b182639d41148b9117c231746218337117a2dd44968f29166e1ecc5e38abf15923ec41ed8d4e94c32f8462e8a5f138e29847e78f7d17763a445e38faf14c23f3c2a58f4f17793ebe7d78f029d233a445308fcf1f8e3de434a8af91d2229847e78c43177a2db40058c1319223de43d989269f8f2be43d985e51d16304c0058f99177932464cd89790f1222dc46b8ba29d2329847e78f7d17763dec4cd8bfd17c2317462183f716763fb452f89c718063cc47b8800b0c62244449d8161177a2bdc5698f0316be38c45e98a0712c60ec47d78bc714a633f43d98f2910823de27d7c99b12f2310c3c48faf18de2d2c1c68551175129865f08c5d18861e245308e9119222f947e38a0b14121ecc21d8d509f8f2f1c7e38fb112d532466488e9117fa2f840058c031f8e2f1c3d98fd898073df45dd8fa099233a445308be1192210ec5e38fc718062ef27d0cf7118da2ef27ecc6410a16178c57c843b1a8e2c0c5838db10862285c6b0496b9ef634f4654897912d63cac7ec8ef302c23cc2748ca6117fa2f8459d8e91140e2bc47cc800b0c6224447188bd31f423de47a88b371106294c5e34f519f423de434a8be11d223e640058d3d140e29844cd8bfd12f23174621878916762b6450d8ba319962ce43278b4b1ea228dc3e98d7b19fe0c147214fa197c23a447cc8b650fe224445e98e31001632a43188af1140e29844cd8bfd12f2310c3c48b3b1f8e3e845e381cb0a4630c45dd8a53166e3d7c59d8bfd14c23a445038af117c23e640058631122238c45e98fc7178e294c59b8d3d1952266c4bc8c5d18861e2454383931cca2a1c1c987bd0d2a3bcc7ee4e659cca2e8c6658c051672193c5a58b27186d3d7e7af8ba31c76193c7a84a5398262b6450d8e891e3e153c6ee8d7b146e2c0c6a48a531a8d38ee7798f71021638ea748cbfd14be271c7748b3b1d2129865f08a0b141229845fe8ad31a7a32a44a1899b12f22f8462e8a5f138e3ba4621878907ee33247f68d3917fa2b4c654897917c2317452f89c71dd22cec7e38bc71eb22d2c1c68e41088e3f042d38d7f0bca3e840e58c869c832f8462e8ca91eb22d2c4cf8b4f16062f945018a5f138e3ba459d8ad31c823cd45818a5f138e3ba459d843b00563e8475681cb1f82321a79acd5b1e6a27dc7d0800703963f0464349f795f2266c6218789150e0e4c0158f351a8e2cdc5d187bd0d2a30140858c369c832b4c57c8e411a7a38dc65489f714be271c7748a0b143e28346af82bd08761d247d081cb1796321c3f9815b1f3236245f489111d1e389c29982291d2d34e67be8a591e7a2eec66c8bcb1e0636842f289630396301434a8d39190e3f645d18f2915e23e641858b3712222f1c5e986491fd529860058f9914c2169c7ca85e51afe00445fd8c0b0f662f1c7e38bbc9f2b2ff452f89c71dd22cec7484e3b857a357a530cbfd14be271c7748b3b1d222ff473e864314c13a465de8c871f42072a7afca8707262f440b086951ebe3cca530cbe1177a31ec7e38bbb178e3dc43d98931917a24b27a8c979150e0e4c61b8e6518093e86543839317a23e827accaf9146e3d6452f89c71dd22cec543839317a230fc5458e830b4e35fc2f28c871f42072a7acc03f088e001c7ac8a170c922c1c7a84f59886236327d0cfa117cd26de49d8fe51e55320e57c8a8707262f4421d8be70396320c6434b27941628345934e65988622dc4cd878911ae2e8a593c7d3164d24d66f18a3516853f664cd8a0b141a25ac5d48f2b16720e3459387d316953f3e7e78c629dcf2a1c1c98ee717763f6461d8c310a46072c6d08935186e253c73289b71e62282c5068c7b15e23d6452889310c1e318c2a2815b021629847484931929e39944db8f311dce2eec7ec8c3b18f63d64528897b183e28e432e8933126229d27acca8707263b9c5dd8c310a46072c6d08935186e3d647cc800b172e3e1249acf59129e39944db8f311dce2eec7ec8c3b1862148c0e58a8707262f4449a829b01262f9c5288a2f1fce29ba49acf59129e39944db8f311dce2eec7ec8c3b183e28e4364893512663fb471d8a51145e3e544048c6318f62bc47e08c6902b6111c6d989e1080a2ce46c68b3318a53e567ac8a5f1dce2eec7ec8c3b1c762944517894f17c2317460f8a390d9224d44998e6715ee31ec634815b18da2d2c4f0863116ca2ce46f187f118a62ccc36e8f9518c538ee7738bbb129e39944db8f31183e28e432e8933126225ec53a4f1595ee3c527acc94f1cca26dc7988ee7177630c429181cb1b42307c51c865d12622a1c1c98bd11cbe3d647f28c369eb33b9c5dd8fd9187630c429181cb150e0e4c5e88e5f129e39944db8f311eb2318c71d822502c22f9c5418a509c773b9c5dd894f1cca26dc7988977183e28e432e8933126229d27accee717763f6461d8c310a46072c543839317a2397c4a78e65136e3cc45f08c1f14720fdc49a89311fda0bdc7ac8e3b1f6a31ec5288b4f02b615d451689e0936f2a1c1c98ee7177630c429181cb17a226dc5f38b5914dd3d6652f894f15e22bdc7fa8e66936f26dc56c8a0b141a2c8c7ac8873128a273c6c08639122e00440d18b6916de38b46c48d8b021622341568de315fa28d465a8a051b0608b47d349459eb23b9c5dd8fd91862148c0e58fa1128a) (ReplayFast.packedGroup 6 0x355e5ba8d27175a30ec7bd8a0b138a28345bc8a3b1aae058434a87bd14963de479580910bca35fc31c8b69021636226abc8d716ea30ec6088fed14be271c6ab8bbb1e0625846054f3d98762cdc45b8f3d1259355e5ba8c3b1476266c4bc8d27175a3dec60f8a3907ee1e245d18ba9166e22dc1858f791ece2be421d8d570bca3cc449d8c32982330446768bba98172dd461d8a3b133625e47bd8c1f1dce3fb452f89c7138a2de46058b75187628ec4cd8979183e2c4470f8ba319323de47fb88bd1ee22eec51c83f718653fde2ef8b3716222dd46938bad1876307c7fb8b151ee22ef45dd8af11ece10ec6ab4c0b9496302c5d187890b2a217c041852b147238046f68e51177639ac78189630762083c5fa8f550e7617946f28f7909363bdc28e8f830e5e0da44438e249eab3b9c4bc8b75187628ec4cd89c51ef62de45258c0b17461654700885f1bda3fb44e38a5f183e1e2451c8bbb1e06258c1078bf5076239ac0418e511eaa3de424d8ef70a3a3e0c1b488871f96395c3978de49eab2d645de4c0b96ea30ec5058a09166e22dc7bc85e516ba302a619cc331ea9387e4ad8ee71fda1e242ca885f0a56396c5fc8e011bda387c6df8fe512c62fd41074fcb96ea30ec7f689c51ef62de452589791476349c5d68b151f963de464c852b1c46252a6b8c2290e6a35c27e5cfcb16bb2d745e54ff796ea349c5d68c3b183e2cdc2ef8ff717763dc457b8f909fef297c7fb8f671cce2be479f4d2796ea30ec6938bbd1d96379c7b58b751876349c5de8ecb1bce31b43188b5f183e38145dd8a390f12032432e8af119da3fb47bd8f3105ee3b9c4e2897b12e2235c4b68c2f0ed233f47948f3f1ef23224534832d165525ee5ba8c3b1a4e307c7028bbb14721e247f68f7b1e620bdc4bd88d717453cfe3d98f3e9ed722dc7b58f3d917a3de2693cb751876349c79e8c931fea2bc44e785a716da002c6548d809a4f2eec54f8af70e762ef45b68b651e2d26c61488cfa99272dd479e873b15ee273c61d8c93177a0d3c4d84f3d96ea30ec5de8af1183e28e45ba8c3b16da002c6098d3d1e7a2cdc45b8d271d153cf661d8a3b0a96266c3c489791e7a2e8a7b5cb37125a304c0058f989b37287c50d892d1b363402530cecb1bcd2dd65ba8a6117c2317452f89c71dd2310c32e8b3b150e0e4c5e88fed1ed6305c7b58b7514c22f8462e8c430f122a1c1c98f8d167629847b58f9b141a28247e08241088e05546be8a911f8610c46d98405184535f6578815b196e002c71a8c1302aa111c1208631143e286c7968ad11afa3ae47608e8b140612f46808cd508622d0c6d94d7d95e2056c65b89111c4e002c71a8c130c62281c56c8a1f14362b4475c8ec11d1612f42a78d011c8628d46f184311af93e6e52f89c71dd23fb46438c7b14de072c5dd8f331e063dc44af89611b422984543839317a23e6c5f08c5d18861e2432e8a87072622dc17f8c891fa23e0c7d88dbb178e0cb47d98c789f372f9c38a88bd1f363d8c20282c317ca378c2858a769f1b318c7028ecb1f1a2eec6f38c3118f62bdc6368523001618c40e58e33182634f45af8dd91b42326c7d28cfd15aa2f1c7928f5b1bc616a47d48c369f4b318c6d08a8707262f445058a0d1412308c74d8a3716960e344b685a908e630dc5f385451b161ea473a4c179956397c0e5852318623ccc5dd8f031c0a3dc44b08c63190e31b4503800b0c6224445b28d3d15a638c45e987f1182e2a1c1c98a0b141a024c7d24c17982e32a47b88af7150e0e4c5e88e5f0396148c7998cab14a61ecc6738b351c75305e5e38fb11eb538ee71d8c3699372a1c1c98bd1166e22dc49688bd17cd3f0e578815b196e002c6098a1f1436357c15e8d011d163a240db84bd17d133565788cb71222389c6be4f2d95e2056c65b89111c4e002c6098a0d141239d47968229097a308c232802b1d2e2fa26becbe91abe1d2474b4f6b96ea29845f08c5d14be271c7748c430f122a1c1c98bd11ed6397c0e58d7d18c6321c5788b6d001618c45b28d3d1bb21fc45ac8ce719aa3f0c6f18fb108622f1c6c68d5f0c92285a7e1cb7514c22a1c1c98bd11cbe072c6be8c631956169c4bc8c430f122f845058a0d116e33545a78999197a293c3b68b391b1630da6bec52318622eec52f89c71dd22a7c57b873b190e2db45b28f169ed7169c5ba89cf1ed6169c5ba8be118ba35f47c68fb118c62f1c15e8fc29afb2bdc4e7873b1afa00445b98fc5166e29844bc8c430f12235c64d8a4e9ed73dac60b8b7514c22f0c2d3897918861e245f08a87072628345048b6313fa2dc45a7891712ea2dbc6118b310972372c7a28ac518f22a345e3864f16ee293c45b8c049ed7318c7fa8af116da002c6548d80953f297c4e38a9e9feb297c4e38ff51bca3dac7354c1796ea29845e185a712f22f8462e8a5f138e3ba46218789150e0e4c5068a091f1a3ec46318bc716c63f0c4fe8af916e218e40d18975182e2d945458c870396320c6d088b7186e3f7e3278fde96eb2ef45308a3b16ea3df45dd8a611476332452c8f7b188619745f08fed14be271c7888af114c228ec4e785a716da002c6548d809e23300c7988f711e2218c47818b5f12fa257c4b08c891f062a846688dbb1d520cb44cc8f291e4a2d3a5bacf7915e23df45dd815b196e002c6548b751ee217947e44b759a0a))) (q (ReplayFast.packedGroup 6 0x17945ae8c449c272f9c7b68f83110e1fec2d38db316c2384c6c08a0318fe13cc0e98b3304aa01642188fad1c163da46ba83cb1d2d2cce51d81bf150e0e4c6f18b4b023a29c45998d8d1abe1e7c5978f9f18f136f61948dbc97db2bac78f4db3856a31fc6c88a2d04aa36ca6f9ca8707262f4452f89c7166e13140da8df317ce072c6438ee89ccf2a1c1c98a5f138e30dc6d08ee90396321a5e6ca87072630dc5e64df39f16297c4e38ee91be6032451d8e671eda2fb460f8a3b110e315471083b31da629625f6cf8318f62eea733ca3b14be3b347338a591e462fb44438e209be733646d081cb190d3eae51d8d57150e0e4c5e88a5f1ede3e640058b65187e2e5c69e87f11a623eac29181cb1b422f9c61b81bf1be63eac29181cb1b423364543839317a23dbc5f38a3b1f32002c69e8d31186e06fc5b287f1172e32a45788ee714be09546348d9114062cdc0da8d81161e388452c898112aa26145fc8ecd17ba2a546d28c4b1fd23c9c72e8da297bb1b245ee81e69be736cc4d38a2d1aaa3f8c63f8b3918f22cdc69f8841128637cc5dd8c1f147203247808fbd18fa399c3fd8bec9c4328ec0df8c3b1886032436487e30a3a29c47108cac9f573dbc7d58f791f32002c69e8d311e562d943f88b97195230fc5788a5f138e169c0ad8f491b02280c4a18c6913c231fc6d98b39166e269c7f1892f1be630c45dd4df3947606fc7f68a5f138e39ac6978f031bca257c4b186e91f7a37cc3a582f31f0637fc7018df1110e1fec6268ed714e221645944fe38f3e3f8c6ad4fab9fda3e640058e3f172e32a47b78af11476297c4e38a1f143630ec6218be1186207c40648bbb1cd637942d3815b1e0636044af8a0318d2278463f87a9036a2f1c7d58ac102b63e645b287f1122238c46828bb1150e35bc5438b2f0362357c2758e609f5733646028f6d1f563e0a51dcd57147630ec543839317a2397c0e5852318622eec52f89c71dd2310c32e8b7514a232ac7f68f0312c23f046ab85a7138e28ec543839317a2397c0e5852318622eec7358a5f1dd232bc54f8de518c6321c5ac892d19ce002c6548a291aae24b45b2815b15e22dd451d8c3b14a23fb4543839317a2397c0e5852318622eec4e38a5f1e06257c62181f117c232ac66c8d05176231a463989e116e638c43d48e89036a2f1c1d98ac11add3f067998e051ee2318c6438f651f82339c7eb8d21966a30da514ca031b0135be6b78b131b5613ac5148e611a42243c5c84caf9aae28ec61d8b7514a22bdc4e94d579aae32bc5178bfd16e1252613480c91dce3bec4208d2512de252439881e699672a1c1c98bd117ce32ca6c2ca87072631e45e64af398c62ef262dc3e118b532be5ba8bb7169a294461d8a5919b236840e58a5f138e3ba46438caf1aad3e4e50d8f929aaf28345048d5717763f845178af31b0a2bdc63d8c6d18d2002c3188de31c6610145fe8c2297332bdc5cc4d9589d60bb46af4d8595e6355c5dd8fe118f628bc578892d18d218c44888b65187e3f9c6f18e2d0fe236142028fe31b1a303c2098d9495e7355c5dd8a1b15e6355c5dd8fe1145e307c51c8337150e0e4c5e88af71e2a3df461d8c6317c230c462e852314de072c636815b1f822f9c48882b51a3e35c463f4f7d9aae2eec7f08f15145e307c51c80c90cba3b9c7f68a0d14123dec6088f7d1ef23cc45d682f718f631b40058e33172e31fc7898b37036a3cac7b3859919f21f5c4a18b3495e729847c9ccdb18c63df27f0cb7514a22edc61d8fe09ae32cdc0da8bc70b32331c52a8b3d1d7635c46664d5796ea3fb452f89c7143639ac7028f031b3a25847988d57138e39ac6ce8f311fda297c781896312c2257c7b88af71dd22dd4543839317a23e4c7b88af718da002c318891116ca30fc6098e3f15121fc45798d9b1ee231b40058e330c622bdc5ba8a0d14123e5c61d8a51145e31a46f1840517fa308a7cbcf7118da2d940ad87f11f2e271c61f8af300162e5c7358d9d1e622dd47bc8f2b1a1e3fb44e38a5f1e06258432e8b349a1f30946218bb7145e31fc59b8bfd1a1d366e6cd8a2f18d2378c2028bef13ce36327c9cbbd190e30ec0e58c4317c229446d0865d04d23e4c5f38d27150e0e4c5068a09181613cc0e98b6f16be2da45bc8a0f141212e47a94b7998f234cc6118b35080a30dc7d48de2981728bc54383931e262cd461b4d2797322f1a6abccdb18c6310c5288c030cba002c5cb8b831ef228bc7898b351e552e660da82bd17312dd65ba8bfd1aad2dd65ba8c3b1a4e2eb45058a0d18162dd461d8bbd1aae2dd46938bad18762de47bd89fd1e62307c79e8bbb147219743c48c1b1ef224b40058e3317ca3d2c7964c0b9e56042c2a28d8902be30fc4968bbc9837193c4bc88b7166a25c45d14f3d96ea30ec6ab8d27175a3dc47d0800b187e2ef46098f3d15e6343c7bc49fd9aae2dd461d85a713fa068c5b28bbd125b2bc40ad8cb696e3169c5b84b799aae2dd461d8f7b138a2de44968c1b1aae2dd46938bad18763dec5058a0d18163cc4085854505fe36247bc869304462dbc5fd8f4b1e5a2ef2496cf2b01261be45258f79139e179449281a316ca3e645de4c0b9416283404889cf1de618e45b4810b1b11306e6ab8b751a4e2eb461d8f7b141627145068b7902c21a543de8a4b1ef23cac04885e5183618e45b4810b1b11) (q (ReplayFast.packedGroup 6 0x3b7a7f2c93b1fc93c265768f089de32bbc7784a5d92822972740cd0d1d012dd615e84311abd3f8615e84310a16357a531ce5914c614c2770c9991dc1308659d8c209fd33fa47b8cf711fc21cec5ba8d2f14a230ec5de892d16ca3c5a7f0cfe11a5e2dd45db8c250cba294461d8f7b147626dc7984fe196ea34bc5288c3b1fc22eec5058a0d14363e840488f710e76282c5068f171796300431c8c9f16d23af27d0cfa11c0a15140058cdb1a7a042c6c44f719a5e3f845dd8b7514a230ec5058a0d14363dc454f8cdb177a3e640058d3d1e5634bc7f08bbb16ea2edc6128a5f138e39ac6f28a3b14a230ec5de8af11fda3e640058c131f062dd46978bb7169a294461d8a591b16314466c8da10396148c6828bb104522e4425e8b171fc22eec5de8f99001632a45b28a5f138e39ac6f28f71184a28ec78b8d810bca250c7bc8f2f18c53e0e73a8f791eda3e0c7448b370192315439783691f453cae795809102163622631cf8306523e8a6c5c4bd0f522dd46978a5118762ef47cc800b1a7a282c5068d8a9f472dd46978bb7184a221c7d14d2f9a5e318c7b88a61177631ec7c98af1125a056c318891106562d9471387f11c3634bc6318f71177631ec4968d550015386e6f182550862382c70d8229097a2fa474b83cb1abd386e6978c631ee22eec63d892d001638d46098af11cea386a631cc63177631ec496800b1aaa36cc0da8b3718c62eec5438cb31aae3d947c98c7b125a24447188d1f0c6237645af832b02b628e40648e871bc6095464682551b6606d45438c6317763d9463d892d122238b47188a89187e2d940ad8af713d631a44fc8bab07ea08a475c8ce8991b382c6468af71476287c5078a0913c612f47a18d8515aa2efc6b5814d15ba3f6a6d9cc63177631ec4968c3f1b652a1e6318bbb18f624b40058c13150d318e7b28a391a5e297c4e38e6b1c0a3c0c6ce8c63175a2ef47988c031e9e002c6098f1d1ef22a1e26289309e3b3fb44b0865d1e3a28ea51ccc1f1a5e286c6218a3919b62eec7024f6595ee307c6978a3b1aae3d945438c3b1ef63de47988225127630440da82bd19ae3dfc32e88df1e5211dc51c8ded1e9a2eec5a38fa116063512608cd571a5e2a1c61d8f7b1e6228ec49d8f651ef208946088c1f12b63b9c7f68b9313520954218805919ae197430188df08ee2fe451c8e01189a37b46428959177626741b889631f42083c1d8832b17ea126c70587e31f062cf428e898a9727335c7b28a8718763de46088c1f12b628ec7738fed0cba180c46f847717f231646f88c8512b2257c4b18bbd1a66056c794879f16162e4a6a2c91117a6351a4c5c3691315335e51d8d2f150e30ec7bd8f31136e042c2ba8cd71a7a3512646cc8d00b224441958b651c623eac7054a87988619747b28a5f138e34bc7748a3b150e0e4c5e88d2117c22e6462e8af7143e35545a7899f16960954218805918ca2b540eb8d5f1dea111c0f48bc11c623f52632cd2f1aae3d946218be117322f1c6aa8b4f18ca24b462e899f1696095469e8fa9172e364459b8d9300b210c445d8dd91a76196c5618d5e9b27285c6ab8be1172e31746aa8b4f133e2d2c12a8d9313f2364459b8d3d1a5e3ea402c843118ca24b471b8c1317322f1c62180c91eca2a1c6c681e90fe238c45f98d3b15862dec1fa8f33147624ec32e8a8707263f9461b8a8d180a0f8420789489e6714cc79989e30a462a0477c81ca96f7287c5bd8bb504523f4a690c00b125a35140858a6f190e3ccc0e5893b1b4234845f34d459a5e35145168afd0a162bdc56c89c51abe36345208dc51aae2b6415a84f3178a2e747418ddd08f2153c1828d2316f537166c987a905121b9c6d48735036e0c445bd8daf1d66190a6a2c50b0bc6355c6a28db095872cf45628a3b133a2b0c19b8a5f138e3ba46ab8b2f1a5a2aac5378c871e66072c49d8dc51d5135566ab8d2f15a62e5c56c8afd145a355430a8e4298cb2d943f886311bb2355c6f18d458862357c6c681d7142d34be6978af71aae274a674cfab1b72279c2dc8d4519d13ae67cc800b18262dec3d489111c6218c44e28eb91d6630fc0ad8a0715ee2b6450f8ad518ca2b9c4f382d916163a9c6dc8de29f57287c5238fd31b5534be6978bbb1f563e4c63d8f6f19663e640058c131a7a34c45e68ecd18762f845788c1f147203240ad8ccd1eea3c7c5e38b370b323fba666cfab1a5e2eec7c98c7b1ede32cc7cc800b182634f46988bcd1d9a30ec5f08c3f183e28e419b8ccd1b7a30ec5f08c5d198e0dc475d4dbd978e06d46d94fef94760f1428e8cac9d9b30445de8af11d9a307c51c8a3b1eda0f140648ee71fde079c59b88870ff62fb47448dbd199934be7d58a3b1a0a2ec452f89c71cd634bc54f8de518c62eb45798a5918862f845788f6f1f3233640648f79001636847b68c131a7a072c7c185231a623cac44387fb1f0e28ec59b81b518aa0ecc5e34f8797da3a245c88dbd962e36f2766ca5f1d9a296466c8da10396148c6184fab9f563e1c7338df30a1632a45cb8c35166e13140da8f8b0192297c4e38ee914762a1c1c98bd118f62ef46438bbb1876072c7358be117ce37945e38f6d076631547c14df39be62eec7d58c7a9be73eac7c38e671be63e2c36480c914762a1c1c98bd114be271c7358de5177a30ec5f08ee918ba321c0e58da11c26) (ReplayFast.packedGroup 6 0x321455a892b1a1a37e44a08dc301023b0c525cc2514760e4c5e88bd70a4630c45dd8ee31e2e28545258c4d1f322d5c7e24d379a6e259c67d4a0d9bda37a41078ebf127e3a7a505ca0b1419316e6128ee312ba368451d839317a22f5c2918c31177631b459782bd0c923c5c63c8a9718b524ae51d839317a22f5c2918c31177625344954d199d0a34626f7cdef1be2310423d8b291b2d282e6268af9163a282c0034ab794760e4c60f8c6d08ee2aec5838b0318f22d1c1f08df6936f28ec1c98bd1136e2f9c79849b795f210ec6a38a0b000d2c7615e8c251a8e2c144e64df595ea2a2a7dbc30f18fd257e61f8fe29db325e476c4997935230945f08987175e28c45848afd142a2bc44e58f9893171cc44c54a1594760e4c5e88c251dc628546974dfd9ada26cc6964a6596161e7c75a49bb937630944d18477183e29946428dfd17c225647f48c6d13360e342a88a4f0106395451d839317a22f5c29182b3132e353c5d78ac9146231e43cf895f17162e446a78abb1d6a18c47db495f984a3b8c5d88e6916a634ba4ddcda11e612ace6128ee31b4225726fecc6d13360e342a88a4f010639546fe859492b331b44cd89a3071a11dc60f8a65190a1544527859514760e4c5e88bd70a4630c45dd8d0d17f22564636854b134611dc60f8a65190a15444cd838d149e020c72a8ab31cb60a4442f859514760e4c5e8897d128222644dd8bb1170a2e2c7268af11b42257c6fa82b31dbe0aac2cc8a5717ce2c744db8ab70c6232da4ddcc251dc639a45a98ed492b324ac4ac88710b1a0acc52b495f99de257c4dd8ba495672acc1598d4e94cb30944d18c6d13362be45818ee314760e4c5e88bd70a4630c45dd8e6b1b3a34345328bf1160630944d18ee315f230f46a389b11b422572532cc4d14ca351c6a48b2f0dd629a44ae892d1b422f9c5958d1b0d2a11546658ac7195927566868bf901be2752534cb03189a29946a38b2f134631b44cd8a3b07262f447988be70d2a126c66580831ca229a2532c007187e127c6128a3b07262f447718a6517623e645c549d58102256261ecaf914760e4c5e88c251dc61904003849f182630fc5328bb11716393c1a78e94936331b44cd8a3b072630945f08b2f087613e42fa8fe918f2346c23f854b1ec210e406c8e5b13612fc66128bf0942b3dc450a4b8b9ee22e2a4ebcf7113ad376e7b88dda9e333dc478c4a6d9ee229b27f4cc3d1fd13bb67768fe897af3dc45eb4de19ee23782722cf711c89288e7b88a22975f2ebc7f44acf9ee22b3a68bcf711a2d39367b88c1894373dc45d04ad982b63a4a759ceb31bbd2fc630d89cc93f71eac4fd4ac79c3a0142558ca350b0a2ac255bcfe9184a268c51d839317c22adc55d8ac9158e31e45d78851146239ba55bcab71a9e22545f84c718bbe3212636cf7114760e4c5e88c251dc631b450a8d2e98db3dc46128c1f18da31642368ee315e231c46ed863093972b6c4e54c6d94760e4c5e88f311cbe28d46368a07184a3b8c56c8af1143627345848e4d184a3cc46368a0d13aa27345788ad914760e4c5e88e5f146a268c6d08c1f08ee0c3c62689b7176e32145f382b30aa20ecc52a87f51cb6371c17f86f9149630dc4e7809116ce3602726ce8917da3a2c2a78e4d1392273c7b889d91bb6369c4478ceb15a139367268dad1ce235340368e7b1b5d286e7b88c251dc6376c32149d594760e4c5e88f311cbe309460f89d5166e3cc46128a3b07262f4460f847715e2286c5db88b70bbe2f9c6428a8b0c622d144e649d598b2275458489cc93ab30944e68a3b07262f447988e5f146a2cdc6128ee313aa2edc45b8be70b0a38547364a1b945e27424eacaf1146a27545c08e9493ab27540054b818dce0d3c5c08d8e968b28cc5828b44989b309447989cc93ab28bc5cb8c7e93a309545458c671b1d272e31889cb13a227546ef4dfd9bfa2afc5fc802d07b6353c5548ac51a123132636cc251dc631b24cbc997158e293c6a78e55010531b67b88ddb0c6231b2506cf71184a3b8c51d839317a22f5c2918c31177639ac6f28d2e941730947718e14936f309400f89cc94973dc46128ee314760e4c5e88bd70a4630c45dd8e6b1b3a27644ed8a4b12513cc67b88c251dc627045c689d71f99371e46b896c9c2b3dc44ed89d91c292636380898d1b8d28ee6128bf913b93dee3a88e929e2f39ac6f28ed4925b253461d4ec5946e273462e8ec5178d344e5a689871a252ef656989f313de390a5a8cd5b088e30fc5f149c39386292c5a84aed976e2bb45a68e5892bb3dc460c8ee912b927364e68fe8935326a462c8c1e98773adc697c9db13b23f32764ceb71da93c867f48a1d15da3c82495cc251dc624aa686cf71184a2fe44ee839317a23b8c7648d0c9dab276c4ec8ed498eb0af463a492b9d6e24aa4e6cbe11e41268e51b8c29183d3ce60408f38934326847868c2513b93cde4d089a31e6d251e5168c7e9da72f1c76989dc92af3fa450c8baf1a262d345f049d395ee274a4c6c7570eee2632665c9791676332a7abc9391ead3f1657b8fc49657342c5954a1192ae28425f8c94717e13ace4ea8eb29a9b27546a64e85939a3a12592c9cd16492ca64c18b2895db29442984be197c214c27f1c4471fc52ece2418bb2948b0be45224c75960a31d27b0c9791ec13bf64bc8efc9eaf2a6c7ab4edf8bbe)))) (q (q (ReplayFast.packedGroup 6 0x30944d1838d1c3a217c4bc8c6d17c2398c4db8fe89f7b2f8c50a4b479c3a217c4bc8c6d184a2f8460f8477168e3ef430c85df149d3ef66428fbd1e6228ec1c98da1183e316470e885f12f231b44cd8c9914760e4c5e88e5117ce2fc421d8c251a6a307c62c87d30876392c3f88d5e9a6b27345828af91a8d326661b87bd0c9e2e8c57c8c99000e285461f8df49f7b3fa42a588d7197532666128c99179139466368e1d10be25e44cd8695116e235c5d14c99960a2732527ce1d10be25e4636899b11ae293a70ecc6d133630945f08c1f08ee38747f48c99142a394459b88b70bbe32147de8c59168e34d47988477183e177c64288b718da266c6d08ab7189939467288477184a307c6f68bf9134a30f46428be11c3a3fa44c38a149a6b0f8469a498797c6261a728cc9918da266c4bc8bf9184a37b44d2838d149e020c7288477183e2d1c61e8c8517c238747f48a1518522c726f6ca1508ee309460f8c3d190a2bd45f08e1d1fd232646f68deb1be225e4636899b1a1a269c62c8df715762b344d78acb175e235c52785950106394462686951256262c5198c5b08be2fd428e8c7c9317307c4d38c5918da262c1d84df7984a307c4d38c5908ee30f46428be11c3a3fa450a8c9918da266c51d83931dc637dc59883e113762a8c0c4895d1e1636846fa8ab71ca926ee636899b193237dc4dd859507c2309460f89a718b2285423b8c3d190a2bd45f08e1d1fd237c45d788d7160a3afc5988af514760e4c63686951e1637d44888b6517a61fc46838a471b313afe75f898b184a2f8470e8fe908ee307c61e8c85010624ac7288ded1bd631b44cd8d0d17fa14b45fa851d18f93afe23b8c25183e30f46428be1175e2c14636899b193237dc1f08b31134e316450a8af51c3a3fa451d83931e1639545454c4d95ea28ec1c98f0b189a351c75f80069cab2bd44888b6517a61fc46838a471ac126ee64c897918da266c46b8a4e987b3264636899b1dfa30945f08e1d1fd228545038c9912f231b44cd8a3b0726307c23b8c3d184a2f8470e8fe9142a25e460f847713762cc463683e1010639546128be11c3a3fa464c8a3b072626a45978a55156631e410980b31a3526ee5a389bb155e2cc4636899b14760e4c6128be11f3218c45598d451d6a29945848c79175e09e45514c3d987a2d1c4dd8aaf15722ab47cc8631156635145328c791bde244c5d789419612272a61ecac51bed35166128a31139926a66128be11c3a3fa450a8f9916ca1fc46ad4bc994760e4c5e88b37116e2f246a34c99984a2f8470e8fe914760e4c5e88c1f08ee32644d48551190a2c0c6a28b37116e2be47de8a1b17ce10ec61e8d469a8b11dc6128c1f1932154464289b513522f8470e8fe912f231b44cd8d450d2a2e8c0418e51142a30a458e4d45993211dc6128c1f0aa232145f08e1d1fd2261c5f18a149f7b2be45818a3b07262f446128ee317c6351c21d8be712b92c76636869512f226ec55c8b03184a3b8c51d839317a22f5c2918c311776313458e8d470c92257478b8da11f7a31e2614c9a912f226ec55c8c28930f31344d4897913762ae45818a3b07262f446128ee31a8e10ec5f3895c97c7001c61f8be29853001c61f8a72993332645fc8c25134a307c6148be11c3a3fa44c38d45175d3afe61f8df49a8b11dc60f8619190a2c1457c8c4d14760e4c5e88c251dc6257450a8be71bea10ec6a24f0b887619247854c9988ee309460f8bf9134a186464289ad18522f8470e8fe912f231b434a88b711ae32642ca80831ca22be475f4c5b960a2c7c62d8c4d198524ae4958c251dc628ec1c98bd117ae148c6188bbb1cd636746368d0d17f2250449f8df91656282c0c082a90e620da472b4ebf9bda37ac6f88c6d1a1a2ff44c58ebf17ea147463e498b925630947718a3b07262f445eb852318622eec7358d9d17c231b4686818909362ebc5958c5b160a28544c58df5189a2cf44888bd31ad138765fc8e1d08fe0d5c4d24e1d98da34344958bf91c3a22644ad8df89c3b31b42a5899b17f238744d28f611cb60a442958477183e2d1c6f68deb1bd225e44958d0d130e37ec6fc894114ba31b4686892b17f237ec6fc894112fa152c4cd8e1d134a3d842958477183e2d1c4bc80811d8625cc686892b17f237ec6fc8c6d1282152c4cd8e1d134a3d842ca838d1bda37ac7018aab13261b7407f8a5695572fd45fe820e9c0734344958bf91bf637e40408c6d0a96266c70e89a51ec2396c2ca8e0312f20e342958477183e2d1c6f58aab17ea1b7453884dd1ba60acc2b2899113762c646bc4aab98da266c2a58ded1a1a24ac5fc8dfb1bf225045fe820e92e725cc5558a4b18e2256252eca5d1a2a2e945568a990dba25645fa88b71d3e117a6fdcc6d0a96266c5fc8e1d134a3d8472d82910b2a380c6fd838d1bda37ac4bc8d0d10e216345d28dd312ca26544c98a7103662fd45fe8969041d3876636854b12f2266c46b8ba91cb60a4470e8d37165e31b42a5899b12f237dc46b8ba91cb60a4423b8c25183e2b146428abb134e31647718a3b1a6e394c183895d142a36845aa8d1a9ca731b42a5899b12f237dc56588d71752396c14880831ca616545668ac51bd634345068d371c0624ac7ce827f05ae2e944ea8d76941b2fd45fe8a0c9c3b25e4636899b1bee2fe42a588d71752387423b8c1f158a) (q (ReplayFast.packedGroup 6 0x3b3c63089c313a637947b686591d571cc41b48dc898c33b8c612865d19123c8c32c4ba79762367c6ce8ee3178e31744d68a371696209c7768cb7145a27c42028ba7139e270c6308ee3143636845e38c5d135a28dc5a588271dda32dc5168a7b07263aac59b8cc5190e3b3c7718a1b1b4231744d68a37169632dc5168bc7184a0cdc53d8ac91b6e111c32d8e0f17823ad45718ae513da3b8c5e38ecf15822afc62f8f09150927b66fe8b2f051611ec62f8d1b05b23572755cc7914ca196c6db4c6198fe0ad42798b9d1d6a2b8c7444ba79dc626b45e38c5d146e2d2c4138eed080a32dc6628c87145a2bf4612833713ea27bc4f889f3174e390c70b8c610a163aac15a8abb15c631fc59b8d8d1ab6279c4f68b2f1a56309c6fe4db7966e286c6d08ee3178e31744d68a371696209c7768cb7184a032453d839317a236346ad810b09d62cbc61b8d1b098a2f9c14d81fb195926b67718b4f18ba267c5a589ad196e29ec1c98bd1184a3b3c66289ef13e227cc6db8b371b2236dc59b8cb71dc62d3c62e899f17122d2a6c8ca1b1716321c5d88a8f1b3e36445178c7f056a2e747448adf15ee385c6f28943139e270c78185931f7136467718a8f1b422cdc65b8bc7184a197453d839317a227c44f98e5f04aa0dc45f38d91056a2e747068b950bca270c7f28c9d186d36de7718b4f178e23bc7768bab1dc62d3c6db8bfd196e31744cf8b4b04aa2f1c4778eed14f60e4c6628a1b190e368454784311e8e01645478a7b072627c44f98e37193a14cc61b85a718cd3d1e2f1850b1e8e3b8c62e899f169610c44f889f3193a15142318e471bae205c68c4f47986e3d1c4e18fad126e36327bdcf7b08622dfa5d5cee318ba2d3c4cf8b4b13c311b465b825514422bc454589e1001624441958b65140638c452287f11a7e10c462b8e0b1d4f36547534c6793863d1e7718c250cba3f926dbcee3178e23bc7768c5d133e2d2c5628cb714f60e4c5e882551b6e29ec1c98bd1170a2e2c7268af11e8e319c5454db7976236dc6cf8d9d196e3b8c62e899f16960954612865d14f60e4c5e889f113e611b45788bab1516002c6098b971c6e393c64a8ce71956299c2d38c9d13863b1461b4db79436397c7a382b5172e38342858a1b1b4233146438d9f1b3a3b8c612833714f60e4c76789f113e63c0c21880591b6e14cc59e85a71386357c6c68939165e3d74696859318be30ac6378c430f1229447b88abf14ce24e4218894f129a30ac6378ab9155e310c0648a7b07262f444f88ba118ee31240058a8518262e5c60c8e891cea3d1c59b8be7133a15b479182251b96196440c873119592e867b88abf1856310c32e8a7b07262f446628c8717422a146d088e11c92311c11b8b971929392662387351cbe39246d5854519c529467708a509d8b24e459a4cb79dc62f1c50e8f21196e3b1458d4cb79dc62f1c7908c250f1232dc71f8fcd1dc62f1c79085df184a0cdc3c48a7b07262f4462e8cc513e228dc5a5838d1436321c4b68a8f1dbe34245978a8515d6340474e89cf1386183c17f8eed17ce101455282370a163c3c4f38d58996f3b845a74d0195d628844f88a1d0c861a2473a8d0117d938fe5788e3f0016056c65b4d2993ea28844f882211a513f367908ee3178e309453d839317a231744fa8a2113e23f345a78a3716963bf44cd8e5f1c9a286c2ef8d0915e22a141108e3f046e18446944efd9dc630943c48efc9a5334a469580a11d4938fe5788a2113e228746098e3f1d12393c6804fcd9dc630943c48ee097130954749800b172e3642781cc7b17763c0c5c38cc51b3e321c5c44b8d9276206c65349c193822e344eb8fcc984330dc6108be69253248c4944e699cd22d4c6974f7384423dca512ca251395322649d82251911301e72c8c07140230b45a54aef95de03e46a44d0985660cdc2ea802d157e34245548d4e94f3276c4ec8ace9da719045cb89cd1456120c63f4c1f9da6307a749c46d1d2528ee5e88393183e28ec59782ed0e92104c109846517d629e44e689dd178e284c4d38b011e6e2bb450a8a3b183e29e44ee8bc716022bb45158a7b14de0c3c66e89ad14d631ec5dd8a7b15823c5a535ca6b152e2e7c58f8ee9061e28ac564833706e234b459e82551b1e13cc0e98e6f1c162b8c5c04ee99a2e321c7748ed494d731ec5dd8a7b1e2d33765648a3b066e29ec66e8ab9157e2b045c08a6b04aa39a46c78bb103a62e4404a8e0a94272fac5e88393165e307c53c8e5914c62804509830f176d2856515830f15e227425dbca311612337c6ea84f318fd337e5188d1319bd2dae5b58d8c942728ec19b8f37134e2bb460f8a7913ba301c5e38edf169529e653c8a97142531b651d89dd14c62c045e34d139612101475a4ee593b627647724f3b88e611fc4b64f37983e3cdc4ee8a631e7631724e6cd131399264e696899312dd265e612899718da2edc50a8c1f18b22bc44d18a2b061e27424d1cc251399265e4cb89a298db307c63684771336387442f8b47134632146128b471346387442f8c6d133628ec1c98bd117c22c0c57c8e631996152c34a8fe9130e2f9c3d9843b1a8e2f8c50a4987984a2f846368b471346266c70e885f1cc6332c2a58fe90d2a261c50d4c85990a177c76c4e63968e2be45818c2513462f84731847f1fd23ef45e48f309cc722dc59b8b471606) (ReplayFast.packedGroup 6 0x8dc4fa89ef144236bc57c8cb69b5f36bc73d86490f3e341c6b084eb13ce3c3c61c4db1996e08dc2ab8a7b07262f446628db108623f845dc843b0e92286c6d08be71de2016474b8da90a8a169c61b8c871dc6309432e8ecf151e270c7628f02977336c4218850b1abd3c365c68eec9de332dc3028ef0996f3b8c65b8f0d1dda2ee453d839317a22e2c5a4800b172e24443188b851c9a36845d38bc7184a0cdc62e8cc50a462eac51b8a2d14ca2d2c5748c7917222b2455f88951e0a251a786cbb914f60e4c5e88b8b17722e147268a7b07262f447868e5f1f323c345dc8b851c9a29ec1c98bd11cbe32dc749800b172e325a7cccf991dc631745a58cb717722e147268da1174e2f1c6128a7b07263314291800b12222e5c7c28c370dba04745748cc117212ba67188d1f15d234a2786cbb914f60e4c5e88b8b15e23b8c6128bc71e1a2d3c65b8a2d177229ec1c98bd117163ad47df8c5d146e2d2c5c28e4d1b422e9c662852313e227cc539800b122238dc68f8e310b4e056c694853317222ce42ba8895052a3e3c6e84fbf95fa2ef40058fbe9d6b3b8c65b8bb914f60e4c5e88b8b18ba30945e38f0d169e28dc5a58a2d170a39346d08ba7066e33142918eb514e62b845858ab915d231e45c8889513f52c2e57e89ef13e62c2c2c88ead1d5e385c7158c15118635924fdcac913f53ad64f98cb71dc630945e38f0d169e28b44f78afd0016390c5cb863118ba28dc5a58bb9170a39346d08ba7066e29ec1c9837d1d6a251c5858b3718f21eac4d64bb997622ee471e8eed1c72304c4f88e4f1c6e367c6ce8ee3178e30940f88ecf14ce373c65b8ee3184a197453d839313e227cc4bb89390cf235cc653815b161e1c2c3ab85331fe230126e7c9c3193e37945608a931b9d38e60058f989b9f02046e74e3d996e2ee45a4800b1c7a38e45cb8c131c6630fc1958631140e27bc4f889f3143a27845dc8ecf1762056c7718cb71692002c71b8b97187e0cac4888631140e367c5d38bc7184a0cdc53d839313ea27bc4f889f31a7e169c501853318fe095459b8e091fc6340c60989f1193d340e6f28ad71582340c63c8af11b6e377c6028abb1ad927864f08e4f1c1228b47f18b7d1c862bfc5928e7d17fa3eea5dccbb11b3e367465b8ee314f60e4c5e88c5d1d9e288450d8bb91386333c72f8f411dda3c0c49c8f5d0b26379457b8f07080a2d3c4cf8b4b04aa10c402c8c950fb2074c5cb8e31148a382c2858ea69e0f3b8c6d08c250cba29ec1c98bd113e23c1c5f38b35186e042c5b58f849ebb2ec46cf8d9d1772270c7678ee3199e286c53d839317a2397c7a08eed1e0624e465b89771b42309432e8f5d1ae61c2c61b810b1f0a2e5c2858d8c9e8332dc50d8a7b07262f446678e5f145e2ec46cf8d9d1772270c7718bc71d9e3d0449c867918c237944bb8da11dc6309432e8a7b07262f446b98ca70e161d5c6104f419e063b3a630c6791dc630940f88ac11526373a667cbfd177233146438ccf14363b3c7818ee3196e2ec46cf8d9d13862e9c5e38a7b07262f4461289ef13e625346308f4117ce2d3c2628afd145a31fc15a8e831c2d2e364bb8ee3184a197433c8b8c9773286c5d88ee31772286c5d88a7b07262f445ad8e5f14ce3b8c65b8a2d178e29ec1c98bd113e23f2459b837117ce17945ca8b7319ed3f267718c5d146e2d2c6cf8ba7178e309419b8a7b07262f447678fc90bca1cec5f38de5076626b27e4c5a71b3e3b3c7e48cb7145a36845d38ee3178e309419b8a7b07262a4c6818f3918f23bb4585879f1d6a245c6bf4fc99bca2bdc6514bb9969e32dc7718c5d133e2d2c12a8bc7158a367c5d38c25066e29ec1c98bd11d9e27c44f98a670b4e01647a085331cbe1d145dc8a2f1f922dcc0e98be7193e30746f28b37158235b61d98d6c935b0acc52a4b5b939e3a7448b85a71b013d062b68f409f9317942628b5b1f913d065628f40974f3b8c5d38b851c9a368453d839317a22e2c5e38c5d135a28dc5a588271dda26d44dc89b3196e28b46628523184a0cdc2ea8a2113e23db45c88abf15e236dc6398be71c622fcc1b88e99005a37246798a5b1642147409a8aa9162630dc68d8dfd06f22cbc5964b4995e229ca5d3cee3178e31744d68a371696209c7768cb7145a28745d38b49080a3f9c7cc800b0c622d947198e391c7a29943f88aff1b1a042c5928bfd18452d265a48e4d174e3b8c5e38c5d135a28dc5a588271dda32dc5168afd13de27cc7b68a85157e2b644af800b0c622d9472187f11cfa274c73f8af11dc62f1c62e89ad146e2d2c4138eed196e28b457e8c25066e27d44f789f118e62dcc7448b371bbe2aec5208dfd165e356a7b6ccb7135a28b451b8ae918e6347c7188d2896932e9c4d68cb7145a29ec1c98bd113e22d2453d839317a2397c5d88ee3178e0dc4533894d129e3db25a4cdb717cd257e4af8ad89b6f2bc47278b7318e52e9e5d38db7166e286c53d839317a2397c6628c87199e32dc7678f0316923db42628be69b6f286c6d08ee3178e31744d68a371696209c7768cb7145a29ec1c98db7143629ec1c98bd1174e397c7718bc7135a32dc5168afd184a09a476789ef13e63c0c54d86b51a662f9c63f82b509e62d8470b8e7d0b4e17946bf4db798f229942798c7e9edb2ec46cf8d9d1dc631744d68a37169626d44d98cb7184a))) (q (q (ReplayFast.packedGroup 6 0x2ffa65ec9791ec232f4654c35716953a0672c88b71dc2235c5a58c071db23b7c2a882b312e20d6c4cb8cef1b763a024e5cb05139529564138a549e77120c4e64e45982619046a38b05139928be2418a2f18fd32c63b189cc959f007c4e64d0b80b6342c5674eab990e29bc5c58a6d1a2e2e4403683db15922faa705c1cf1c15265e755899694f332c453c4c899c8a32227bbcf77132d3e067228f8097ff2ffc79d4d099a12265a65bccb71952264a76ccbff1db1301e5ff8c069c2b32c470a492d996224b261dccb118753b266588ec89e2f32c478b4b019602265a791cf23132d3b7e65b8ede9dc32ffc7704f6197fe3d826edccb11bb53c666588f189b7736ec4cb4efb9df6265a678ccb119e1270668e89c09bc332c46f04a239962288a567ccb1159d39ae6588e6a99df32dc6774cbb97fe32ea52accb714a9349657a8d249a5b32dc6964cad995232b24b7cca912dd32e66548cb897532ffc5d44cbd97fe32f2653ce45194d29d67228a7492a325445084a31801628c44a04be1996228ac6f04db584aa36d2564ccb71592103c1b88d2c96972d2c5f04a999c8a265c54c893d1b762a844be86791b8225dc653898d1ae5254665889511d6d3176791899696972d2c62e4edb97fe3b6a5a7ca2b132e2a6449e88f3160a363c2798e6f163e36ea6e4c99711ae22dc6e44b4b969e2d2a65bc337132d2ffe3c4899695eb09a44cb4ca98192265a722c65d132d39a66588e68938332c44e04a31996228c47224b4f946e2d3a658ccb119522bd45ff8c13196e3b8c612878914f60e4c5e88a1b13e639e43d98f211dba2f9a658cbff182632dc4bc8cb099532bd45ff8c13195232dc53d839317a233144f98b371436321c6d08a8f1cf21ecc7908be7147a32dc5ff8c1315ea29ec1c98bd11dc639e47908979143627cc3d98be715f2368459b8e35195230943c489f11d1a367c58a8ad1139e27bc7798b4f186e26ac7ef4d9f95ea29ec1c98bd11dc62e2c65b8af917fe304c4f88e8d1cf23c844bc8a1b13e61ecc5f38bb11b3e33146438a8f166e30943c4865d1d9e379439d89c305fe2e8c65b8bff182639e47908ed11dda0af45818a35080a2f7c3f88d5a97472d3c4d58ba308fa29d46278961170d28f651e82ff0df2270c61b89cf1de528f67718c250f1228f2658ce791e412e1e5c38ece93e72ffc6098cb713e23c6a4f7cbff13de27cc6584af595ea2bec5ff8ca90b4e273c6c04afb95f62ffc71b89f313e2056c2d3853316722d947768c13196e3b8c612878914f60e4c5e88bf71cf23c6c6738f21166e11cc768896c95eb2d947768cb715ea2ffc6098ee3184a1e2453d839317a227c473c8f1b1cea3c8459b897914ce39345f384731da228f2533cee3184a19745478b8513862ec43078a67127219e46534a3d91ae25b2768cee318ba11fc1ab8ed096cb32dc7718af515f629cc5b287f117fe304c612878914f60e4c5e88c5d13e228f472189751a3e397c7268a8f1386315c73c8f1b1cea2dd47908b3719ce2d2c17f8cca98af315c5ff4d1f996e2bd453989111a3e18c47218a031d3a378c778846d16ca1fc47138c3f0656281c4fa89ef126a10c46af86490e922b5c74b8ddf1aea07bc1448db89c8728f465b8af514e62ffc721893518ad390e4f989ef140e2ffc7218ad3147b32dc57a8a730c62281c5ff8e37182627d44f789f113e628f45018d3e947b390c4e7815b0b4e14cc51e8a17160629946ef8c9f1cfd2bee57d8bbd144232dc57a8a730c6224445038bff1c6e27d44f789f113e6056c2d38bfd0a662e345018d3e971b28f450b8b0314ca2b5c6ef4afb9dda2bec5c68f20942f2d943f886311bb232dc6f18a17149219246af4a3d996e28f47bd8de2971b32dc5ff8c131cf12ef65108bff182627c464f4afb92f22bea510cbff18ae28846cf8d9d13862ff465b8af514e62d943f88631140e2ffc5338bbd171a3bb415e8b751bc6290c5a84a21996e2ffc6098a2117fa359c4cd8b3b1dc62ec45c28e4d196e2bd45038bff182630943c48a7b07262f4462e89f1143a2ef46bd8e75146e2f9c5a586951995288673c8f2095f7152c57d4d6797fe304c65b89f1166e3c6a57dc99b1dc630943c48c5d1ec22d2c51b8b4f06ae32ec4c78cbc926b2d943f88631196e0af46af843112692ffe65b800b17fe2bec5398d671762367c6ce8a7b07262f445108d671762367c6ce8f0d13862ffc39d8cb715f6169c6514a219436368472f8a21196e2ffc57d89f10e76273c2d38ca09443270c65b8bff15f6288477687c704e21d347718c2514f60e4c5338f5718f22c1c08c8d5c9e1b299c5108f0c9acf29ec1c98bd117152ffe53d839317a22ffc6b38b8a97ff002c65b8bff15ea29ca5ffcecf1762367c6f28cc517fe286c6438da11a822af45428ecf1b3e37945338a211dda08dc7718c2503e229ec0408f0f1626138468d88eb19a5350650d8bff1762299c5108eed1a822a4c0408ee3184a07c40738c8e9a83190465b8a7b07262f446d08c79160e3504597886117ce1ecc6a34d419dc63094549808103e235026b3c00b196e2bd45394bff95f232da6aecad51aba0b645ff8d6708a2358a7bbc0811eed28860058cb714422bd45394a21996e1904308850b046e28846d88a3716062bf457d8f09057a341c6ca8c3895fb32dc6d88b03146e2bf432086110a16) (ReplayFast.packedGroup 6 0x2444bc8a63149a16a46544e6b940e31ec5dd8e6b1b3a29bc4a6894f13422b8c68b8b9517b2276c7c0893112ee281c63d8bbb12a239644d08ae31a2e2e545ec8643173a0ad45c18aed0c1e298c6544f819cd636747c08b2b153230ea7c0c9771f0230ea531ce711332298c55889cc995332a465e898f17512e0e5c18e7095c739a45038c8717092e567348a07170a26845678d17190d3a2e73889cf0bca3a2c5ca8ae3103e288c0d1892494e7376c3188a72940f281c4c489cc940f27345788a07186228945394c3195e226846188e9514f2002a74ac9cd15e239c474a8a8b069e3cdc7448ab10c8530c668b852318622eec73a8e71139a28cc4ab8af1140e002c6098b971d1225443d489cb1b1e2bb273ac15b1d2939c64d08e7115da39d468b89c10a46266c6188bbb1e4632ec4d08e751a2e2bc4582898913992c164ab89cd160a23cc7b98c3f00c2001c6a38d490dd630e46fa8ddb0c613c8e60f8f2312a2396273accbb15e239d4609800b14e539d65788e75069e3a5453c800a997739a47388aed170a32ec4cd8a6d190d32ee7348b85197629bc5974cbb94da321a597cc31177625345978e69170a26846438d171cd636747388aed12f2254472c8cbb17b2391445e85e512763792597cc1f1e46254472c493b93b6058449d8b2f194d3c8e7388aed0bbe3b647918b4a9c8b2b3c57c843b1c8930fe61f8b9d14562bc46884a2b9cd2321c5c24f239ce23b845764e719ce229b45158f229ce339c4515ca07139a28ac50c830f15e227445184e719cd227345c289a11ce2321c63d8d17177632c47db893192623792738c9cd14560c3c7388b9d056a31fa738c9cd061e28ac73887a91b1e385415a4e71939a0c3c51589a11d122b8c7388e69139a0c3c5ca8bfd170a268463d8bbb1cd636746438d170bca3b947c08ec89ce339c47918bd71a2e21445f58c7f1df63c62738ca2b1ce21f6463f4f199e320ad2791ce69190e2e127dbca2b173a0ad47db4cc3960a28cc2c2843b19852ff64e6897915da28ac7db8e1505692cbe2c98c3a93272e14734494d929a30c45dd494d929a3b224a7c94f18622eea4d0c9a1132631ea4d0c9a1165e2ff47918bbb1cd63674496894f165631b43988cac9343268457c8c6d139a3b6c5d98aec97fb268457c8bfd177631b46788c0d16462cdc45b8aed139a28645828de11e361ea46c784f30fb237545e98f171a8d2ff65fe8c6c9e2f2eec4d08c6d0c9204645ec8f171eee3b22722ce451d1537863218c130c8237845f08b051cde37546da80691a8d3c8e6368bbb1e4630ea4d0cc6d13422eec62e4de59cd6379469749a1983e31b41b88bbb19e239644d08adb15da2eec6788c6d183e39ac6ce892d129e2cac3988c0d139a0c3c64489db18fe0ad45ce8fc51e2e274c1d98ac119be32dc5628a6293a724b41b88e6b1b3a274c1128977191224ec4998a7493a7274c78b8c7f07660ad44b78f1893432f642cc89a116960acc52a494f929e3b224b7c731195b32b41fe896e926724cc59549d393a6276a65bc371196e242c6564adb9db631b66368e69170a264c56d89cd17fe0c3c79d8bed173a0ad45a04adb94da321a79dce6913262e1479d8e6915b6307c64a8bd90b32264c55f8371139a2ffc1878a2b16462e146968e69139a2c244c98adb183e2afc5ff830f14562c8c5c28b8b14de3aac5c88e7107b63abc564859117d534b679b82551b1e13cc5378eab172239bc1ed8abb1a593cee5368c86992b27345ff830f19be2ffc79b8c951c2a0ad255fce69157e29bc5c84adb939a2ffc1878a2b15b62c8c5828f3b15f23b4c63a8d470c922edc79b825515de363c15a84f3173a2d847088e7f1e363a2c75984bd15a227fc6c04bff9cd2264c5c28bff14da321a5ffce6917fe2bb44c98b8b18f62f445dd8e6b137a39647398beb160239a44c98b8b15da2ffc5e88c7b177639ac4de8e7317d627345198b0515f223cc51d8b1f17b622dc09a816712dd2c0660f8b01081e3b7c5a54bdb97b61d247228d471d12127c0c7834f0f52344c79b87bf1c1528ee4798af9160a2f446618e6f1476190c24f8bdb1d12352409a8b17167a3722739c9cd097201b473989cd161a396446b88b71d023b845a58c071db20acc76f855106b625c44cb8cef076600646dd8d0b1bca2f6c3e38ad51d4139ce60f8af911e639ca4dec99318f62eec6784bff93262ffc4de8a109e7727345828f3b1456255c4c98b2317b22be45138c7b1776376460789cd1e7628ac6ec8db515f2273479d8e890f522d3c61d4c0f9b6a3a2425e87a91b1e0ad427987d903a63c647378c0f1c522f4c5b48731163e3cdc6a38d49148e1efc5978ea31972107c6c38a4c9b6b190c5ce8b73181e0ad46da4dd9944e23cc5828a1915f237647348b3113262e145178a6d190d37665f68e8912a21ea45ff8a2b1b1e13cc3ec8dd91cde38c45e98d471a9201a43758e9b146e30e2517cb9d056a190c5828bd9146628bc7378bff163e01b44c18beb097e3492513ce6913262e2a512ca271449288e5678ceb144539a65d88e68995311fc6544cbb8a9625e446b8cbb1336152c7b04cbb99762d2a6dacdb51b1d2ffe72c8aed17fe2f62518cf3714622e0474a49db93b627644944c5d98ba30ea636c9891399272e4e58a3118d9264e5788a7314f2002a5ffc8b708e632f44cc8b4b09fe)) (q (ReplayFast.packedGroup 2 0x2f647388af9198627324eeca0713ba39a45678ddb17da281c60f8b4d1cb229bc5c88ed90bbe26646848b4a9db3177c76c8ee1169527764ee895118f62eea684c5511a11376e6ed864297b3281c73889a117b22e545718bd71a2e31ec5dd89511cb239ac4e78e8b0bca190c5ce8b73056a00445c18bcf15da) (ReplayFast.packedGroup 1 0x5eb8993190e2bc45394bd797ae2f441c98e6913422b3c68b8a07190e2e12567cacf1ce22f644ee8aed1682385415a4bd9959e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x10004040000010000040182019000004000040480000000050400800400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10004040000010000040182019000004000040480000000050400800400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
    exact eq.mpr (j4.mpr trivial)
  have b29 : plus l z d 29 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 29 = true ↔ _s 28 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j5.mp) (eq.mp a))
  have b32 : plus l z d 32 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 32 = true ↔ _s 31 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 31 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j20.mp) (eq.mp a))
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
  have b67 : plus l z d 67 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 67 = true ↔ _s 2 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j17.mp) (eq.mp a))
  have b78 : plus l z d 78 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 78 = true ↔ _s 13 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j18.mp) (eq.mp a))
  have b79 : plus l z d 79 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 79 = true ↔ _s 14 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 14 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j19.mpr trivial)
  have b80 : plus l z d 80 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ _s 15 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j9.mp) (eq.mp a))
  have b84 : plus l z d 84 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 84 = true ↔ _s 19 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 19 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j16.mpr trivial)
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
  exact peel_all [8,34,47,58,64,66,103,106,114,134,156,159,160,169,175,176,186,208,234,242,256] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b23,b29,b32,b33,b51,b53,b57,b67,b78,b79,b80,b84,b87,b88,b93,b104,b117,b121,b128]) rfl
