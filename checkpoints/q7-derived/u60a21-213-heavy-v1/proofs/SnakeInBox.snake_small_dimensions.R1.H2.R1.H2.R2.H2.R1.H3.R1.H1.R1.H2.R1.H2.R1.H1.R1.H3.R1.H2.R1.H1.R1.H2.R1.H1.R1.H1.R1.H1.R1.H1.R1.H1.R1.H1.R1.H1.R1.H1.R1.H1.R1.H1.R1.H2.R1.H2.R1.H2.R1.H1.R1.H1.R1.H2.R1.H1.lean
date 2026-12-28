import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 118209782145159)) (leaf 58384717)) (.fork (leaf 58384665) (leaf 4325687))) (.fork (.fork (.fork (leaf 4571533) (leaf 7129)) (leaf 455590388467)) (.fork (leaf 100617059360903) (leaf 452637237995)))) (.fork (.fork (.fork (.fork (leaf 114912724033677) (leaf 65427854876743)) (leaf 4358529)) (.fork (leaf 53330676293663) (leaf 4260119))) (.fork (.fork (leaf 4407775) (leaf 114912858317003)) (.fork (leaf 4342093) (leaf 478275953455))))) (.fork (.fork (.fork (.fork (.fork (leaf 970605443289509502063450554376) (leaf 4424089)) (leaf 69827243532351)) (.fork (leaf 4391295) (leaf 39192829977))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 35736342700049)) (.fork (leaf 4555201) (leaf 1084492905179650891422031331382)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 29139004465157)) (leaf 58384743)) (.fork (leaf 4342091) (leaf 96210421866511))) (.fork (.fork (leaf 57729796874309) (leaf 4342113)) (.fork (leaf 5014110) (leaf 119311441764563))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(endC h 11 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 5 (by decide)) (by decide +kernel)),(limitC h true)⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 70] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(endC h 50 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 52] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 4325753)) (leaf 57088803)) (.fork (leaf 4358513) (leaf 54483429))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 109410601984131)) (leaf 54680061)) (.fork (leaf 583) (leaf 34638307647519)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 443777786579)) (leaf 55958169)) (.fork (leaf 96214716899371) (leaf 130306960662733))) (.fork (.fork (leaf 4571585) (leaf 452771472107)) (.fork (leaf 24740152582149) (leaf 4506059))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 139104664461493)) (leaf 4260161)) (.fork (leaf 137997233119323) (leaf 4391245))) (.fork (.fork (leaf 4309357) (leaf 96218744414255)) (.fork (leaf 48933703852101) (leaf 4391293)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 66528305913909)) (leaf 70926889394241)) (.fork (leaf 68727597867061) (leaf 1134023806189564056888371396682))) (.fork (.fork (leaf 67626206978075) (leaf 53746059)) (.fork (leaf 29140078370853) (leaf 66526963769429))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 118] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 4374835)) (leaf 98416693764227)) (.fork (leaf 4473317) (leaf 4276553))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 871577492225609516479219892256)) (leaf 67626341195803)) (.fork (leaf 136901614297269) (leaf 4342021)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 4260209)) (leaf 62128917192777)) (.fork (leaf 45636067449) (leaf 4555189))) (.fork (.fork (leaf 48453926946) (leaf 58384727)) (.fork (leaf 4309265) (leaf 43891023967))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 70927023808609)) (leaf 4530727)) (.fork (leaf 1168683104938148213610415063128) (leaf 4424081))) (.fork (.fork (leaf 767577832769376733023948816406) (leaf 812149115899509319876720771140)) (.fork (leaf 1223161534459014884902752075886) (leaf 29139004497941)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 34637770743847)) (leaf 599)) (.fork (leaf 70927023825015) (leaf 440556167885))) (.fork (.fork (leaf 135805190037703) (leaf 4235779)) (.fork (leaf 127008023044231) (leaf 4374837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(endC h 42 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 625)) (leaf 87420906365063)) (.fork (leaf 106115691372719) (leaf 4407751))) (.fork (.fork (.fork (leaf 4227393) (leaf 140204577906811)) (leaf 4325655)) (.fork (leaf 55073325) (leaf 96210421899279)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 140202699514015)) (leaf 4596271)) (.fork (leaf 123709890896077) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 40132468775) (leaf 4227441)) (.fork (leaf 66526426767385) (leaf 451026428647))))) (.fork (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 55040553)) (leaf 51944013910)) (.fork (leaf 4522451) (leaf 4342033))) (.fork (.fork (leaf 48934106603593) (leaf 85221614641283)) (.fork (leaf 52883652708) (leaf 4374811)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 132507057823917)) (leaf 53331750412365)) (.fork (leaf 4538777) (leaf 4243797))) (.fork (.fork (leaf 4374801) (leaf 4374825)) (.fork (leaf 52229017165851) (leaf 443375084243))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 140202833862863)) (leaf 70926889607285)) (.fork (leaf 4243837) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 70926889590881)) (leaf 53582199)) (.fork (leaf 70927023611969) (leaf 53328528793617)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 5021876)) (leaf 461765157637)) (.fork (leaf 66526426865689) (leaf 4440549))) (.fork (.fork (leaf 139104664330421) (leaf 48185458718)) (.fork (leaf 69826572574767) (leaf 70927023743041))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325721) (leaf 53331750395921)) (leaf 35737953542169)) (.fork (leaf 55528894341157) (leaf 4456897))) (.fork (.fork (leaf 4588005) (leaf 57269049)) (.fork (leaf 101716973494325) (leaf 68725987057749)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 54843921)) (leaf 4596271)) (.fork (leaf 4325697) (leaf 55810695))) (.fork (.fork (leaf 96210421899303) (leaf 62128917192783)) (.fork (leaf 135805189939383) (leaf 65427989127267))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 4292989)) (leaf 70926620958785)) (.fork (leaf 812149115309177476872504115208) (leaf 478410187567))) (.fork (.fork (.fork (leaf 4292893) (leaf 4489665)) (leaf 58384669)) (.fork (leaf 56908557) (leaf 136905775440055)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 4211031)) (leaf 53942691)) (.fork (leaf 53823291506) (leaf 950815326183454880137596502112))) (.fork (.fork (leaf 4506083) (leaf 139103053717709)) (.fork (leaf 35736342732817) (leaf 47830836387863))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 4522395)) (leaf 58384685)) (.fork (leaf 44) (leaf 62129856700463))) (.fork (.fork (leaf 106115691307167) (leaf 55827081)) (.fork (leaf 473846227747) (leaf 4440541)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 89619258433539)) (leaf 871577492225609516479488393296)) (.fork (leaf 76425118900227) (leaf 132506252353681))) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 56711925)) (.fork (leaf 57645927) (leaf 56154801))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(monoC true 27 9 (by decide)),(monoC true 19 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 14844950634499)) (leaf 965653078595662189055595044870)) (.fork (leaf 623) (leaf 140200551833775))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 473711993635)) (leaf 139104127393965)) (.fork (leaf 4211023) (leaf 70926084087873)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 812149115899509319876720754696)) (leaf 96214716899343)) (.fork (leaf 136905775308983) (leaf 1178595087880760525202285363292))) (.fork (.fork (leaf 58384741) (leaf 68727732084845)) (.fork (leaf 72019286728707) (leaf 39058595863))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 649)) (leaf 120407194820635)) (.fork (leaf 4440475) (leaf 139105066262651))) (.fork (.fork (leaf 57285435) (leaf 54335955)) (.fork (leaf 4432411) (leaf 4309289)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 62129454243913)) (leaf 911196409186092209084383756336)) (.fork (leaf 95117218521101) (leaf 472235418401))) (.fork (.fork (leaf 140202833862871) (leaf 70925010329681)) (.fork (leaf 645) (leaf 4440477))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 25 9 (by decide)),(monoC true 9 5 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 40, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 822053844696854088489839919116)) (leaf 4555181)) (.fork (leaf 58203051) (leaf 35738221977645))) (.fork (.fork (leaf 4358521) (leaf 55433817)) (.fork (leaf 130) (leaf 48934106505287)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 53332555702301)) (leaf 42336097181701)) (.fork (leaf 53332555767837) (leaf 62127843418185))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 698225385127853240133640929290)) (.fork (leaf 812149115899509316028228730888) (leaf 26))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 72018481422339)) (leaf 629)) (.fork (leaf 99516339658901) (leaf 4260217))) (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 4522419)) (.fork (leaf 35737953558581) (leaf 123709085573325)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 140200551833759)) (leaf 139105067180253)) (.fork (leaf 132505178595533) (leaf 124808731320451))) (.fork (.fork (leaf 54663675) (leaf 70927023825007)) (.fork (leaf 46732801122309) (leaf 4489645))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(monoC true 15 6 (by decide))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 1084509830141125496230477217846)) (leaf 4227413)) (.fork (leaf 1252872095844639916863203786938) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 53332287348761)) (leaf 31339772813337)) (.fork (leaf 96218744217647) (leaf 123709890863261)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 117110136348821)) (leaf 4358509)) (.fork (leaf 57105189) (leaf 886434585716887172541300916262))) (.fork (.fork (leaf 53926305) (leaf 1109271653573446052925511303232)) (.fork (leaf 4538783) (leaf 140204578824415))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 673482905652448238364382052364)) (leaf 62129454227497)) (.fork (leaf 4473239) (leaf 91818415939715))) (.fork (.fork (leaf 51809779796) (leaf 4391281)) (.fork (leaf 4473315) (leaf 66524816023605)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 4374849)) (leaf 841863303177095435342177665044)) (.fork (leaf 464449839883) (leaf 66527500509225))) (.fork (.fork (leaf 44964896879) (leaf 123709890961617)) (.fork (leaf 54303183) (leaf 688339999733990172990103502854))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 4358445)) (leaf 66526426865737)) (.fork (leaf 123709622509781) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 56924943)) (leaf 132505178595473)) (.fork (leaf 83022322917507) (leaf 54155709)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 58039191)) (leaf 4456927)) (.fork (leaf 693292364427837485998026178580) (leaf 822053845287203942044074016780))) (.fork (.fork (leaf 49796268086) (leaf 5021748)) (.fork (leaf 767577834835439090877182820374) (leaf 140203773255855))))) (.fork (.fork (.fork (.fork (.fork (leaf 95119232770093) (leaf 577)) (leaf 4276521)) (.fork (leaf 1247920940039705221736103870584) (leaf 136904298930389))) (.fork (.fork (leaf 56367819) (leaf 4325657)) (.fork (leaf 665) (leaf 100615985504407)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 4489631)) (leaf 56138415)) (.fork (leaf 4506031) (leaf 47782756376))) (.fork (.fork (leaf 123709622493337) (leaf 99513654485043)) (.fork (leaf 66528440279095) (leaf 70926621089889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 61029808201775)) (leaf 40669405231)) (.fork (leaf 42334217707533) (leaf 56498907))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 33538661785629)) (leaf 69826438291503)) (.fork (leaf 112711552868493) (leaf 48933972287513)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 86322064891931)) (leaf 4399639)) (.fork (leaf 443643552467) (leaf 41743278143))) (.fork (.fork (leaf 450892194535) (leaf 4325717)) (.fork (leaf 54532587) (leaf 441898509007))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 48933166964805)) (leaf 4325661)) (.fork (leaf 1134023806189555049689116655690) (leaf 95110776053773))) (.fork (.fork (leaf 53330676293657) (leaf 56351433)) (.fork (leaf 37934560485379) (leaf 127008962797667)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 70927023824991)) (leaf 91819355463811)) (.fork (leaf 52212482138) (leaf 66528440148023))) (.fork (.fork (leaf 42682916941) (leaf 57731139051561)) (.fork (leaf 54494462076) (leaf 35736342749209))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129454243881) (leaf 1178586625400023222798062420060)) (leaf 53331750412361)) (.fork (leaf 444985893593) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 54696447) (leaf 4555257)) (leaf 56630151028807)) (.fork (leaf 4497955) (leaf 693292364427837482149534138376)))) (.fork (.fork (.fork (.fork (leaf 827006209981051255051862458382) (leaf 69827109511223)) (leaf 30238650343447)) (.fork (leaf 4588017) (leaf 5014111))) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 66526963769417)) (.fork (leaf 950815326183454880137596502080) (leaf 4473337))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 1247920940039705221737177874552)) (leaf 87421443301511)) (.fork (leaf 61029808365639) (leaf 732911281978507899821858521096))) (.fork (.fork (leaf 96214717030447) (leaf 136905641074869)) (.fork (leaf 455456154355) (leaf 673482904471784551806394269704)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 56515293)) (leaf 74225826193411)) (.fork (leaf 105015642808479) (leaf 70926889607277))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 58384695)) (.fork (leaf 1015176725534081272640691126410) (leaf 140204444672215))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 32, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 4489713)) (leaf 57731273482279)) (.fork (leaf 51407077454) (leaf 18143888236557))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 458677773053)) (leaf 4456945)) (.fork (leaf 70926621089897) (leaf 4538781)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 4505991)) (leaf 445254361817)) (.fork (leaf 56187573) (leaf 55417431))) (.fork (.fork (leaf 4538779) (leaf 4276563)) (.fork (leaf 132507057627309) (leaf 55974555))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 140204578889967)) (leaf 439079592649)) (.fork (leaf 136905641205941) (leaf 55530236715013))) (.fork (.fork (leaf 42334217805837) (leaf 4260225)) (.fork (leaf 4276533) (leaf 4309323)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 836910939368709853920291733522)) (leaf 452368769771)) (.fork (leaf 123709085556881) (leaf 43354087511))) (.fork (.fork (leaf 4587973) (leaf 475322802985)) (.fork (leaf 4301323) (leaf 4588003))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 454113813233)) (leaf 56171187)) (.fork (leaf 461496689413) (leaf 66526963769431))) (.fork (.fork (.fork (leaf 4243787) (leaf 95115071037483)) (leaf 119311307415701)) (.fork (leaf 48856629288) (leaf 846815668756404478836625522758)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 643)) (leaf 134705544077493)) (.fork (leaf 31339638497305) (leaf 901291679798411096616602468428))) (.fork (.fork (leaf 134702591025205) (leaf 18143888220177)) (.fork (leaf 4309361) (leaf 881482221023039860632889884708))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 1109271653573455062323789299776)) (leaf 4358525)) (.fork (leaf 140204578660475) (leaf 139104127590573))) (.fork (.fork (leaf 62127843418129) (leaf 43488321625)) (.fork (leaf 4424149) (leaf 1025081454921766890906921844766)))) (.fork (.fork (.fork (.fork (leaf 4506095) (leaf 62129856897071)) (leaf 4505997)) (.fork (leaf 69826572574823) (leaf 58384719))) (.fork (.fork (leaf 120407060602907) (leaf 47245819920)) (.fork (leaf 68725718556749) (leaf 35738356146207))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 74] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 4538849)) (leaf 911196408632676376074215096368)) (.fork (leaf 53330676293661) (leaf 70922862583841))) (.fork (.fork (.fork (leaf 4506097) (leaf 585)) (leaf 125909315919971)) (.fork (leaf 99517816021045) (leaf 4292961)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 106115557138605)) (leaf 85214231765019)) (.fork (leaf 4235779) (leaf 53188935))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 130307497681093)) (.fork (leaf 4210967) (leaf 4473305))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 131405666967751)) (leaf 4407743)) (.fork (leaf 99515801968661) (leaf 58384765))) (.fork (.fork (leaf 119311441764505) (leaf 62128917192781)) (.fork (leaf 70926889525345) (leaf 137997233135739)))) (.fork (.fork (.fork (.fork (leaf 57731273482311) (leaf 118207768879239)) (leaf 4489727)) (.fork (leaf 437334549187) (leaf 51132995575837))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 66524279119913)) (.fork (leaf 4505993) (leaf 4243717))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 119] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 2 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 136903762043093)) (leaf 4440573)) (.fork (leaf 4342103) (leaf 442032743119))) (.fork (.fork (leaf 58384681) (leaf 41877512257)) (.fork (leaf 140204713140347) (leaf 455858856691)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 18144022454287)) (leaf 1148876064014398190837610709072)) (.fork (leaf 136904298930329) (leaf 125906229502117))) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 1010224360840251973481186525208)) (.fork (leaf 139100905971885) (leaf 139105067032699))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 68727732084829)) (leaf 53330676293649)) (.fork (leaf 53332689936415) (leaf 95119232573485))) (.fork (.fork (leaf 106115288719541) (leaf 38655893521)) (.fork (leaf 713101822022495500225963294736) (leaf 53331750363153)))) (.fork (.fork (.fork (.fork (leaf 673) (leaf 732911281978543932467369508872)) (leaf 4473301)) (.fork (leaf 62127843385361) (leaf 128108474425541))) (.fork (.fork (leaf 123709085573265) (leaf 66528037642343)) (.fork (leaf 48934106603603) (leaf 4522453))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 4 (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨(endC h 19 true (by decide)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 72, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 32, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 55630449)) (leaf 98)) (.fork (leaf 130303739125805) (leaf 713101823203226734181224775696))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 11545744547843)) (leaf 1084509830362490931463398277174)) (.fork (leaf 58399683) (leaf 134702322327605)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 134705544192197)) (leaf 4342043)) (.fork (leaf 4571549) (leaf 1119166712108022117865006071876))) (.fork (.fork (leaf 94018647187587) (leaf 132507191861423)) (.fork (leaf 1228113899115955198964373258352) (leaf 48934106603545))))) (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 461630923525)) (leaf 693292364427837485998026178568)) (.fork (leaf 4276505) (leaf 134702322065461))) (.fork (.fork (leaf 4325757) (leaf 121510062301261)) (.fork (leaf 55530505150469) (leaf 42951385169)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 47380054034)) (leaf 250)) (.fork (leaf 120406926319643) (leaf 4260121))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 681)) (.fork (leaf 96217938911367) (leaf 4358523))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 8, 32, 48, 80] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 10] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 4440571)) (leaf 4309253)) (.fork (leaf 822053845287203943693542834188) (leaf 114912858316945))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 86322065875085)) (leaf 732911280207620468745741565960)) (.fork (leaf 101716972740661) (leaf 96216999387271)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 140204310323383)) (leaf 653)) (.fork (leaf 4211071) (leaf 4334095))) (.fork (.fork (leaf 4391269) (leaf 69825498701855)) (.fork (leaf 615) (leaf 51132727140421))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 4571571)) (leaf 4588001)) (.fork (leaf 4243795) (leaf 470624609051))) (.fork (.fork (leaf 4456857) (leaf 70927023808625)) (.fork (leaf 458812007165) (leaf 135805324288227)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 4292941)) (leaf 85218258313243)) (.fork (leaf 4407711) (leaf 4407707))) (.fork (.fork (leaf 4325683) (leaf 68725987057741)) (.fork (leaf 4506061) (leaf 1163730740281207899548793618518))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 70] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4243741)) (leaf 53332690001951)) (.fork (leaf 453979579121) (leaf 4571545))) (.fork (.fork (.fork (leaf 455724622579) (leaf 657)) (leaf 4227357)) (.fork (leaf 655) (leaf 131404458745903)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 53332287234073)) (leaf 58383297)) (.fork (leaf 69823216672815) (leaf 69825364353055))) (.fork (.fork (leaf 55530505183301) (leaf 172)) (.fork (leaf 792339658304644129070137081888) (leaf 95118293082253))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 4342041)) (leaf 53332555767885)) (.fork (leaf 34636696870935) (leaf 451160662759))) (.fork (.fork (leaf 1178595087991454503742496931932) (leaf 4506089)) (.fork (leaf 121506572230797) (leaf 4292929)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 1158785629363652716749034913876)) (leaf 123709890928845)) (.fork (leaf 4391271) (leaf 29140078338053))) (.fork (.fork (leaf 118208171532423) (leaf 693292364427729395758477246472)) (.fork (leaf 62129453998121) (leaf 139103322218709))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 126, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 767577834835439091427274276902)) (leaf 443509318355)) (.fork (leaf 70927023349823) (leaf 55990941))) (.fork (.fork (.fork (leaf 4563499) (leaf 841863304062557166928214392852)) (leaf 1119161876109595754168954421316)) (.fork (leaf 935920755438411884356153589818) (leaf 945862961526514563876414799934)))) (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 53762445)) (leaf 56892171)) (.fork (leaf 69827109511271) (leaf 56335047))) (.fork (.fork (leaf 138003407790235) (leaf 467805692693)) (.fork (leaf 4538839) (leaf 1148880900271092483464258715728))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 4325715)) (leaf 131407277777123)) (.fork (leaf 70926889607261) (leaf 4456929))) (.fork (.fork (leaf 140204578889951) (leaf 827006209390692394298373619726)) (.fork (leaf 100615985488007) (leaf 4522393)))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 87421711769627)) (leaf 473980461859)) (.fork (leaf 53331750035473) (leaf 4473299))) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 132505178579089)) (.fork (leaf 132507192058031) (leaf 62127843434573))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 120, 40] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 438945358537)) (leaf 124808194449539)) (.fork (leaf 4276503) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 4424189) (leaf 85218258296859)) (leaf 4260129)) (.fork (leaf 85214097530891) (leaf 911196409186092210184164016176)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 121510330736797)) (leaf 140200686117039)) (.fork (leaf 68727060930605) (leaf 4440469))) (.fork (.fork (leaf 99513654485029) (leaf 55024167)) (.fork (leaf 4391241) (leaf 85214097530899))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 58219437)) (leaf 140202833862815)) (.fork (leaf 827006209980988204657079271438) (leaf 4243813))) (.fork (.fork (leaf 55450203) (leaf 1064700371882249584611865968782)) (.fork (leaf 4325725) (leaf 4342045)))) (.fork (.fork (.fork (.fork (leaf 114908697043081) (leaf 137997098901595)) (leaf 61029942616163)) (.fork (leaf 4358441) (leaf 4473271))) (.fork (.fork (leaf 4440533) (leaf 124805778268291)) (.fork (leaf 58186665) (leaf 50064736314))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 15 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 4342039)) (leaf 1208304440598833875861399470184)) (.fork (leaf 1010214688548219814063071363096) (leaf 131403384971311))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 4456849)) (leaf 4407803)) (.fork (leaf 4424129) (leaf 475188568873)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 693292363247137775041065943048)) (leaf 56628003282983)) (.fork (leaf 641) (leaf 120406925860891))) (.fork (.fork (leaf 4538769) (leaf 53002939)) (.fork (leaf 114912724033613) (leaf 1109252612881106658073752371264))))) (.fork (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 56875785)) (leaf 1158785629363639204299945443412)) (.fork (leaf 4276565) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 54352341) (leaf 4555191)) (.fork (leaf 1059748007188411278803332268172) (leaf 53332555735117)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 51129505521691)) (leaf 671)) (.fork (leaf 18143888236565) (leaf 4211027))) (.fork (.fork (leaf 130307497500845) (leaf 46732801155093)) (.fork (leaf 4407731) (leaf 45099130993))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 127008827564131)) (leaf 35736342749201)) (.fork (leaf 767577834835412069279418597398) (leaf 133))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 4243805)) (leaf 463241732871)) (.fork (leaf 473577759523) (leaf 460154348287)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 1010224360840251973481320742936)) (leaf 70927023743073)) (.fork (leaf 58022805) (leaf 84122371432583))) (.fork (.fork (leaf 122) (leaf 18144022437911)) (.fork (leaf 940910596906454227163330347068) (leaf 762606125262424593148619816980))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 30239724216359)) (leaf 45631544647683)) (.fork (leaf 464852542219) (leaf 4522489))) (.fork (.fork (leaf 4407727) (leaf 4506063)) (.fork (leaf 1163737994057491022556762914902) (leaf 132506252353741)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 135805726941411)) (leaf 53332287332425)) (.fork (leaf 631) (leaf 4440499))) (.fork (.fork (leaf 53565813) (leaf 43085619283)) (.fork (leaf 1183547452611514839355532492894) (leaf 57072417))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 851768033450251791294591041560)) (leaf 846815667870933741150711365654)) (.fork (leaf 4334095) (leaf 112711552966797))) (.fork (.fork (leaf 136905775456473) (leaf 24740957888517)) (.fork (leaf 841863304062539150880236142612) (leaf 1005271996146404661023355322390)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 99509896421429)) (leaf 55056939)) (.fork (leaf 99509359501333) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 66526426882073) (leaf 62129722466349)) (.fork (leaf 1010224360840251973481320841240) (leaf 841863304062557166928214507588))))) (.fork (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 4342101)) (leaf 4210999)) (.fork (leaf 1079557465668652625655670014100) (leaf 58384657))) (.fork (.fork (leaf 57729259987013) (leaf 68725718491165)) (.fork (leaf 123710025162959) (leaf 931005867666333557035696324664)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 54499815)) (leaf 34637770743823)) (.fork (leaf 931005867408065628105368862776) (leaf 50467438656))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 4440517)) (.fork (leaf 54876693) (leaf 1257824460501553204927940493436))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 60, 12, 108] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 91, 107, 11] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 52] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 66524279136309)) (leaf 4440531)) (.fork (leaf 4292909) (leaf 4243789))) (.fork (.fork (.fork (leaf 4506029) (leaf 1262776220732490710621275799678)) (leaf 123710025162911)) (.fork (leaf 53332287348809) (leaf 4407687)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 4440501)) (leaf 4473241)) (.fork (leaf 4374789) (leaf 51272843340))) (.fork (.fork (leaf 65427854778423) (leaf 57731139264581)) (.fork (leaf 4243763) (leaf 135804653068487))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 445120127705)) (leaf 639)) (.fork (leaf 647) (leaf 466194883345))) (.fork (.fork (leaf 56630687899719) (leaf 822053845287149898848545570828)) (.fork (leaf 4506001) (leaf 4391285)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 125909316690019)) (leaf 4325755)) (.fork (leaf 29138736029701) (leaf 54628696190))) (.fork (.fork (leaf 44535523156041) (leaf 96217938927759)) (.fork (leaf 53331750395977) (leaf 124807791796355))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [51, 43, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 123] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 121510330671253)) (leaf 123710025179351)) (.fork (leaf 4210971) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 47832447000599)) (leaf 4301323)) (.fork (leaf 4210975) (leaf 62127843434569)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 4268551)) (leaf 111610833232003)) (.fork (leaf 66527500738601) (leaf 57252663))) (.fork (.fork (leaf 55531042021381) (leaf 65424633258007)) (.fork (leaf 139103053652125) (leaf 466060649233))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 4563499)) (leaf 4391289)) (.fork (leaf 58384725) (leaf 51129237069837))) (.fork (.fork (leaf 673482905652448230117843501064) (leaf 44535120453701)) (.fork (leaf 35738356211759) (leaf 42280214599)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 99517815234611)) (leaf 136901614280857)) (.fork (leaf 123709622509721) (leaf 54893079))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 18144022454295)) (.fork (leaf 827006209981051255601953816590) (leaf 57730333745221))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 74] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 4211019)) (leaf 139103322218701)) (.fork (leaf 4571573) (leaf 4227345))) (.fork (.fork (.fork (leaf 42817151055) (leaf 980510172086854270676569718796)) (leaf 44535523156043)) (.fork (leaf 53959077) (leaf 136905775325399)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 68726792429613)) (leaf 105015105904687)) (.fork (leaf 44535523123217) (leaf 767577834835439091427274178582))) (.fork (.fork (leaf 1148880899717676649354309533776) (leaf 742796666782183246296282071052)) (.fork (leaf 732911281978543928618877485064) (leaf 99517816152117))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 4571575)) (leaf 4292939)) (.fork (leaf 140203907735727) (leaf 4456913))) (.fork (.fork (leaf 822053845287203943693542834244) (leaf 5218911)) (.fork (leaf 48934106505241) (leaf 54712833)))) (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 4473285)) (leaf 18144022437905)) (.fork (leaf 56630687948871) (leaf 139104933028021))) (.fork (.fork (leaf 31339772813353) (leaf 55777923)) (.fork (leaf 4456887) (leaf 911196409186092210183895384112))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 120, 72, 40] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 53328528744465)) (leaf 58006419)) (.fork (leaf 44535388905489) (leaf 44025258081))) (.fork (.fork (leaf 4260137) (leaf 4506085)) (.fork (leaf 58384761) (leaf 53689057392)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 57629541)) (leaf 1109271653573455062324326301760)) (.fork (leaf 57613155) (leaf 54319569))) (.fork (.fork (leaf 57056031) (leaf 4456919)) (.fork (leaf 68726792233005) (leaf 58384753))))) (.fork (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 58384737)) (leaf 454248047345)) (.fork (leaf 50601672770) (leaf 132506252353743))) (.fork (.fork (leaf 70927023808577) (leaf 472369652513)) (.fork (leaf 635) (leaf 140200686117023)))) (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 4260113)) (leaf 4440493)) (.fork (leaf 35738356228129) (leaf 688339999733882083300511727622))) (.fork (.fork (leaf 4489697) (leaf 1158778375661147563935220793428)) (.fork (leaf 464718308107) (leaf 57990033))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(monoC true 29 8 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 67626072694811)) (leaf 134705812644067)) (.fork (leaf 47834058006599) (leaf 62129856897103))) (.fork (.fork (.fork (leaf 4538837) (leaf 106115288703129)) (leaf 470758843163)) (.fork (leaf 458543538941) (leaf 467671458581)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 35736342732825)) (leaf 931005867666333555936184696888)) (.fork (leaf 4325729) (leaf 24740957921293))) (.fork (.fork (leaf 59930162520133) (leaf 1247920940039705221737177612408)) (.fork (leaf 56531679) (leaf 101717107974297))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 96211495673871)) (leaf 4342049)) (.fork (leaf 57662313) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 42145980485) (leaf 4243739)) (.fork (leaf 138003407855771) (leaf 56695539)))) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 58384705)) (leaf 103915996749877)) (.fork (leaf 1158785629363652716749034520660) (leaf 1183547452611514839356069363806))) (.fork (.fork (leaf 66527500754985) (leaf 4522493)) (.fork (leaf 4227353) (leaf 85222151577731))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56628540203047) (leaf 42334217674757)) (leaf 45501833335)) (.fork (leaf 673482905652448238364382035976) (leaf 70926889590897))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 4506065)) (leaf 4268551)) (.fork (leaf 46734143692805) (leaf 4465183)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 66524279119897)) (leaf 99513654485013)) (.fork (leaf 122609976598687) (leaf 812149115899473287231209766920))) (.fork (.fork (leaf 4342109) (leaf 121510062301381)) (.fork (leaf 822053845287203943693542785036) (leaf 990405230067978467210733617168))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 46734412161093)) (leaf 4309351)) (.fork (leaf 95115071037453) (leaf 463107498759))) (.fork (.fork (leaf 476933612333) (leaf 1183547452611514839356069757022)) (.fork (leaf 66527500755017) (leaf 136904298930391)))) (.fork (.fork (.fork (.fork (leaf 4489629) (leaf 4309321)) (leaf 1143928535577245169356555534414)) (.fork (leaf 4260169) (leaf 226))) (.fork (.fork (leaf 56548065) (leaf 4358465)) (.fork (leaf 99509627953173) (leaf 123710025179345))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 3 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 4227369)) (leaf 4522397)) (.fork (leaf 121510062301325) (leaf 1188499817268455153417690808416))) (.fork (.fork (.fork (leaf 470893077275) (leaf 138003542139035)) (leaf 792339655980340863884071403552)) (.fork (leaf 861672762837928402911926845516) (leaf 679)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 4366867)) (leaf 136905372803301)) (.fork (leaf 4489725) (leaf 53328528777233))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 117110136316053)) (.fork (leaf 55401045) (leaf 708149458509379421723259224078))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 827006209981051255601953849414)) (leaf 46843117578)) (.fork (leaf 48051224604) (leaf 70925010083873))) (.fork (.fork (leaf 4325659) (leaf 476799378221)) (.fork (leaf 4506055) (leaf 1158785629216065251710269030484)))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 437468783299)) (leaf 4210991)) (.fork (leaf 121509793800269) (leaf 99513654517813))) (.fork (.fork (leaf 921101138278652443468940214356) (leaf 140202699579551)) (.fork (leaf 53778831) (leaf 131403384938543))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 70] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4587997) (leaf 4292891)) (leaf 4587989)) (.fork (leaf 135804653068499) (leaf 134702322573365))) (.fork (.fork (leaf 4489723) (leaf 435857973953)) (.fork (leaf 4243835) (leaf 43433863553039)))) (.fork (.fork (.fork (.fork (leaf 1168690358751333830315790762072) (leaf 464584073995)) (leaf 4456953)) (.fork (leaf 4374813) (leaf 476665144109))) (.fork (.fork (leaf 70926889525313) (leaf 460288582399)) (.fork (leaf 124801482793059) (leaf 95110776004621))))) (.fork (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 48934106112023)) (leaf 822024830477183337389646970892)) (.fork (leaf 139103322218653) (leaf 4243757))) (.fork (.fork (leaf 43756789853) (leaf 1168690358751333830316596461656)) (.fork (leaf 68727329169461) (leaf 4456951)))) (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 931005867666333557036501762104)) (leaf 57731273269289)) (.fork (leaf 4473335) (leaf 116008879808643))) (.fork (.fork (leaf 4276601) (leaf 100615582834823)) (.fork (leaf 1247920940039705215139034103928) (leaf 53286355050))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100, 124, 76, 44] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x27840c84b6796ce1fc40c28a8496cf27840c84a8b8a922a2a5b2c3d5055229b45b1c29b06d12d865ad86c696bf08e414d836907d2143c3ff4b5d886e157c1ea4b5b920218a2536ca6d02dd29be537809a96b31e545424a83815e2a0a540c80b15012d5e2e1829096ab1c7c2174b5381fa1faa5a8c4eb03892d3e1b28028969b244c31b4b4b86261e425a4c4a302fd2d1e42c856c968b091c3664b4387b202b25a0c8ad0bb52cfe1558742967b111c08b4b3b86ee00f259cc2db0ecd2cde23c814e966b20c429e4b3384321a52598c3a300f12cbe26881b0965b24743204b2b86421e62594c8650af92c9e2568a76964b062453b4b2390c229da590c57514ed2c7e1268a76963b1b5c53b4b1b8c3614ca58cc61b0d052c5e53b83bd0b252c5653b80930b25288e5118a769627139c53b4b11804a29da587c90f14ed2c361888a7696171e3c53b4b0982fa29da583c27b14ed2c1653b870314f12c0e53b80e514f12c0653b84cf14f12bfe53b81ad14f12bf653b834914f12bee53b801114f12be653b863f14f12bde53b831d14f12bd653b879714f12bce53b86bd0b252bc630d807495df221453b4aed8b3e29da575c27914ed2ba630d891695cf186c0204ae586fe29e2571c8e114f12b863028a7895bf0b8453c4add94f200ac1344991932229e256dca790c7209a256cc8af14f12b5e2ee8a7895ab0ab453c4ad38e8a29e2568c44914f12b3e08c8a78959b201c53c4acb8a0a29e2564c1d714f12b1e1bc8a78958b29dc3218a78958729dc1918a7895831e6c53c4abf94f212bc53b4abd94f2062c53b4abb94f21b7c53b4ab994ee0fbc53c4ab794f202f453b4ab594f222ec53b4ab394f2179453b4ab194f20aec53b4aaf94f2239c53b4aad94f209241344aab94f21b4c1344981930229e2554ca7904ba29da553c3f914f12a960628a789547230453c4aa18bd629e254fc2c714f12a763a88a789537186c0dc4a99915a176c0674a978e7a09da54ac00f15230cd42434a7194e213cc1544a938ffe17a42598a8f0a1e0fa45498a71146e2a1c16a83f705520ca4279824f023e05645484a9385360da41544a918b662a22547ca370a922a2a546c54914722a2e3878a8993360dc2543ca6d120227044df823902de18a45394a858bc22a0e0ed8a81927624e44ee89df08be230c2d582dd0d3929fe14d836907d129f62c4895b04bd29ee10e805a94ef222453b4a798b4a29de35a83c094eb0f544de86c694e70f5452e86c694e32294537c84b14db24041814a6b8f0a130a534c1730985299e42684c294cb13e42614a63840a130a530c4c304da066a52fc4c30f7a066a52ec4c3067a066a52dc5190b2529660f5859294af19b42c94a55871a164a529c0530b2529464788592949f07443774a4d80721bba525c8db0ddd29263b186ee948f11cc3774a4591061bba521c59d0ddd290637e86ee947f103c3774a3d81be1bba51dc64f0ddd28e637780c9080528de37788c7080528d63778755080528ce26181b301a928c6261834f01a928be261801501a928b6261891f01a928ae37786f9067128a6377840b0671289e37780db0671289637787c70671288e44e859294430dac2c94a1f8b2600c41344a1d8b26080c1344a1b8b2619f41344a198b2601941344a17867202643774a158672172c3774a1386a60352508c92301a9283e1fa80d4941b035416187b89417035422c87b8941303540f687b8940f035402a87b8940b035447987b89407035437f833894030354208833893ff0354070833893fb03543e7833893f718ec2c949f9862a164a4fbc7930b2527d619c84a701a927ce19c818301a927c619c857101a927be26a833893db005c19c49eb92420ce24f4c6450671279e192833893cb0ce4093800093c70ce4027800093c30ce4474800093bf0ce4305800093bb0ce4174800093b711040cd49d991aa066a4ebc5f903352756168819a93a701b40cd49d190fa066a4e7c59903352736139819a93971bd40cd49c98812066a4e3c19b1262130a4e2c19b0cb2130a4e1c333033527060cd8261098526fe0cd88cb098526f60cd875d098526ee1db82689373022c13449b7912e09a24dac5bb04d126ce1458268936301c420149af9102100a4d6c275080526ae20684029353037420149a78f92100a4d2c4cb0805268e0c784029343161c201499f8806206c377499d88061474377499b88060efc3774999833604843dc49978336203c3dc4995833614443dc4993833607843dc4991922a09a24c7c26900d2164a4c6c59704d1262e134826f0b25262613480d70b25261e13487bf0b252616134892d0b25260e13486550b2526061f0826892ff094c3dc497d87e21ee24bdc0c10f7125e645e87b892ef179c3dc49758cce1ee24b9c8eb0f7125c630687b892df0bac3dc496d8f721aac06a496b8f72022406a49698f72225406a49678b721ee24b2c7b901f203524b1c7b909c603524b0c7b9121603524afc7b9061603524aec7b90f1603524adc7b9093a03524acc7b908b600024abc7b9025e00024aac7b9103200024a9c26905b2164a4a8c14d04d1253e4178268929b14ec134494b842a09a24a4c68f04d1251e1d08268928b000403b87b892870d5400049418036000249fc903000124f600084f5067124ee0008399067124e60008063067124de00088790671) (q (ReplayFast.packedGroup 6 0x2cb46384af193fa2bc254dcaab15352e1e56e8b8694eb2d5c53a4c59965a3162656cb430f762afc2624cab96a61f5a5b9ca2316e5314e2558c5299532c3c6134ca79686264c4cb832f154e1312652ca23161e31ea651c14510861fa2650c4510ab5327e5a1886f084a24ca64ecb3500b608cc28f4a8d96621d02643cba70d1a14046434b6b96d61ed2544ca89065217a41fb84b305aa2eac5464c9b9252326619a86ca992f1fb461f4c9588e21fa433786b296fb16ac49c8b7c98671b9c3ab8395186532361468a6d82ca2f8e0f78bc39786030c1948be3053629b42108c8d0a912e765ce87ca99270ca41fb4ba78f962e9c5424c918c2a323e0488a9789ca31262508c898bae32241cf8c48951f052c645cc8b151e2d7c54b4c8d96be0b52645cbab151d32261ba89e304ed321e4f18276990b2cc414988329907159411d87591903260442d8ac90a4531fe5ab826498fb2b8c144848e98f72cd42c24c79967a13ba63bc5a106612f564c5813d00c22aac5cb8ab915352d7e4e089bf16bd2d6e598883295072a0c12f4b59965a08aa635c99d15562aec6354a7d95b603fc0fa49a796ae123c4d38624950b27840c88a0b141210cc5428b5914f931861c4841c95172b6c3c483890e1607d4615cc2b075928e64f282771472044c4df89c10d922a2c5468c610d8e2d6c5ea4a8b951618ca5cdc0e3173531d65ab8abf157223fa639c96903cd310e46c8c4298e31ac457e889a98df26644c989b5097211fa636c8df0a7d31ae3d68ab903462a6c24a828698d3229c33f898c98cf207c232829d079a089c3a981f500b625ec4b8896698cb149c2324c6388ca149c3a94c6198622a3262fc74f11e9317635987e898b726040fd4a6f94de0aa262cc4431572174a547c54908420ca406181ef02ca0a34011856910061cf436482770c662a3c545c42d096615542f4838e96bf2d7c6188b609473279451c8a8904ee0ca408986c90c6610b42aa838f0bd20fdc25982d517562a2a62bc6a307213156280821294e7267455588fd026e229c3ee864b15362afc3d64a87886e264c4cb89bf13822a1c53985cd04ce0294571819c975f2ebc2ac4b9793022e5a629c981039e2b5c0fd4c5193660d740754c4f94462cd43d54b63950e2d8c1544c4d94462cd44364a7580be2aec3bd4a6d94c2297c11c8a6d16b629d2625cb29022a1c243ba4ba781c62e9a624cb9d0f95311e228834694f7264459a8ad3085229ea622c3ff15fe21d261fcb3515b630fa621c6b90839310639a859b022130fe3ea8ad10a3d30f641686fa987708e42e64c399446161261bc11b17f530d6595873a986705ac4504bbd966a288c3d54a93866a1ed254bc2d5178607bc0b2828d004615a44018a970d922a4c5de4c3194ba29fe1ea8a7f055130be49c8bd6985b0e44615c6a305912e3e5c787b498530d641714c2782d2302a612cb8d0011308e2198b590b1130865488928983f149c1354bab8ffe143c5d583e8978f0fec5e3832c983b1b240894c1b86b202aa5d5ca61175626f436382a916b630661b482390535305e5728932982b10dc1e5855f0f0229d2609cb3b03d1304635980fa981f0a7400389c2981b1f6c2594c0b94462cd43d54c0997d60fa428787fe980f2d0c19d4a8994722e845444c05968624ca601c919016d300625881a097ff11dc37d4bf396a617f45f94bfd96aa1aea5fdc5550e3608325e5cbcb0ffd2fe63e5870109752fde05283d514da17325fac691160d2fce2b187d697e32a342594bef886e1b1c5f6c78107952fae249823905360da41544be388422f8c2a44be196be152421083290bd20fdc25982d50fb62f843534b9d899a2e725cdc19517352f065e0801894e329c42bb4b67846a2d9a5e1cbc304b52e865d085b294e7124c5394bdd97ba1fda5f4c8b712320aa25f3c2770a021a325f2c33509f92f8e15487ff06d22f2a5f0ca5f07aa0aa43ff855f0cc610dc48c88b697bf122438d4bdd8d8e1e0435f4a2b968228aa5edc4150aae07525ecc43714e70f2c2af878114e52f5e59d866a95d327c45744b5f96be0aa25eacb5f05512f4e36c873697a30a5431e4bab97560aa25e7c48908592f3633186a697970fa42874b7996f221c25e4cb170ff52f1e09a805d108d29e65988a78978b2d140844a77917e23d253cc3a50d2e29e40918a76978724945e0c285174305645d08a71049d2efe31986c897632ec42ac4bbd8c662eee1c78bb98aaa10b2537c36914de02925dbc4b10c252ed64698b050bed2ece3738756976301743e581350e0212ec1fd4baf87f604d402e4bad86b2056a5d5ca5f07aa29fe3ff8a6d14fe143a515ca03145628c40cf4ba981e221aa5d3c871174b1adc066852111f52e8e38784b29743047c3ff4b9f96a610725cec58b173723240fc8621078a2d9a5cccb470e0a222c2bf4b9791fa26ac2914b9589562b3c2914b9396da19225c8c4b90a6a1aba5c2c36f17092e3e19a880c971b114408e4b8b84622e263e581a50e021ec25c3c9c507352e1619b80d300be26bc0464b83928e2ca417e8b8182ce25e41174b7f8d6e1f2c47d80e30a4221c40664b7d93ba117a5bdc5090da2097a5bcc0e30f952dde1a0813310392dd656d82810e320e4a5b9cb3502d21eaa5b8c86706812dbe52d81dc96db1cbc0e54b6b866a24a25b4c8b30a112a1654184a90866) (ReplayFast.packedGroup 6 0x27fe4ff8c34944f2ce451381789c5726041cb4e29930219d25bacb3516e92f5e4cc8bd6982726646094e2793262d2418f4955965625543e24e259656255437b4e2395b62cd402d4e2195b62cd41c94e1f930223f270ec9810a45386e56d8b3503e9386656d8b350a3d385e59a8a23096d385659a8a2310d9384e59981f29c232d441a84e0f969628bc2b74e0d969628bc1ed4e0b969228b40a94b3b945a2d2434c4a2994522cec51986e092b328a459d8a3304a92d065a0895911992ba64a9845109da2ba2512c953099204045744af195521cbc3458af09533256454c4b19966e289458c4b1b966e289458d4c2f933230ba704c98f0d4605843564e07931e227c24286ac958b2b143a381de996b26742288537196938164ce8335042232d2701c99d0e5e1a2465a4e01933a052465a4a8f8f96069454785a10ca52e6e3e58b9b034931de3e58a8f18ed2ece1968bb3072a12325b3c32d16ce03342904bd183222f442c44c2398460642619cc3303212e760c88295062d30760c8843309512a0612f86e50da22a02601c2a918061cda60ccc190551324e154831b056d2e861b882d51742324a608c371006e2e843234ba397460dc25d4cba906e1323e16a8471191e22fc02b4bc185aa00dc5e083f697c70b542108c9294ef29dc16a4c9199220b1416a4bdf828a08345f18bde952f2a5c1168144979f05145f18bce94db29b42df820c989308346088c48991b09dc3438c8d06c6307262ac2770df631545ce4bbf84ee2efc0894dff805a16226fec3d5014a157c3954bdd97ba0f525f6c0a50d8e2fb43954c3b987602925e1cbc30a3611c26fdc66f08e137e6343890d014d3226644830f0d0d29c63ff873714e2143a5e6cbcd0ffd37de3ff8047010937d601b84210c8d2ffe01b87db0f4d322e6458bfe95371a8c2118a9a9be71a8c3a64df18d460eb26f7c6a3008937b635188ee9bd71a8c3ac4ac18a4e0d345604de98a4e03cc54d4de78a4e07fa6f2c5270b19378e29386109bc3149c1214ddf8a4e082a5fac13317e9288609984391441377609989349bb704cc2b54a3b88a206a451d4dd988a2041c510493d88a2223449e4dd788a203b26eac4510aa5374e228892e9ba311443d04dcf88a20d7a6e6c4510065372e22882e49b9311441ee4dc788a20f8a6e2c335068a28ea6e1c33505fd370619a879c9b7f0cd43794dbd866a235a6ddc335048936e606387d11581259e063877112cd31ce06382bf18e536de0638287153536d606388c49b67031c2f84db1818e07c24e1c89f0f86270a4c6c89f104a26325c3c89f08da2e1a6d7c89f090136b644f82209b57227c09c4da9913e17ba6d3c89f05952c1e2648217160d3696264885699670d6400f8cb294c70d642958a629a1f0d641718d0e941f0d643718a0e9b470d64383893c9b430d640c04d9f86b218c26cec35908b933062e882a3198133162e883271989366e2e8822712cd36662e888a89b2f174418c4d958ba2205a6c9c5d1073936462e886ea9b1f174423d4d8d8ba2137a6c5c52f067e270a6c4c52f00262b026c3c52f0a9e259a6c2c52f04122e1a6c1c52f102631ca6c0c52f0fba2a6a6bfc52f123535f629786f09af714bc1314d798a5e181a6bbc52f025935d637283df08992df637288b3150131b646185ed18da2df26b9c72f1046298a6b8c72f001a28ea6b7c72f110e2c1a6b6c72f09ee28826b5c72f04b2283a6b4c72f0ed1359e39784069acb1cbc2fd4d63848233026b0c761170d357e4148b869abb050c5c34d5b8cba2e1a6acc0d91385355e26389c29aab0b4c6764d53898233b26a8c2071319353e234898c9a9b04a46394d4b88aa31ca6a4c74b18e5351e2898c729a8b14a46394d43907e259a6a0c15f12cd34fe24189669a7b1c4454d4d3b80c22a6a69cc4dd196534de09f8a629a6b1f3451d4d338ff22882698c3851a1d34be4728d0e9a5b06345074d2b90d2283a694c07d1279349e0db886a94e71e340534b6791f62d9a635cc6b14e52e460e38b90993f2b8c64f4c41965a310263ecb5718f92e065948b8098a32d4c6284c179686305a692cb450875348e5a2872c9a432d0c0014d1f968e02fa68ecb530705346e59688aa9a332d1c1284d17969e10aa68acb290f5d344e59f81969a232d1c41d4d0f92d61db2686cb290ee92cc659888049a172cc42814d09965a1cd2683cb57091d34165a1846a9a072c540da4d0196861d7a67fcb43028133f65a182ce99f72d3430f4cf9965a0eea67bcb2d011d33d65a287e299e72d141ad4cf1965a16f249ec93d083133be5ab88fe99db267c3424a17942e02e2675cb31043533a6598815099cf2d5c2c74ce596ae0342671cb4d12213386596811099bf2cb41524cdd969a070a66dcb4d09d133665ab82fa967b2cf41f34cd796a603aa66acb5309b1334e5a6863499a32d340134ccf965208ba666cb3f0979332e5a9870a999326743d64cc796522112662c96b0f3d330e59481669983271c3994cbf967e1eca65ecb3d016932ee59e857299732cf442f4cb7967a092a65acaf300e532ce4e38906993b2b6c64e4c29945a2d2441a4c2792d611d458783c302d2309c3b68c29065531ee5118c7a996328bc5a586ce94fb2cd453e4c73932231ca543cb43150d302e5878c0a98732cd461c4bf385da2fca5dacb43176931165ab8c44995f))) (q (ReplayFast.packedGroup 6 0x1b0462482af191e13fc7c04f8b97ce2de45b34f89940a3db47af8ba49f0f28ac6824f858b5238d27c1c32f1b013e0671481371b4e3604028832f152e2bb40a38cf9168e02327adc73f1eb53dfe62a83a912923a845f38b7916cd3a86749884f013e34347508c6500b13df60bb8bee9ef72b1c7244f7986022a32749c947159e38641648deb18ae3a4a7b7caa71edd3dde1588cfa9eeb2f9c7b28f7516f22e947b98be71ec227e42e38c870d3634540d58b71195231542e3869b1a2a003c5488b7916ce2a5423a894d15462b3c5a38f6314ee3dbc54b8aed02ba2d646478b0b173632046d38051028e13fc59f808c9eeb28147b68f5f17493dce5be89e118393dc65f58267180a2b8c5374f6f865e360409b8b969edb2a0c4f08c1c9ed738647b4c65f1c353d9e5678bc6952b1a6c6388a951a293d965f38c6d16d22de45d289e1183931b649d8c6c9ec72dfc7334f618bd20e3c5dc8c891bf231746438a771cce2e945f38b789ebf2f9c5bc4f5d807e2c145768c291c693d6e14b8cc29eb31b046614e8180163a027abcb3f0cee3d565fd8f538e7e330a7a8c9bb07da0eba7a7c2b91a8931462498c5119562d7424d8a5d17dd3d363608d529e97379c6834f498bc62b7c4848d849e8f32b41078b409e8b13fc62d4c6b8baa31aa7a1cad507a6387a791cb091e453d064a78d4e9e7f2b5470e4f3d81521a4c0958b3c9e772b5c3628e1e9a972a6c6a54f3989360d746074f3789360e2466b4f35956e2ad46a74f33956e03fc0868c6913a6303a798cacf178d31ce4a88e231c422aec55c80ff18e6351c6078f2f93763582795c67111ee36a47958d829e5b36a46a44f2b9572388a5c3c57b12a22aec55c8b871a913ca65688e1897b3124c0df878917b13c9e2498e23193a06fc5ec4f25837e1e246074e79937639e272bcc190612138472b4f238462313a77acef514e53c866238d149e3f2a447314f1d94a63c6e58e8bc89e33343c1954f1797ae2d046f284569ab7178c4dd890915be356a787cadf1e1d3c560f28ca29e273c1c5c44efb92a23bea788ce91013e3862787c62f1ab53c366008d0315fa31ea785ce191e13213c6864f0799022f1a782c1151a193c0e6008c7a9e03126c1ae8ed499a704c46d485c119c6334c2d185e3181d3bfe5688e229dfb192470b4efb954a1b746a24ef988a6301277bc9951326337277ac43517f53b7654e8edc9de7095c68e4c9b9936342a778ca9f1ddf253c7634eed957234ea775c49b06ba1f9472c4ee98cd2335a773c3ed15ca356a76dc8cf14c2297c76b8eda9dcb298452f8c191dbe2d92771cbd112b63a32770cbf718763b7e4de8b609dbb254445c8d449db7388476b88cf01fe388c5b08abb15722d7405d8d451316356a76cc7ed1c413b5e27083091dab2d845ae4ed3827a319476787531c453b464da8669173d3b3e24984e106122f62766c4bf19c93b2e5ce8bf9175d3b2608a8cc69d8f12e469d4a379c7e24ac68a4e77946e39da762c99b17453b0e68d8ec19bc21d4a75fca5900de32d2618cc310a912d7e5af85489d7b3abc5e34ebb8cf6353c3988cc29cab39545e34eb98b8e345275bc48b1c2d3ad62a48bcb17d61edc5288e7114e13ace4b0896317a22a0a758c3671c353abe6458bf89d5b282c5314d2b94be34aa755c9e1183a308c5be8a05111e2a0a754c5e913362e845d18bab0a913a9e5e88a829d4b30746118a0515053a8e60d8a8c9cd32e747344ea1959e387274fcbe917993a7662b8e9b9c3a1b046864e9998ae343274bcae51cf93a565688ce09d2734343608e91959e3872747c9fb1c7d3a365ce8b7a9d172ee45398df91d123a046514e89977229cc6fc800b19453a165ce8e849d0f308c60e895b15053a165408b7d12b62f42648cc5f192231745398c869d0723b42fe8cca970f15ec5c34e81929e2a9c69d4e7f8dba25441d74a898bd22a245af8bf0982b124c60a4e7d9a42305c1fe8b409cf72de45d24e77979a39da73cc8cf092636d45ae8c3b00422b7c6b04e7793362ea273acbcd1ce7392c5f44e7191da310a737c9e1173a258c4b08e689cdb2c9c03784d319fd39ae4cc89931c9e37e2734cb7d150228145e84e6792c6399c4b08a051506278460e4e6793c2308a732c9e317cd398e5758cf09cc3278c4f08d709caf395c5b24e5f92c22a0c4b189e313c22efc5e88539176139764b18b7d17a2278c5d78bbf1ca9396e4e089bf1cb330ec5fb8e5794ba2d82726ce4d17a131b64ef8c6c9bff37fc5404a399472395629c8bf89ca732b45e74e51886211d468a8a9516b1393e0ab898b107139365ce8a0516f536ae2da8993132a336c2e0828f1b5637b453a89af0aa1392e4e089bf09262f624b2c96312ca31b45b489e117a130fe2a08b29187e30b43ba4e4995b62cd41b3851e98872d4c4da8c429c8f2abc06388110c11285e2648863142d340e4b484c90506340a722c35907d6285a664caaf0ba2012c3044aad955a14bc3258cc89c872abc29783870c112f264e2872f087a2f22720c72f0db6285a71fc9690e5e1f646814e3d955a06646644e3b955e078c3044e39938a042c5e44e37938a0a7c5e44e35938a02745e44e33938a173c5e44e318af2285a717c9690e1a340a716c96901de340a61ac969083e340a638cb2d0d3611d46384c7d95b231f2637c6b9129e31ba5cac9811729) (q (ReplayFast.packedGroup 6 0x3ca470684609f7f185c3388d931b5239244aa4f0b8cf6233c7854fbd90a615946d48c571e153eee3be8ccf19ba3d1e6d8809492cb0cbc6538db700cd3d5659f87791ea939367268b68940f2ee472f8a0712ca251c59f8cce98932b545dc8e5f140e3e3c4b28ca3128e3dba74cc1d30a0e343a74ec3c306e6343c2258d7299db29cc7338ba5071e2ee467681691716397c6408a071b4e25943388947167e333a676cad512c633b45028e8d18da251c1e18e9d128e2b5454f893718ba0e3c68d8ce1165621fc6fd8e991b4e19c4686873f17f60abc6244ced95aa258c1c78bb91cbe281c4b289471d3a251c56a8a9f126e346c670887f1d32369c3388b3f199d38364a38ccf06c23602647cad5027a2e5a624cf1917793a7642985651b4e3a727d8ca9f1412282c5428a8317f22ebc5e38bd11d1a31b478889470ce223dc02c8da71b0237847d84e0f9ec629dc5bf8a849e23251c08a84d71a193ede4a38f049eeb3dd47db89e11e213e964498f9c9f7324dc4478ad1153a256c74a8d1b10fe1c5444989551c5e1a02761cad11d86346c04f88531b4e38724afc67b040234ec667836119c13c465f38b79129a2a745b38ad51e222f9c5bc8b6715aa2e9460e8b6912be3ee4636894d1f4a321c4b08a77153a256c7b08e0f1902207c6d38d951b2e214c6098c491656074c6478d08989305a470a83c30656343c5a58b3f0c46312429a88151971383e0b48b7916ce2b547b083c3126e29dc5cd837306022c2479180090c9224a41958dd5193236846878f791a1617cc166862315f229a47078d73168a0f2414c8a5b1ae2345c7018ebf166e2a5c6c087150d861a044aa8d089e2331544478fa719e63e0c71788931d2a214c6d38da91e2127460868c689f3b2a744478ad1129a2aac4c883671ef63b0c16484610ea62a6c6bf8d831f063e746f08e270542072467089d110aa1f9c70686a308de33b2706c5a71b1133ce09b84611e2138be4a68aab12ba26446bf8d831c4e27447218d889a972cdc5a48d4a991f0d5c6474fb997ce2de45b38fab8b5a3eac64081371b4e19c47cf4fab95aa16b44a68937153a256c7d58d0d0d82387440f8da71b26214c7da4fab953a256c30b80591b2637847da4fb797ce27847db8a05150630747af8ba49f6f3dd473d8f851f6e3d8473d8c871f563dfc7dc8ad1192e0b246f58b969f73308c5bc8ba49f5731547d589eb13ce3dfc7dc8ad513f62a7c7b18a771c5e2b5454f8a7710b6320464184b50e42207c6208d8f168e1c541ab8a79152e323c5aa8f8f0c9216dc2528cf3059a188c7064e2f973608c45848f230c9224a45b88f8f19322a5c7bc8b3f0c461c541978af71892310471783cf0aca1b0c5a48d911bda35f47a382289f73308c5bc8ba49f573d846438f7f1ec639ec4fd87231a2a06ac5b88f2317362a7c49c893b1902207c6cd89fb0e4634540d58b711e462e6c6408da710a62b547b18a7712563e3c54b871518813ede6368fb71f5631544a38a9f1ec2321c26b8f0511ee01646c08de1153e3eb45cd8f6314ee3c8c3248f8f065e2a5a7dbcc2316f22e927dacce11a3621fc4aa4fb39b4e214c6704e99990238744aa86c11d3214c27d7c7fd1f5d3ec656a8e1f0fce31027d7ccff0f8234127d6cacb096a346a7d5c9471f52308c5bc8ba49f5304543f68c3e9c1b38342458e149f1f27ec577888b1c7d3e3656a8c81096a369c4298d1a9d872b447618e189d833b0474a4f759eea3e947c08f8d13c22f9c7b08f8f1cf63e144fd8c6d0d361c8c68a81ab16e232927c7cbe71ec231546438f631cf63e1453b8aeb13f631b434d8723146e34547bf8b491116003c54b8a911f1d3e8e7d18d149f4f2b3c6408c631c913e964f08f8a9f47311c5878009189d39f65ae802118753c8679080089f1f2a9c5678939127639ec7b18adb065e3e3c5858b9b06ce216c640881f026e31946c78d911b3635f46c0875318ce3dec4bb8ce914f22acc4ea8e7d181d3e3e5678aeb1cc62d645a38b2b0bfe2e6c1b3885b1902207c09b8d8f1afa33a45598c049f032f9c4f08f8116f93e367ba8f8d13c23e2a7c6cf7513c22f9c7c68f61190e39ec7bf894715d63d8c53b8b0f1f1e2de45d28c2312fa25ec4bb8fa3128e27ec5758e3f11162a5c5538f8311ee2cfc5c04fa382c6192462782311736320442d8ac9103e04dc6d38d8f1b2236643388ce917022ac47c18d81152e2a641b085671a4a323c0ae88dd19f13e3e4a38e7b13f624e449d8f631f1e38fc3248c4f04622e6c640881f1b4e366c3388f049f43279c67c4f9f9292343466787310efa3e765518aab132235fc6c18f8318d23e6e4e98e269f17256c5f38f8a9f3312ac01a8e289f2f17fc7bc4f95954e3e0a7c9cb0f046217fc6278f9198422d627c7c94711162a5c553832f1f062a6c47b8f051a8139065578e409cf739ec7b64f8d98aa2f9c7bf894713c23a8420d8f8a9f0b2da47c0ce7b18393e2e5bf8c229eff2de45b34f73954e3e261978d3a9eeb2f9c7ba8f8916f22e947b98f7f17ce3d847c58ca912522a445878949190e3d8c53b847515463e0418089e917362d646408aed026e3e0c54b4f8182d232a4587832b12522a4464c8c2718022a8c23a89491ec629dc7c0867111ee369c6c08c81065e2e6c54b8f791a162be45348ead14b63e127c0caa3129229dc59f8cc30e7e) (ReplayFast.packedGroup 6 0x2cac5a38f6713f234540d58b711256399c5d28bb91f4632a45c58e5f19023e3c09b8ca31afa329a7b3cc3d1ece33b467980431d862e2458585ff16b22bdc5758f9705ea3aca679ce67174a33cc7d38d7d1712329c58585ff19053da61b38f691c91392e5768ca29907328c5768b589d873e9c32f8c6386ce32046318e1a96571a6c7338ba50a72317c693838f177231c472f8e63195e2c3c5898b0b1656237461e8b891bf637dc1b38c8110b604f440f8bed1b1e1b5453c4bed97da324a6fecf3b0d8a369c028814701192596553896495ff2f1c4a38c5d18be0e3c5dc8f831d3e328c73a8aed17fe38bc67884d3195e2bfc46e84751cbe27ec7168dbf17ca28ac67e4e2f82c62db462e8c5f071e2ffc7368ba90baa387c6d386711ea93a7e09e8b969a430d8469d4cf7968e31741c7830709b637ec65188dd15da33da7cecbf9175e399c4c989971f3a279c5e38d21161e2bb467c816305e23e3c5b88ca91d653486651832f154e3e0c54d8abb0b2a34827c1cf95026e2e5a68fce6717f22b3c5e34f9d97722c3c6108e5f1cc60bc45b88c38984311d46548c21195d3c7e5758f1f1c5931265df85389f7b17a41c78bb9177e14e45968f7514e631747078c5f1ec23ef46248961129a2fe453b8a2d1462297c5308a85174a3e74447807f187a2f1c56a8f6f1946347c640813d182a2fa45e682cd17fd347e39189f917122e2c1808b091e4600243248929188e2db464c8dc11a2a0b344f38a8d1a162be457b8cfd1a0a01bc73083c90e52347a7cec5e91ec23dd45398c5d1c1e3ef4624896114ee3e741c78bb9177e14e45fc8a851f062b545e34f83950a28cc516894d13f22a7c62e8c5f19c2080442985650d86369c54d8f83166e19346518e9f1752296459381dd016238145a78e1f178d33d65b48d2512c2256c5fc8a77175e282c5e84e9f94be298460a8be91799367e6cf8c1b1b46342c5278a269f3b0e3c5dc8bbf14e6317462f8b4706ae1c544498dfb19463e744478e9f18793e7629c8a9f1f3a2fe45428a6114be33d45e38e2f19022f3409e8c1517d138be1668bfe9f3b30f45688f9d1f7238bc3614c499ec23ef42f4838f17722efc29c8f7514e631747078c491bfa0e3c5dc8bbf0a722a7c5398a0914162a145418bf9175e2f443ea80e9187a2f1c56a8e9f1882214c6d38b969bfb29dc7338bf91bfa1c8c1c78bb9177e14e45fc8baf1cce258c5948a9f14e6317459a8bc715aa33b430180a11d86320c6408d09027a04dc6d38b2b124e35f42e08dfb194e328c7258a7318ba317c6938df7192637545888bed1326265459f85f319b61f946014dd59baa3e3c759816916e60cac68785df14c6296c59285a9179137563248c7a9d870e3c5dc8bbf0a722fe473389f9178e1c8c5d28997132a317462f8d2717122e2c1808b091e46002432489290656311c64c8d1513ce17cc3118df71ef2342c5fd8af916aa3b0c6ea809705320f245318d171476296c65a85af17913b0e6fd820f1a46164411e8e4b1b4e3d0c6014dfd987a2b440aa8dfd18ba317c09e8e75059a2ffa6fecb97178d31267b08fbd0bd20e3c5dc8bbf0a722a7c7ba8a7318ba383c62f8d27189230f45688dfd15a228245058a8515062fe45d78bd1192e0b246f58b97178d37f653b8dfd17f2399c4b18357178e2b4454f89371f4e3b0c4aa8f8d105537f674a820110a6392c73a8da91c4617cc6fb8c03059a1c645ff4bed892627044df8bed14ba37f2676cced089d3a7e1c78bb9177e14e45fc8a85178e298452f8c5d18be2d1c1ab8715059a37ec6518bff19ea320409e8c151d3d34966928a7712c62fe45d78e4c9a4b28245d88e8c991f396c5f44f8d9b4e2e5a624cf611f7a17a41c78bb9177e14e47ba8a731892399c5fc8f8d1cce317462f8893059a2ffc73a8c8f178d3e365038bc698933d842f4838f17722efc29c8f7514e6317453b8a0914162a145418bf9175e2f44624838f17722efc29c8bf9150a2a7c5398c5d168e0d5c38a8dfb194633d47c68bc698932f1c54f8ad51882214c6d38b96940f2a7c56a8ce110a633b66d38b969bb73eb462c8b8916560a646854cf5950a2e945188a2f17122e2c1808b0919ea376c3248bbc9bb728c45168b6d1ae201bc5da4cf590020f441e48cf51a16376c1d94fbd8bd20e3c5dc8bbf0a723ef45fc8f7514e631744b08a77150a256c5d78a0b17a22da46368fab178d3ec662b8b3f199d3ef62f4838f17722efc29c8a9f126e3dd45398c5d1c1e3ef42f4838f17722efc29c8f7514e6317462f8f611f6229dc4b18e6717f22e945d78bc719da2c245c48c81027a369c73a86711c9a31b44a38a07106e3d545ff4a07871e281c5028e8d18da251c59f8cce99db0e3c5dc8bbf0a722fe45d78e67178e3ec45398ced02d231243248c7a99db0e3c5dc8bbf0a722fe45d78ced15aa2a7c5398c4f0c9231245028e8d18da251c41b8d250cf604f469d8e1d1c3e1b040e08cc29a4b0f0c627832b15aa399c5d28997132a2a7c62e8c5f071e39d45ff8e991bf60d5c7b78ca309a6349462789291932300419586491656249c5c48f791d3a2be452d8e349a4b34241e788530aca36646d38a9b1a4a05ec70f4fbd987a2b447de8a0914162a0c5fc8baf1d1a2f4463689471f513ef653b896317f22ebc7268c6d0a82251c7de8ce11a3621fc7df8d0d109e)))) (q (q (ReplayFast.packedGroup 6 0x2fe45428bc7160637145398c5d14ee33b45048a830bd20e3c5dc8bbf0a722fe45d78bd11f863dd45878a7318ba29dc34d894f1bfa1c8442d8ac909720f1c6408bed103e369c5588d8f00a22d6c27f8fc49f5330f468b87ed18ba29dc5428fa9178d3f065678fc09f932b247e04fc79636380a7e2c9af0d5d2fb65d48c809f8737145398c5d0bd20e3c5dc8bbf0a723f0c2f4838f17722efc29c8f751cce39745fc8bec9f8729dc5048bf9175e3a142f4838f17723dd45398c5d14ee2a145df853917f23e345e34bed978e3e3625c8a9f129e2b546c08f8c9ab335642f18f2e95372a7c4a78a9a940f224c5034b05960a38fa6e2cb0317da37127e0c3d31c3e36cc2a28e709c1b0c242708bdc9f7f26d42ae8cd69f532b3c70c82c91bd62e5a5f6cbe71cf6321c7b18a771eea27dc34d87231a2a2fb47bf4c6b93ee1a6c3918d1503562dc46524bed95d61944495800f1c7e2a447b08b9b190204dc5278a9700f6298a662c0a904fa33126e2cf8117ce3dd47bf8a9f129e12e46c081371b8939d61648deb172d3c863918f211e452c0e5818e7514e631742f4838f17722efc29c8cf518da25845398c5d14ee17a41c78bb9177e14e45fc8baf15463dd44a88237097236046f488f711c6115c7ad8ccf185e25cc5f68e4e9ceb3e2c5814f8d826e2e5a5d4cd81026d2c0e5818a7318ba17a41c78bb9177e14e467a8c6d175217a41c78bb91cbe258c5398bbf0a722fe45d78bd11f1a2df47338e75138226fc4cc89931eea31ac5e34ba9960629cc62e85e9071e2ee45df853914ee28245418bf9175e2f445398c5d0bd20e3c5dc8bbf0a7233d46368f75129e2ea45398c5d0bd20e3c5dc8bbf0a7229dc5fc8a851eea2f1c3388da700b2253c25c8dd5172d2ea659f8b8092cb25946514c6b897208dc5758c5d18be253c6938c6b175237dc25584ff192638a45ee81371b4e2c8c6bc8f9500a220e4651889913f601bc1d38b471a0610fc67f4e9d949e04dc5ca4f9395d63e4a7c6ca9f0bd20e3c5dc8f75129e08dc25c8de911c62f6c7354fb599023ed24aac30909c2303a6eacab91bd1371656a8b9696072c0c5f38c6d16623dd2635c4b9129e26e46354a4f929e002c5538d809ea7040c7a94b319efe253c25c8b311d26308c5bc8ba4966319c447b8da71b022ae45cb4fb7959e1fb420d8e19185a3eda581cbe71f092a6e25c8a9a9e0f2f9c7c24a6b94d6152a792c67b12a235143d18cce9d27252c11b8b809ec32c2c7b04f9d961e30e24f6c9ed16b13d9e0108ed49ec317fc5ac4fbd88363b227bac9e11eea29cc62e8fbd1c1e3d842f4838f17723d9c5048a0b150a2e945df853919ea2fe45d78f9d15862c3c5858bc7187a2e241b38e9318da3c9409e8c809e4b17cc4b68a6114be29cc62e8c5f1a4e30546fb8c031902318c792881e9d2330543db8f01092223b46554c2b959230aa749ce491d2530ae42d8c5a9f3b3d9c7ba8a7318ba17a41c78bb9177e14e45fc8a85174a3ef47078f611f3a30ac09e8e910d362fe45428f071bf93a4661e8bc70e461a6c4fc8c811d222e2459785ff1a2a1944495800f1836368c5488b5916062c0457b8f971662125c5278d6d14b23712615cc5d0a722fe45d78a0b1412383c615869b0e4627e468a81ab16e231ea615cc3d1856345c1668cec98572a145e38c5d18be297c5308c150be6349c6fb8c03159e31741668ced0e32388c6158dd49f3b3d9c5428f7514e631742f4838f17722efc29c8cf517f231b45e389471ece3dd42f4838f17722efc29c8f611f3a19ec09e8b3f19861b0427f8e289f3b3e74539894717f22ebc6478bec9a2f08741408ea69bab17a41c78b3f0c462fec33483d31955392620d83a91d4d320e59b8d3a99e71c2434f8d8697db282c5048c5d0bd20e3c59f8f5517022bfc6764dfd950a2e945c48b8b1e463e4c4948af719323e5a7cec94712da323c6868f9d0d8204dc27f8e28991f19c46d38e2f895613fc7144e9f8ce2369c5cb4aff8d3e3a9a7dec9e10bd20e3c5dc8fbd1ece2efc5048a0b15fd3e0e56c8d1b99c221fc68d4aff8a722ec47424d1f961e2e245c58f231d4324a45488c9919f22bdc7cb4f9d928e24ec49c8f051f3e361a676ca6114be305462f8bff17d22f3274dc13711ee3a6a7b3cf7514e631742f4838f17722efc29c8cf51f7a383c7b08a77071e2ee45df853917f22ebc7378e67174a258c4b08a7318ba3d9c1c78bb9177e14e45fc8baf1cde399c5398c5d18be349c4a38ced128e0e3c5dc8bbf0a722fe45d78e6f1cce2d1c7ce8c3d1d4211f468f8aff071e2fe45d78e6f168e347c4a38e67174a317462f89e7178e3e0c6518aed1d3e39d45ff8e2f19f22c2c5c48c811b4e19c47aa4ea1871e2ee45df8539128e2d1c7ce8c3d17f2399c7508bc699db33b44b28ca302ba04946fd8c8f0efa2f1c6fb8dfd17da19ec09e8cc30d8213fc7144c8f97722efc29c8bf9175e39bc4a38965194604940f28997132a317462f8bff1cea16440a38d23179a02cc6474ced928e264c4ca838f17722efc29c8f9d187a33b44a38bf91cce2e9462e8c5f071e279c5e38acf1d423e0c74f847d194639d45768bff1c5e33e45858b891902369c3388f5499db33b47338bf9159e2f1a676cced08fa3eea676c38f17722efc29c8bf915fe399a7b3cc6d13f21a6c3918d150ca2003c5e38c1b1522) (q (ReplayFast.packedGroup 6 0x2c0c7838c1d177e29cc5d285391d9625946ea4ce997622e9460e4e2d96fa2efc29c8ecb1aea31b462489471c5e369c3388b3f1701259654f8ad512b62dec4fd8965027a207c09b8da71812363c429854918822d1c38a8893194637d4577888b1c5a38fc5f286491cda3c8c5d18b890baa193425a885b19d22fb4559898b1559259656a8b96980724e4636893b1f562b546018b9698172bcc52c8dd897632de45df8c3c989331246eacbd117f22eba674c72119d1300e40f8da70ce23c446cd4b0393c22c0a707caed1add3df64a88aa31d8d3b9e4dd8ee69cfb124c73e8c3b14ba3df2692cd811eeb0bbc44c4a7796421fd463f4eb1958e3ac27c9cad3193a388c0108c0e9e4b253c55183a91e4a34ea581c5e9071e2ee45818a611f2629dc5df853917f2399c5e38f75160629847c98a770bd20e3c5dc8d25159e383c5f384b918062f6c59f8e6a9a4b3e4c58185e9071e2ee45308a77177e14e45fc8e67178e3e4c58185e9071e2ee45308a7712c22efc29c8d251baa31b47078c3d17621ddc5fc8baf17ce29cc7ba894f18163e347ba4c0b9cde11d434d8b0f181624a45488c7116b22d1c57689649bab2c0c5308f9314ee17a41c78bb9177e14e45fc8e0f17ce3dd47338dd51f8217a41c78f7516063e4c7078a6114ee2ee45df8be70a722fe45d78bb114e6253c7338999132a2f1c7c68e6f184e177c4588dfb17f6083c65d4fc1987a2f1c5dc8acf1f8137565ed8f749ed32b1c7b44bb19f2617a41c78bb91606298453b8bbf0a72258c4b08bb11baa383c5f38a731eea37a472e8aeb0d3627dc29c8bf91cce2e9462f838f0e4634545e3800f03562a445b88f6116563e745c48c3d15923b0c74e8f1517fd37a62f4838f17723dd45818f931c1e298453b8be7153e253c5ed84b91bd2238c59f8e6a9bab3dd45818f930bd20e3c5dc8a6114ee2efc7078be70a7225846928c6d14c229dc29c85e9071e2fe47338bc717b6253c5dc8237097239ac4718dd518053e4e62e8a7317ce3dd47c98f5f1bee3f2a7afca73140a3db47af8ba49a5f2a446974fcb96f22d9a5bfcb7f16f93e4e62e8a7317ce3dfc62e8a731e0e3e4c63687231f162f9c73d89f71eea3f2c7e68c5d14e63c1c7c98c6d1f963e2c5f38e7b1eea2b5473a8a9f13ee3c847e18b9a9ceb315473a8c9718462de45d24fcd9f022bac68a800f03562a445b88f611f3a2e6c62a836710b62b247b1893b12723e9c640881f1b1e366c4bb8ce915623f0a7e5ca731eea253c34d8f81153e2b5425c8d81026e2e5a64dcf231612326a7e4ca911ec13f161f68e9697bb27dc34d8a369f2731745398be71efe3dd462e8a7317ce3e4c25c894f0ce223dc6d38d8115722e5a7c9ce9318462de45d24b039eea2f6c58185e9071e2ee45df85391f2629cc62e8a0b14ee2fe473384b917ba2ae45e38c03167e39aa5eec4b9129e2ee46db8661167e39aa7c8c16918162c3c7c84fa99092383623e8cce9977040c39f8f53197633b66cb86169f8308dc25c8e6b18070e046d38b9697ff2ffc739813d17293cb67968e189bef2a8c4a784b91a7a369c7174bff979a2ffa5bfcb7f1839397e54f8d3a9f272f9c7c98b0317ce28147b68b7917493e4e5bc8aa31eea2d9c4a784b91a7a369c7174fb5983a3db42d68b7c99eb26ec4e683ae9927253c6494c5b91a2316a598c4db18093d9e7708ad31c4632747b34b0396062cc42f4838f17722efc29c8cf51eea253c7da813d1f26397c53b8a8517f22f1c7638ab9172d3e4e34d8e0f0a7204f45048a771cce2fe45d28bc719022e247c98b951879349e56787ed1c312ec65418bb117a133d62f4838f17722efc29c8b3119ea31b47078be71eea253c7da84010cf62f6c11b84b91d2639ac69d8a77154628245418bf9175e2f42635cb8917492c0e59885e9071e2ee47da8b030bd20e3c5dc8f751f6a28245df853917f22ebc7788e84960729dc72e8ef11ee93ba64da8ee896632cc462e8a7316063e047c58be71cf63ed46358c551a4e3dfa6fecd870a15349e09e8b94966331745398f0718da2f9c5988f74992708dc6674b039eea3bc47da4dc5959e388a7dacfb51b8a17a41c78bb9177e3dd45818f8b12c229cc62e8a7714be30544ad8c23174a2de429c8bf91926349c5fc869b15462c3c6fe8fc3178d349e61e89611922349c6fb86e918063f045e34c9392c229cc62e8a771922349c6fb8c9314be14e45fc8baf12b6308c5d28b79154625a44a78ced117238345398c5d14ee2fe434d8b0f1bfa3f0c5e34e0d987a345c7068d8308c231ca7e1c94f09722fb27dacdc50bd20e3c5dc8bbf0a7225a44ad8c2317f22ebc74285e9071e2ee47ba8bbf0a722fe47c68bc69bbf31946f08ddf126e2b547da4dc5960637145398c5d0bd20e3c5dc8bbf1f86317c6938f751f5226fc4e08e5f1bee324c5ee8aeb13ee399c5d2853917f21a6c539894f071e2f6c3918d15146e2f1c007807b1522328c7448f61154e2fb45c44fa99f86371453985e9071e2ee45df8f7516063ea462e8a770a722fe45428a5f1c1e3f1462e8a7717f2297c542869b161e37f462e8c5f1a4e37dc60a86e918063f245e34fc5987a317462f8d271bee30543748c031f822f1a7d4cdc514e6317453b8a09150617a41c78bb9177e14e45fc8baf17a2383c6768fa91b8a29cc62e8a770bd20e3c5dc8bbf0a72) (ReplayFast.packedGroup 6 0x31b44a38ecb0cf62eac4f28a0b14121df46258aff199d38f6765813d150a2f1c56b8b969c1f2c9c7074a3194622a145e38ecb027a38ba55acaab027a387c7148abb156a072471e89411a9d28c662f8ee514622f4c46c8c5f17562c0c7728a3117a62fe429c8c91191a26d45df8be91d961edc2a48a6114be321c7808df5167e2e7c33481fd14d9321e62f8ee517a632344da8ecb0f6e23b46654ba78ac63af61598a74945f1edc4d98e829923317c5d58b031dca28c45e98bf90a722efc5f48ecb0f6e15245308a5f0c460b345368df51e0223646484a3197f214e45df8a31168e3b2c0698b3f0a4a17cc5368c8d097214d4114496d92da127c7544a3197562c0c2a48a31145e1ba46fa4a2f98be28bc5188ebd17562c0c5f48549174e2a144cd8ba314a2321c646853917f23714765813d150a298452f849f1db62f1a6e2cdc5163e2f1c76b8c3d162233947e384be9b8b317c5178c87191a14e45fc8be91d9604f45428a6114be3b846298bc69daf2fe45d78ecb119e2eac4f28a6114be282c5048ed71a2e3712643c5f3146128be51885f31d7a2c0c5d585490dd237d4517899b1746321c27f8c5f1d2229445308a5f17d23b8458f8fc7097e320c4b24c879d7a28c45818bab0a921ba46fa85f30972149459f8ecb01a6321c5398cad09b62f7c29a86ae995b3b2c133840101a6321c539896d0aa2051c29a8bdf08a6393c65689451e2d3f1e6b28fc6945f2c0c5d5854914621ba46fa8525167e3af4765826701a6321c5398ef917be14d425c85b506de1542748cc5f17562c0c5f48ecb066e15245308a5f169e266c5d1849f1dc23a446ad8b5d16c20acc2da8a749df32a9c0058ef89d233b2c5308a5f10a2356c76a4ef995c61f8477c4a3198be3b945e98a3118be2eac5818be90a92298452f82cd1bea23647484a3198be3b945e988d918be2eac5818ee517a623b45188be91d961edc2a48ba714c2297c59f8cab1e0237d45178b9f136a26cc6468b5d187a1e245b04a2f945e28b462e8b7796ee33ea518cc5f1dca2f4c5f48ecb0f6e298452f8ee1146226cc5ae8b61167e2fca6edc5630712332a518c5fd1d961edc5308a5f11da3a0c6658b5d0ac62d82519c4451c3d3af64cd8ebc92cb31dc5d589e5141628245d989651d093af662f8b031756152475e8df517462c9c5f48ee51d961edc5308a5f146628c45168b3f1bb627e40378a590be62ed45e987fd1e02371c75f81dd169e26d466a4ddb967e317c5d58b031dca2fa42a48ebd1bea376c5e98ba3164e3b2c20089e5174e298452f8a31145a282c5048fc11dae32ec61e8eaf191a2ebc77884b9129e3a1467a8aed16ba33f45b0810f10a237746418ee09f83317c5d58b031dca2fa42a48ebd1bea376c5e98ba3164e3f045c98dff141a2c044b24fc198be2eac5818ee517d2152475e8df51bb62f4c5d18b271d9604f45428a6114be28c45168fc116062eac2a48ebd17462c9c5768b03175615246fa8b0118ee3b2c4678bab13ca2a145058a09178e2ecc7578e851a2e3bfa7e0ccfd021e37747e08a3919063b846298de918ee2eac4f28a0b14123d9c5d98d169bd33abc5e34cbb97262594765813d15aa2e5a4b2cecb150a2f1c5fc89650a7137fe76583370bea04f45428a6114be2b0c5888b091dc2314c0438bc7134e2a3c5598adf005e0f946428ed49727317c63b8b03175615245d18b2717262fa4765813d13ca298452f8a0b14123a146ff8b111db62eca6ffcc77141628245818bab0a922e8c5938b9313ca3a145068b0117653b6e6298ee09c8b385c3898d1c941b288c5938af3146228b45068cfd087e0db46008b071c2e2abc1188e44972728c45168b0f15da31ec5c98cfc9907127c5898ce4947328e476588cf175627945058a091d0a2ebc7578c831db63b646ff4c839472282c504821d19053f0676588cf174e375461e89659de232326eac1551dfd320e1408dfe9603317c5f48ecb027a298452f8c531dc2127c5548b0115fa29445798ce50cb612fc5c68d1d0c5635b44a98c831969376e5308a5f1e02376a75ecc5f16062eac2a48ba3164e2fa47728ecb027a2a145308a5f146228bc5168b3f0dd22f4c6ed8cfb08c619cc0fb8c0116da2a4c5da8cfd15fa29046728c7b1dc2314c07b8ebc9bb723b476587b711b232aa62cc9b316b93d9e76588cf14c2297c7b34fad96d22eac4f28a0b14123b8a765cc5f14c2297c60a8be89ec718b40598a74992317243078caa9dd31fcc7744c5d962231ea741c62f1d0530ce58f86651d7e196c6724dbf9b7e2f945158bb4979b2da45d88ba5183930365f18bcb0a9139de4fc89f71bf239ee7c58be71cf5317e62f8e7716062f346064a398e4a2ebc51c8c771865317e62f8c5d14e63244732ce651ec52fc65e589e593ca2fc45814f7f9efe38b45dc8bbf0a72308c5fc8bc69c0f274c7034c099b36185a7bfce2d17722efc7bf8c6d09ae3c4402c8de1128e23dc5dc8bbf0a722fe433d8c090926256c765854914122f8c54f8fad1b022cdc2a48bb9177e14e45818c0d1f962d9c5f38b89171629cc584830118ba3e543268ca317462bbc4458b27179a2fa462c8b4719fe10fc6008bbc98b3310462c8ad90f5230ec6fd883d1bb633fc5b683d69d972f1c7b64f7f987a3dfa674ce051c6d300e70184be9c5b2ee47168bb918062da46748b691772))) (q (ReplayFast.packedGroup 6 0x317c6ab8c671bea3b3c7698abb157235744c58d4c9aaf2c0c5f58bcb093e266c5d14c6793c62c0c09e8beb17e239cc606838f17722efc29c8bf9153a2f2c6338b03027a2fac5e58a5113362e8a633c99b1746273c32d8b8d04ae34724e7c9e3163e2fac7398c0d071e2ee45df853917e224dc6738b7d020a31ae6358c1c936f30745be4d6193c62c0c6328753027a2fac739881f181e2af45f48bef1f2630341c78bb9177e14e45e58db31c3635844c789b713662e8c62f8257093e34744068a931e6224dc7554abd9576272470d4989827a25bc4ae8e73103e303c49c8adb0c3a0bdc1b38cc913122af44e78c66931336cc4c481369a23278c24f8c33194629cc2f98f649f2704f4739881f181e2fa46328753092636cc09b8adb1cfa30ec7588ad315be3e4c6648e1b12f6261c4b78973131336244c48d60930f04f47398939103e24ec6cd4eff957635825c7c49f19062e3c68e4a9d96262df452fcbc71839349e09e8e73103e303c632875315a2349c52f89c91c45297e09e8e73103e303c52f8a9d15a231943a98137103e2b6c7bd8eff199227346c489871a99297e09e89391ce631943a98deb192e297a693c13d127239cc6f587d5111e297e49d8d40926f0af46414ec597963b12631ca5d17de2fa24c0c93b12722b3c4c08c650ea604f47398deb026e2b6c6318c650ea62b3c3f68e1b126e04f440f8a5f1a4e25e41408c97095613fc59f8d1098c73504551894d1b0224dc53e8c6318ce355c72189cf1b1134466d9838b1bd6012440f8d8d026e226435789ad0e7206f468889831f2924de4a1893b126e2b3c4c0813d103e297c73989551b660e2c6f5804918ca04dc56d8941065e2b1471d84ab09fe3e9c1b3897712b6223c59f8d551b26363c4d781471c4a29e26aac08d1a22061c6aa82a113ae35444e58d5692ef24ec49c8977158e3b0a4bbcc631f4e216c6408367027a207c09b8c651bd636cc7398d8f1f2a1d4c024838b1b36325c4bb8a7913aa303c01084ff135e061c6888b3f01192b167ca8e7315b636046c4864d139229845624a5f9ce60084530c177181d2f466258c6c9bf7264c4cc847e9dab26fc4e08ed492b30a9c56b8e1e9c8326544c98cda92af29bc72d8c0c954b1b745528c04955f2c0c51a8ba317422d8c5e54e6587e635cc5298d1c98cf2cd46334cd392c6334a4afc94712bd394634d8e5095172cd45a98a8a9f8b26fc7e24c9b8462326a74bc9bf1d2d31865a98c6094ef2c4441e8a769f53252c7d44e6b9cd6399250bcaaf142d38c65578e309993255c6644a01940239024fac9f512b128a64fa8a289683265c5a04a99932e2a62538ca710a912f2e5e58548952f37ec54b4fb1928e3ec2798cbf91e612e165ab8b849ebb2bac7ae4a3793ee28da6d5c36f1b55383e5798e0e99072c7c6414bdd95d62f726efca9f1bbd3e5e5858f96952b10c454a4ba78bfa2e9a504c3d31c3d3c2e2a08f0a98c72b1c6314f4f954a3d3a7a9c94b1ea52e1e4dd8b869e8b12ac7a24a0b95aa2e5a72fc9471cbd3a1e4f08e8693cb1a7c6a24ee39dc62da2747caeb074e3a3a53fcbab14fe1522765ca851eda2fe45e34a8592b62fe45e38c229d0726cc74149a397fa31fa581c9e316053b964948a9319c92ece569817714f92f4e7868e349d7327e475c4b5f82d227e42e38fa29d6b2b4c70d4b3b967633ea65bc8150a6a32da518c4ab1c51319e6328753026e2b6c63389d11c3530365188c0c97c728c45f18eb51d512f0651885e917822d7c6fa4ba194622e8262fcbd318bd39ce7398c5e941f28c45074c7798ee2eca69bca311a6d298e5188a629ae728c46b94d2d946234b26b5ca311ad52eae5188be297d32fa462f4ec7929e3b1a518c9e314613c2e4a38ad11e153afe5938ebe9f5b14d41b7808c9923251c17e8cce9463317c63b8b3f146232445d98fad18da2eac5818ee513462f4c4a38a85178e2fe429c8bbf1d9619ec4f28549141628245c18ccf17a22a0c7be869f191a37d47ad877914d93a9e39f8a6c934731dc58189a319222ecc7d68a85178e2fe429c8bbf146231b47538b3f18be298452f8bab17d23b845dc838f12da251c765867b13ca282c5048e3d199e39247578b1119ca2dac63d49a398ee317c5d58b031dca2fa46488bb314623eb46368b3f150a2f1c5fc853913462f4c4a38ecb0cf627942a48a0b1412333c5c08bd115063df434f8c8d0eb637d24d1c9471d961edc33d8bab13ca298452f8a0b14122e0c5f98bd1199e2d845418b5d12e63c3e4d98f0e956b08c470b49a19342268c55a4eed827a3bb45cb4e3d9d962eac2a48b21163e2f3c5d18aa7034e34ea601cc0319c93a9e75384ff1d9604f42558e289d4f317c63b8ea71572298452f8be91c7a3b845428bc717662fe429c8fad146231b44a38bab177e2c0c76585491a760cbc5e7866515fe37d2648cecb027a38ba753cea718ee3b2c09e8b9717653a9e5428ea71d9604f45cb4ea7978e2fe475385389c7b31dc5188b03175627942a48a0b141238f45fc853919222b5c56c8bb31d0a3eb46368f7315fe37d2648cc771c7a2fe429c8c911d9604f46294c9197663a9e5188fad18da2d1c5818ecb04022eac4f285491416282457f8df51ee63a1454f8ea719c13dce4a38bbf1d9607947b98bce9d4f3b2c33d8bab13ca282c50485ad1e223a9a57fcfad1462) (q (ReplayFast.packedGroup 6 0x2e3e6938fcb159e387a633c9e312fa0e3c5dc8bbf0a722fe427f8bc6956f278c5f5897d071e2ee45df853917f22fc45b48c1d09fe2f1a751c30105ea11d44fc869b1d463ae24e8c9f915293c266a48e229c3325341d489791292386447b8f089e5b2c0c4be838f17d62f2c15e81251bea328c10e82b91e593d8617a8f6115ee3e5a793cd271e4d3a8e728865115ee3a8a779c9e31a4e25f41c78bb91bf22f9c7e58f27959e387a5cacd2717292dd64f18beb12fa0e3c5dc8bbf0a722fc47438ba517623b2c27f8d27159e387a4c2c35d1366020c4768cca9d7b021c75e4f9395aa387a7d9cad51f66387a4baca5518493cce5a78beb17d2124c01a8c5f14aa309458881cf1875389e5f58be9182a00247958b231d893cae52a8a2317d62e3468e862b1d8a302c0408cb4984b095c75b8c251a39303e6c78acd1ce600bc1f28cef15662b7c6428c0e9aff37446e381dd0b0228a24a4caa3075225245f48d7f1f2a3e7c6c18f2b139a3b3c7134f2b91ee185c56d8e731c4638847998f2a92f30b2462b8f9f08c135265818beb17962fa47678bd91bea1d6c62f4ed385023b62798cbe909262d3c6ab8c3b056629d25bdc8ed19553b365f58bf10d3e1c24752497188ea3e424becbeb1ce630325d0c7771c292d8e5b1899b1741255663689e11dc53a5e62f8a7116c62eaa762cec5160526064e38c1517d12fd657986510356298c58b8b2317e9349e4f18b03027a2fac5f48d27138e30545f88e73181a0e3c5dc8bbf0a722fe45d78b9d13022f2c63287530926207c5d98c3b1d2e25545ec8df518be25f44c38c97153a25c420d8ecd04fe2dec3748c6c92e32c0c4f1813d17d62fc44c0849317d2349c6328753176630ec7398c0d071e2ee45df853917f225f44c38c97153a3a5c5ec8c5f1aae2f2c40f89551bea271c60a8b1d193a25c44f18b0312fa04f45f58be91a4e271c60a8e9717b2317c5298bcb103e39cc4aa8df5092631943a98bb318762c74606838f17722efc29c84bf179209fc7988f6c92e3339415e89889dff3bfc59f8ec892fb2c0c4f1813d09262fac5f48d2718ca1d4c5d98c3b1d2e2f6462f8d57138e30545298bcb103e39cc4aa8df5163a03fc5f889811b4e25f44f18b03027a124c5f58be91a4e31943a98bb318763a5c5ec8c5f1aae2f2c40f8e7312aa37d44e38c15163a2fc4606838f17722efc29c8bf9175e2e744c0888f12e20ea454e8a851da635d43748c6c92fb32747948ac3157225f44a48d4916923c6c719850d097e34746738a4b147632d459b8d3c92fb278c09e8d5717d639cc606838f17722efc29c8bf917e22a146c6894d1da536365d78b9d1aea1ba46364e979606278c09e849317d62fa46938c650ea62ecc61d80ff1ce630341c78bb9177e14e45fc898117962fc40418a7d1c422b0c74b89e31606349c07f8c650ea6388453e8ad1158604f45f58be9138e30542498bb318762c747398c0d071e2ee45df853917f226045e58bf10106207c6c68db312b625ac140897d12f237d44ba83891ac62d547c98b4f199626144d881bc92eb317c766827f1e623db274bc987043a0ea46fa8e97169e355c62f8389199626d45b38bc716f230745f38b691bf20b346364e9793c62c0c09e8beb17d2349c4e38c151796261c10e8df5075225c458e8bf11ce630341c78bb9177e14e45fc8981150a3b4c5e38eaa9da7278c09e8beb1ce630341c78137057a33940028bb708ea31c467c8f6515da29cc7ca8ca29f27339c0028bb71f260af47658fa195d63e847314f9396fa2f1c60e4ecd93c62c745f58e73181a0e3c5dc8bbf0a722fe45f88d5713123c7415e8ecc9a4f278c581813d17d639cc606838f17722efc29c8bf913022f2c5f48bf118ca1d4c40f8bef181e349c7c98a9d1da62d244e68eb11d2e04f4739881f181e3b4c4e989cd17d231943a9813715b625d44f18b0318ca1d4c09e8beb1ce6207c6078ed3139a2fc44c08d27181a0e3c5dc8bbf0a722fe47c98a9d1796256c3f68ed916ea106c6fa8f2713c62d245df853917e20af47794f2796fa2f1c60e4975930e25cc4ba8e211e4e2adc4e84e9798be3a5c581813d1aae2fac5e580bb18ce37d274bc9871db20a0420d89891bea0af4779cabd18da3bcc7b689f70d363c7a779cbf9178d2af65fc8b69178e3072769c13d17d639cc40f8c0f17d231943a98deb1da6261c3f68abd1de6278c5818ed3130e04f45f58e73181a0e3c5dc8bbf0a722fe45f889811a4e3e4c5f48bef17963a5c1408df513120af412b8b8f13362e8a74bc9e3027a2fac7398ed3130e2fc44c08d27181a0e3c5dc8bbf0a722fe474b8b03027a2fac5e5881f1ce631943a98ed912aa37d47c98be917de0af412b8b8f13362e8a74bcb7d178e3072779cc5f17b226cc6ae4d61983a2da4636498996fa2f1c60e4b8f94a22e3a77fc9e3175e2e746ba8f81128e253c6fc85f318d93b4e5818f931a4e04f45f58e73103e303c5f48bef13022f2c63287531bd63b4c581813d17d62f2c77f89e3160604f45f58be912b62f2c10e8df5131235845ec8c5f17de3e4c1d4896f17e226046938e73181a0e3c5dc8bbf0a722fe454e881f181e04dc6be8d91093e29447798a51093e2c7c286880d1aca380c5498b3719ca3a5c3328d1116353bfe4cd8ba29da73dec769813d17d231943a98db317b226cc77f8f269da7) (ReplayFast.packedGroup 6 0x105c78d8fb1187615947c14ced93c62c0c5ba8c5902d20f0c4b58beb12fa0e3c5dc8bbf0a722fe45e58be917e2309c6548bc716ce0cac60e8ea516f22da44a68be71bf23bd46fa844b17de29cc5a5838f059a3a6408d8c6d192a2fec1078f5b052e1cfc0958cec9deb2fac5f88c1d16d225ac752894d1dea2c0c4be838f177237e45398b75195200241958c27169605a41e18beb17962fa46818c1517de275c7958df5059a3a6408d8c6d192a2fec1078f5b052e1cfc6764ef592fa0e3c5dc8df914e62dd465489291522309c5a584751dea25ac5f58bf11d4a253460e8b6916ea309c5a5830715ca1a6c7a3877d18d93bd664a82af1dea33dc7a38b4709b6392c67c4cf796ea32a44948a9112fa33dc572c96b17d62fc4752894d183a2da45ba8c27169625f41c78b5f12e231b45768ecd19460ae47dd4f4797d62fc460e8b690d3631b47668ccf1e8e338a676cced16793cae5ba8beb17d2124c428849b1876317c58e8d571e55340e5818b7517d62f2c5f4849314ba112c5ae8df512120d746818c3a98b3278c5818b7517d625f41c78bb9177e14e45fc8bcb17d22fc47398fcb17ce29cc6fc8ecb178e2d9c4fd8c1d18462da462c8df515ca278c4be838f177237e45398b75166a2efc29c8beb17d22fc47398493165a2a7c7bf80e9183e25f41c78bb91bf229cc5f58be90c923e3c6518b3f0be6188c07a8c5f17f62364197866917da226260fcf23183e2e245618b11096a1c8461d808719be0f3c662862317f5307e63d8b7495cb2df45878aeb1db219244948e8f1c7e2a4460a8b491f422d1c572804d192a2cc42098405183e1c745cc8f391a052e6659f8cda95cb278c4be838f177237e476c8b75161e24a45488fa1168e27ec57586491c7e2d242498be91d1e2d7460a8a731f1e328c6e08bbf0a7230ec4848ae5159a2e2418085ff1936025c5cc4ae595ca25f41c78bb91bf22dd45f58f4b18be25d45a785f31a0e31b433c89471f29340e62f8d5712e93b666528b7498b3278c5b489fb16ea2cd45f5897d071e2fc473987051e3e2df41668f7e9e3f2dd45878aeb1c7e192463d4a3795de039c51b4c09940235ba5bac9e316ea2f9c62a8fcb179b13fc7934b7593c62c0c5ba897d071e2ee45df8beb179637e45e68c3d181237d45f58f1f0eb6317a78fcf1f0e0a27ec4b4893b17d62fa45f889391ce6124c46c8bd911da31645f48bd911b20b246f88b3f16f5316662c8ad115a630ec76c8b1f14b21c144fd8beb17e238d46818aeb136d3b665ae89b3199616c46cd8ed918ce307262ccbe917b2124c70d8a7d0fda318c62c8b8e936f319c4db4f1f97d63b1276cc7ed16d2386c64b8ed915862df420d82bd1e3e1a6c6364f4b936617f47a58d5e9813278c4b48c0917d62fa4767897d071e2ee46fc8a73140a24ec5f889391ce631244b48c0917d62fa47678bf105023b642308d7d1662319c60e8a071d822f72624cc491b0e259c23080671baa2cc45ee89470efa3832760ca9f1d81281e4a381150efa330a5eecb6918da1c8c5ee4da989222dea633c9e312fa0e3c5dc8bbf0a722fe45e38c671e4d2f765b48b7d17ba31b2598c97d071e2fa42498b49074e222c5ae8ca315ca0cbc5538b3098132fa4767893b127239cc3388c091b523b4a5e6cfcb17d62fc47c28bcd18da28145bc8ba5184604544a38c8f167e330a5e6cb0312fa0e3c5dc8beb1bf22f2c5e6872317d62fc45028b79174a308c5038a7312fa0e3c5dc8df90e463bcc5f4849316920e9c4458b5d19460cbc26d8c1710f63f2c6d384ff1461281e5ee8b7f01d2281c7e54bcd859a37d2779c97d071e2fac5f88a9f154e2dfc651888b17b92dd64f18beb17e225f41c78bb9177e2dd47798c55176230f45e68a731bf233cc5cd8d9118da25ac5f58bf1174a3a945b38c8f1c5e3e7c09b4d9192fa0e3c5dc8df917d62fc47518b7f12d62fac5f88ba51d4a2d9c5818beb179625e41668df497db31446d680509d472c2c7514cf3960625ac5f58bf1174a3a94551894d12fa0e3c5dc8df914e62f2c5f4849319e62d9c27f8c8f18562fb440f81371bd636cc1978d911b3220841c58a9919462bb47cf8c6d13f2394454a8b13168e07940ae8c3b1bea32541f28c0f028e348c2ec808c99e72fac5f88b7f160625ac5f58bf1174a3a945e58b671f5631b416689791be93e7e581894d127625f41c78beb179624e47398f9f19e63d546fa497980fe281a635cc6b16f93bce7798b74971f2b6c086817519962ade555893b127239cc2d888911b3625346344b9580d62c6a760c8931d823752779c9e31de62e544b58beb17e2319c7528ab712fa0e3c5dc8df911b2317c5c7894d075225e44a488f7167e333a5c7c5f318d92e565f38b951f953bce4f18beb12fa0e3c5dc8bbf0a722fe45f88ef316d230747938bc69de7278c779896b17d625f41c78bb9177e14e45fc8bf1171e2f9c5398f27178e2d9c60e8ea5129a3c245618ad1158e2df45c48ea318da0ea44bc894911ee34344278d491c413c264b58beb17e23a945518c1d1e12386463689f9152a2c0c5f58bcb17d237844f18aa3129a0f0c4be838f17722efc29c8be9092627e434d8d150ca2003c60d8a911ec235245c483671d623cb409887531876379c6074de198da0ea44bc8e231d9e39f415e8df49e132df47558f090ea6378474a8fa51f71))))) (q (q (q (ReplayFast.packedGroup 6 0x2f9c59f81fd01962fec1078cb718b23e4c1ab8f80996f2dfc6cbcc270fde30826cac9e3160625f468d8c8917d62f2c5648df516ea2fc41c78bb91bf239dc73d81690e4638541958e99192a00246238be718b2345434d8b3f03fa2dfc5fd8f9306ae083c7c0cdb30716023273bcb0313c62fac4be838f1772346c6fc8be716f22e946448bcb159237d43918c5917e224e44b489f71d4a39dc68a869b167e07f47c08bfb1f2602a440f8d951b2e304c65b4e77960627dc5f58bcb159237d45ba8be9125606ac5b88c7b1c2a2bf42458e3f04fe305268dcb0317d62f2c56482cd1be92b265648c651a352b2662c84ff1a36278c5f58bf1159224ec49c8e73103e37ac2b28e7717d625f41c78bb9189e37e47b7881f010639cc79c8b3f16f53dbe2f98c5e9cef3e2c6cd89e316ea313c5f58bf1159225f41c78bb91cee1c8c62c89e31ede00246238d150d363e0454f8ad512f13dbe4f18ca518f63e045618a9f12f3224c6204ac993c6313c62c897d071e2ee45f58e7315922f9c6fc85f318be00d468d881f18ca3ce40418b3f16f52b26564896b18b22fac5f88b7916fe2e944bc8ea49593278c5ba8169189e1c8c62c897d071e2ee434d8ca916be25c47d189291bf2322457b8aed12a632645f38ca31f2e2e6c5648f6e989f278c62c8b7517d62fc45f48493189e2c3c6ef896b02d211d465486491252300464c8a911d3e2ae456b8ac918763d944f18b7509262fa462c8e9f15ae30ec5648ab91576313c6ef8ca90c9211d4587897d071e2ee45df853914e637e477a8ba51a86347c60a8b47024a296c78d8ca31692346c1978ee318093d965f38f6516f22e6c4a38ba506022a347528ecd19362be457b810519f23054762813b14ae38046a58f1a9d3f278c6278b751bbe32a44be838f17722fac5f88e9f1e0e37e47468a5d1aea00246318f2b130e31946f58083104236a44be838f177237e45ba8be90926389c6ab8f310b6a30ea6d4cda918bd261e5cb8c589aeb31645ba8beb169e00d47138c5e9d3f377c4b58c5918da3a7c6ba89871a353a364f1849317d62fa45ae8c15189e2dd46ef8c27169628145878c5912fa0e3c5dc8bbf0a722fe45d78bf11e0e3a346fc80bb1e66340c70f8c65130a1c7462f89751aae2cfc61d85b519b53b8e6d3887a9bbf278c6278c5916ea2fac4be838f17722efc29c8bf9175e2fa45f88ddf16d23c1c7718c1d1bf22bac4fd8ba51db219247478e3f182a3ccc6a18e1f12fa0e3c5dc8df914e604dc6be8b309bbf313c62c893b127239cc63689471bbe2e945e88c8f18b12f465e88e9b13c62dd45878c5913be27744be838f17722efc29c8ac91716385c68d8649130e25a46b54e9b9aea361c4c38e9b1c3a0bcc7ac4ddf928e31645f58bf118463b346478f049a87278c62c8b7512fa0e3c5dc8bbf0a722fa42498ad7159230ec5c483010bfe041464d4d75928e1a7c3be8cce989f278c62c8b75166a25f41c78bb917d62fc47398c4f13c62fac5f8897d071e2ee45df853917f22ebc5ce8a051aea278c4b58a0518b224ec5f5897d071e2ee45df853917f22ebc5f889391ce6350c4f18a9f16ea05a44b58c5912fa0e3c5dc8be9092625347d5807f1eca377c6fc8d4d169202ec5ae8a5b1dfa316454f808709fe3eca77ecc3b16223c6c77e4d439d1a350c63688371bbd35d65408d75129a31b434f8d1b18ca01643be8cce989f38b46fc8be71e0e3e045bc8c6d15aa2e944a38e9f17a2308a68dcc5909fe28c262cc9e316062dd45f5897d071e2ee45df853917f22f2c5f48bf109263164502896b1a362b0c5878b11178e30ec60e8ea516d22df45518c4f18da3ed462b89e3189e25f41c78bb916ea346c5b38b7917ce37e45398b0f18b205a470a86491f620caa62bcdf5010e315c6704c4f93c62c0c4be838f17722fac5b38b7917ce37e45e58c4f13c6124c5f58be916ea346c5888c3b12fa0e3c5dc8b6716f22f9c6fc8c590be6317c4b58bf1177e14e45fc8bc71d4a2c3c60e8b7d00fe3bac7aa4c4f859a37d268dc9e3160631645028beb12fa0e3c5dc8bbf0a722fe45e58d1b1bea313c676807f178e3db2676c9e317d633b45f8897d071e2ee45df853917f22df45e38c1c989f2c0c4f18c4f001237245b88649177a2fac5e58d1b1bea33b45ba8c5902d20f0c4b5897d071e2ee45df853917f22fa45f88e73178e2d9c60e8ea516f22da45be8be714e63e0c4f38c5116522b9a628cc6d0be634c462f8b3f0c462d2c44988d917f619a462885b11be23ce41478ce29f072c0c4f18beb154625346238bcb1bea25f41c78bb9177e14e475c8c6d18ae3e0c1808b891596224c6704f839606278c5f58b7917ce29cc5e58df516ea05a41e1897d071e2ee45df853917d2124c7c18ad9159630ec5c48373193634c414c81051696325460a890514b63c6c5a48fba95cb26bc53a4f839126338262bc94d0aca315c3be8cce989f2dd462c8169189d3d5656c8087153e17f467088531b5a36a25dec9e312fa0e3c5dc8df917ce3f2a68dc9e31a362dd462c8169177a0cac3248ced12fa0e3c5dc8a731bf20b347d84d1b97ce3f2a7d8c9e312fa2dd462c816907863a6464a896b140a2fac1c78bb9177e14e45fc8bf1178e2d9c60e8ea516d22df44a68aa318da3ed47d88d0f06e62e245658d1b0aca315c7aa4fb197d2124c2258c1514b6) (q (ReplayFast.packedGroup 6 0x26d41c48b3f19ad26b660a89ad183a308c7558b6908960af4636843118e211d44208b671a1e23e45c449ad92fa0e3c5dc8bbf0a722fe45e34d61963a2fac4be838f17722efc29c8bf917e2355c5428d8d057a33940028bb718e22f1c6b04b8797d22dd42498e231c422e1c07f8c6316b92b965ba8e73117231ce10e8c7296f72fa45ba86b911b22f645bd4c2f8d361c8c4fb8d1497232c4475b4def97d2294468e8fc704ae304460a4ded96ea12e44a7849317d226046318b5d13760dbc6f68def1be62e441b78b7509262fa44c08c6316ba26ec25c8df31bde37b44a78c2f17d62f2c5ba84b915ca37d41b78df11bda1abc2498beb17d226046318b5d139a0dbc4d68cab0eb6317a617c47f185e14d43574b918a8e2e446174ae589262fa44c08c6316ba2b7c5ba89bb06de24242da83c70bc63614177867915ca15424c0c98106de2dd45f58bcb15c22604692898114a60acc1b78beb17962d1c2da83b1084a00746fa8aad152e3c7c4be838f177220842338deb1b6a314c5d98d9a95c3317c4da8ddb1122020c5708de717462e9c52b8e2c9e3f277c5f58bcb1e3e16d46fa898113362e8c52b801d084a0ec45a38b750972253c1b7897d071e2ee45df8aad15163c9c7a284ab152e207c09b8c3d18ce363c6c08ba9156232145cd4a8b93022fac5e5899b1746295c5918af3162e2d5c4be838f17722efc29c8bf917d22fc45e38b67183a2de45be8be714e6328c54587d315da2e2471a8a17160e2c3c5d88bb31cfa303c0984aad97d625f41c78bb9177e14e45fc8bf115ae2b345e38b67183a2de45c48b7d155a2f9a716cbeb179616d46fa801d084a2d1c4c0836f16ea25f41c78bb9177e14e44da8e2d15ae2b345b38dad16f22e245f38aad951629ca78fcd2513012b864dc8ae09a4b0dbc69288211bda3c7a692cd2518c60dbc5ba84b91a0e2afc55682ef167e2262692cb750972253c1b78ab9167e3492683cd0713aa3362716ce2d1592347c6478c6316ea0acc66c8abf129e12e46c04c8f85de3c7e5ba84b9167e2262556cb75129e12e46c04d1f97d6317c5298c6316ea25f41c78bb9177e14e45fc8bcb17e2208433c84671bd637bc6be8ae11b6a2e8c5d98f4516462f1c5b38c1d16f22ec44a78a9b09722df45f38a73194a19245e48b491a3e328c3e985a91bea0f1c1d74d1f954e327a716cc6312fa0e3c5dc8a971c5a20842338deb1b6a2ecc7a28d9a9c5b2fac5648c5f179616d46fa801d084a0ec45a38a5318c62a5c6338ba916ea25f41c78bb9177e38b45ab897d071e2ee45df853917d22ecc7938e7d02622d9c6078b889c5b2ec461e8b67173630ac42d8fc3052622d440f8ab11b1e2d6a554c9f313e237625d4c97d151629cc5f38c551e4e3f2a545cb0b071e328c64a8c1115da00ec0b18cf898cf2fac4be838f17722efc5f88b7d16fe30746338c3c952f2fac5648c5f179616d46fa801d084a0ec45a38a5318c625f41c78bb9177e14e45fc8bf1152e2c3c6358a8b16fa180460e8deb18562f1a54bcb7517d625f41c78bf118f619244948a911822328c54b8a7317ce3f2c5bf894f0972237467c8e1f15522ea2608cb250fa62f22545cb7517d625f41c78bb9177e14e45fc8bf1161e31ac5be88b5183a2f1c7e1885b15623212635c97d071e2ee45df853917d62fc45878b0918d52b266318b7512fa0e3c5dc8bbf0a722fa424989b507122b245458c111876158c66580831bce38b45d38b4716ce36b45d88b890bfe347a570cae103262ab255bcae106862ab2716cb75136a0e242b18ccb0106379c60785b098232b246318c111b5b2dd44da8beb12fa0e3c5dc8bbf0a722fe45f88bc7183a253c5be8a9f0d7212e46308dad1a7931664be838f17722c446cdcbb116cd30466318b75136a2a2c564897d071e2ee473d8b6717623a4e5f5897d071e2ee45df853917f22f1c5f88c1d16d224ec5898b75136a1ae463085b1010615146f18e9318da32944948a9118222dd435c8d9a982331c47d08eca9b372d1c44c4e939b622dd44a789391ce63a4c6488d9b12de36da545c0ff151539ee25c8b7493c7278c73d4bb193c62ec2783c9e31e0d2c0e6088b02991b278c6464df59bea2c0a5dfc9e3177d34d64f18d349ae3278c6b84a3b93c628ea5d1cba3160532264f189991326393c6464be793c62f9a62ac9e318a9365625c8b7495932dd44da8c6307122b2459f8b9e9593020c6328e1e96eb2c0c5f58bcb16ea2b246fa8d9502d2322470a82b10c9231647c58b231d8931665818c5917d62f2c5648df51b2a32243ad8c5f006a25ac5f4849316ba2b744d98e2d01062adc63281c91c5138b65818beb17962b246fa8d9519121d6c62f849317d22d744d98c59006a2cfc4768b9e9f17296c5e44d9593c62cfc6ca8beb18b22fc44be838f17723e2c58189e31b2a2dd45f58bcb159237d462c8b3513be27744be838f17e239cc1588e2d194a19246b589fb1e3d3e2e6fc8be71e0e3e2c5bc8c6d174a251c7528c8f1701322658189e31b2a2fac5f8897d071e2ee46fc8f0718da251c5f38b79174a31646448bcb159237d45ba8a051eda3eac6478b7f1eb630dc6134d1b82d238526cacb0317d62f2c5648df518b2365401a86e918bd36564f18b031b2a25f468d8c8917d62f2c5648df516ea2fc41c78bb91bf239dc73d81690e4638541958e99192a) (ReplayFast.packedGroup 6 0x2fac6c58c5f09262fa461d8c6316ba073c6298deb1b660e2c5e58ad71e9237d46bc894f128636b459f875b19e936b6410849317d230ec6318b5d15be33bc4d78b3f0d5d2b9625c8d809c9f2fac5e58b7509262fa461d8c6316ba3d246fa8fbd127625f41c78bb9177e14e45f889391ce6393c5538aa31b0e25ac5728a73194607945b38ecb17622c3c63d892915223e82727cb75129e12e46c04c6599b226bc1dc4f4993763d224c0cf8d16e9318e4c08c629aef1f4c58d4de3942635b43248e149be3300470a4e45996a380c004850d1c89362e5ba8d8b112226d435c88d911da2e7a572cbe71f95362e46c8d8b167e2b940418df11bc635e46bb8b75136a24e45ed854717ae14d43574d8b9b162dd44da88ed1995362e46c849317d2362c2b18c3b13ae2dd44da86b9173e020c6328e4f1f3236b473d8e929c9f3ef44be838f17722ec47cc8b669b1739cc6c589cd16ea1ae446c88ed1886020c6f18e4e9be3253c5ba4e4f9af235dc5ba893917b62b947278bd70a6a1aba572c4b916e93b3e074889319c53ef65f58be916ea3ef47678ae5059237c46f78fbd170e24ec5ba89391ce625446da80951bde3ef45c38d791aee2dd449c828119a209f45eb8b3f09722f6c7274cd19bde2fa47de8ecf167e33424a8cd8712a208745518d829be337c462f88ed1f7d2b965f48fbd1d9e2e1c49d89391ce63b4c5728d869bdf37bc6ab8be91f7a3b3c5c3893b16ea24e473984931692178c3b588b916ba362c6c38a531e3a03fc2d18ed30502334c28684bf02622d1c6228b5519822d4468e4def97d23ef47678b8712762dd449c8e73092630ec6f78db51cfa361c3f68e790bc6362c2d18d629cf33ef45f48ecf092630ec49d8def0fda36d45c38e790b46358e28a82b31ac539e65f48b751ce6318c73c8d8a9cfb3ef45c38b7512a222e410e8aa31b053ef65c38fbd16ea254455184b91b013ef65f58bcb1bea2e1c49d897d071e2ee45df853917f22fa45f88b75127239cc6c3896b1f7a39f45ec8c5f12aa2fac7db8d4d1d893ede5f58bf1127224ec5c38e731b0e3edc4be838f17722efc29c8bf90fda2dd44a58115187e2df45e38c1c92ab25545e68989192e2a6c1644fbd97d62f2c7de8df496f7002c5538fc492ab355c4be838f17722efc29c8bf9175e2c4c15e8d59000a2edc7d086e912a93ef65ba893912762e1c7398d871f7a2f345f58b7b157a317a7dec7ed129608dc20d8fbd185a38826f7c49317d230ec5698b8716ea24e47398def1766388c3f68d8b1b0e26ec56f89731b092dee5c38be916ea24e47398493136a2dec2a28df11b6a35045bd85451b6a3ac45ba89b5170e2b6c59a8beb12fa0e3c5dc8bbf0a722fe45f88aab129e36c46348db71a4e2b3c01a8c5b1c3536de5e38b671b6e30745c4895b192e2da45418b7d161a17fc6338c6d15d633e466387729b6f2dec2a28b87127224ec7398d8715462dd44a78e7b1b6d350661d8def17661fb46c58adf1aba15ec49d8d86998f311c6174db1970e2aac5ba89b515b6253c634893b127239cc0b68db10752106c6c34db19b6a36c466384fb1c412dee5ba89b511da2cfc66b4b8797d62e1c62f889116f5356615e8beb19ca2c7c7624b87979a2e1a633c2bd18cd2e1e5c3893b08c22dd449c8e731ab2325c54d8d409ab32e1c49d8adb17d22dd449c8e73092635644a58eff01fe1fb46318d3f16ba2aac4dd810d13193bfe77f8beb179624dc4b38df508c237bc6a68ec49dff35645f58937170e23dc5f8897d071e2ee45df853917f22ebc77f8e689ab32fac5e5893712ce37d455ecbeb12fa0e3c5dc8bbf0a722fc43748abd18d9259e5c3893b08c22fa45ba89391ce63b3c7698e231c42259c55d80ff1ab124de5c3846117d625f41c78bb9177e14e45fc8bcb17d22fc449b8b871a8e2fac4be838f17722efc29c8bf90a1611845f88b4d00861fb46f789891a9a3b1249bcdf51d9e3b4c5e38ea49bdf2fa42498c3b1cfa3ad26a3cbeb12fa0e3c5dc8bbf0a722fe45f8841b178e3a925c3c46117d625f41c78bb9177e14e45fc8bcb17d22fc45c38e7d17b23b3c62f8df51a8e3dec44783a91d8a37bc49b8d8c9a8f2fac5f48b871cfa2f6462f8bcb1d9e37d44be838f17722efc29c8bf917e22f346a3888f07522a746b08c151d8a2fac5f8897d071e2ee45df853917f22a746ab8def139d351e5f58be91cfa2f6462f8bcb1d9e37d447b897d071e2ee45df853917f22fc45ba8d4715a23b146f78937192636326a3cbe91cfa2f647678b5716ea25442a6846115b63274354857b1392351a6f7cb1f1aae196c25f8b8d0eb637ba6a6c2bd1aae2c7c641865b097e1d6c5c68dee9a8f2aac5518d471a9a33245604b87912211846938beb12fa0e3c5dc8bbf0a722f2c5f48bf109263ac45728df5170e26b470d8a7d1666318c5f78b5d150a26b44b7897312ba2b6c5f48b75092634bc61d8adf1e5e391c5558db8950b2e5c5424d2f88960ea44ad897d071e2ee45df85391a5e2e945708b889a5f2fac5f88c1d1d562da415e8c6d08ea34ba570c44b0752256c4be838f17722efc29c8bf915c22f345e34ae197d62fc460e8eab16d20af43b28c6d1a5f10c46978c70935b0ea44ad897d071e2ee45df853917d62fa45f8849315a62b3c61d89ad09262fac5f48ad318762b3c56183a9111e2dd46318d6118be))) (q (ReplayFast.packedGroup 6 0x3acc0738cfb08c6122c6008e149d672a1c5e74b3b96ee2ee41c78b3b179e3acc59d8bcf17720e3c762897d027a2c8c52b8e8512fa04f472a8c53151238e45a48aa7193e14e476585071a360f0c0b481d31e3138e67628a5716462bcc5e48e390c92277c5544e85801238cc68d8b49082e314c63d8a89161e31dc7658e850a722a8464f4eb394fe2a1e5ab8be9084a2a1a64fc97d04ce327c6464e559d8a295c5918af3082e362c71c864913be2aa259dcbb9071e3b145798b45164e2cec5bb8b4517720e3c4be87b7151229740ec8a7f16ca395462f8eb317720e3c5d08b71103a3dda759c48b11da2e845b88eb3175e2d0c5fc4eb39d660f0c0e98d3096773b7c52b87d31c6a38cc71c8e3717ca30045118d1b16762bf467e8a03141d2aa65118d1b141f2aa45074b3b980231ea5a1c5391887310c6464ba192fa04f45448ba11d66314c63b4b7797720e3c5a2897d0f6e26fc4e28bab1dbe2ddc4e28edf03b22d0c59d8425145e2d5c5538d5c96ef2f3c72a8e8314e139560ec848b1caa039c5bb8e149cab3b140ec875b0916095c5288b2714462bcc3748e55001219241958b8d15d22db468e8d6d148227cc1828d011ad6074c6874e5589163852680ca0313fa340259dcb0f194a19244948b711ad22a4440e8fa11eee2cea517c97d145e3a5c56f8337151227341f689a715b22b5c3ad8b7d191a395460e4b45968a2ee41c78be912fa0cdc5a382e70ede109c1128bcf150e3b146068a6f15c6393c4e28a2f1dbe3a5c5288d571ee227344d38ac304ae122c6128eb7169e0cac53a8b5519653dc63b78b47154e35726abc97d066e2fa45438c0d14de2b8c6ab8f7112fa0cdc09e81cf15ae33644d88e2a9ee329bc4be833715123abc1b78bc7183a0cbc5538b7d1ee2273463e4e4f979e2ee41c78b4717d22a1c6068a6f18322eac53f8c311c9e2d844ec8a5716462b8c5a38be9150e30344be8337151236f45a78d0715862ae456c8ad715a62df460e8bc700163abc7b88b491e0638d24eccbb9071e2fa45438c0d14de0dbc5dc838f17d22a1c6068a6f18322eac6188b6112fa145472782b315c60cdc6838a751572276449c8bb9071e29bc571897d04ce1bb41978c07168221cc6f98677182629b429a8f4d197935765f48a87181a0cbc7b84d5795a600844d34dbd94ae2c8c3ad85c51c6e36f458d8e049c9f25f419b8edf138a3a5c5f48a87181a2f845378ba716c12a1e5538a86950325f46068a7f145e29ba577caef15da2a026c5cb23082e2f226bbca57039a38d470084171aed3ef66468c3c96c7124424d8caa9dbf2fa476a8c0d14fe3b7c60c4ec596c63b125bacbbf17720e3c4be80d3168e0af40928bc1179e0cbc3be88989ef72fc44678f7a97e325f41c78bb9177e2fac5f48bf116ea3ef46c58c5f1c9e355c6ae8d59171a37c45d88c3d18b22e945bf8005097e2edc6b48c63182a2c5c5298b1d1e3a34742a1862b1d8a2bcc65a8d4d1ada284c7438c29144a01ac6384c6397d6362c62f82571ab22e345f58d8b18be393c6ab8d1d14a23b126f8ce4f162237c40028c0118f537c67278b1117d6362c62f8d59171a355c5f48df1182a318c6738b1f1d8937c67278b111be2356672780090cb631645888c7a98b331646ae8beb1b16317c7278d571f7a25f41c78bb9177e2f2c5f88b75187a31545bf8a731626356461d8df5168e36540928ca309fe0f1c5278f7498b3393c7de8c591f1a2d746f8800918f53e365f48c151f1a2d726f8cbeb1b16317c7278b1d14a6355c5ba8b8d1b9a34745ed87131d8a39146f88b1b000a38d40358c3a9497292c6734b5d9f7a25f41c78bb917622d9a7c6cbeb1b16317c7278fbd18b2355c6128a511d8935767de8d5d12fa0e3c5dc8bbf187a2dd47c68fca9abb393c5888c7b1c9e2c445f58d8b18be288c6ab8b75001219244948b8d1ad22a4c61d8d5d14a62c7478e8d1d0a861714762862b0e262bcc7028de316b935767278b1112522a4c0048b8d17d6362c62f8d5717d230546318ce7163e3b125aec06b1851318e5f58d8b18be393c6ab8a671d8a294468e4c3b97d6362c62f8e4f1aae339458f8ec49c9f393c61d8be71f9530ee5ba849317d62fa461d8c6316ba2b7c4dd8bcb1aba393c5f5897d071e2ee45df853917f22fc45e38c1d16d23d5a6aecdf50bc624246ae8b3f1bd9393e727813709262fa46298c3a9eaf29cc72788f716ea253c5f58d8b18be25f41c786e91eae31b2727cbeb12fa0e3c5dc8bbf0a722fe45f88e4f1af6363c6c08b749b1f2df45e38c1c9b032a7c4a784b91b0135ee6bd8beb16ea393c7de897d071e2ee45df8bf1187a3e345bf4d7b9af6124c5f48c3b16ea314c40f8d8f1b4e12ac56b894f127624e47398981097231ac69e83e515622a8c5ad8ceb12fe361a6bdc49317d230ec5ba8c6316ba314c40f8aab15ba2b5c6bd8adf127625f41c789391ce635f46518ab712d6361c5518d891f86332255bc9df13ba3ef44be838f17722adc6b58e870c922e9463d8bb09afb2fac5ba8e4f17e229cc5f38f8d16fd35ee6bd8d7d16f52ade5f58bcb16ea124c5f48c3b18c62d744dd81cf156e2e8c5938d8b18be29447278f491bea305457780e715ca30e461286491482359c5b68cff1a0a08945154ae596ea2fac7de897d071e2ee45df8bf1187a3e345bf4e4f9c9e2dd44a78ae516ea) (q (ReplayFast.packedGroup 6 0x34544fa8b7f13d2279c4f58ad51902387c5cd8b4f161208c46858a8d15ea2be457b8e3f1b4229a44518a6718f235c42a58cbf143a039c7e34da193c237444fa8da11ba632845318a6504fe01ec6ec8cbf1f8e18ac63c8d35079232c275cca6b1f963c8c6408b9a941f29ac5074a0394d6278478389f90e462f9c5018a6b1f96283c4f08fcb0012311c75c869b14162dfa501c9e31f96280c0048649125230046238c99185e34545bf89e913ce2b546408e1f17362d3c58482311a162a3457c8af71c7e1a841d385af1ae632d44518d34940729ac5f38fcb1e4632045cd4a0f9e4632045cd4f0793c2338c7838c6d141e251c59f8cce941f2f9c7e58a6b19c627845f88f0718da283c5f38a0318aa32045cd83010bfe326c79180090c9208c44948c991f2e26844a38b79174a28bc57c8b0f1d422aac6ae8b4f167e2e046618ea50d821cc44c88aa31e1a353c69d898f166e32d45d18b03057a2aa24d0c9e117e229ac5c68947133a26844ac8a3b1a76228c5248729157239945378a3318bd35765358a30945f338c4f08c4b0d3e3a92501c9e118da0ea420d8ea516f22e92507c9e119c62f9c5bf8f0718da2de45d28caf128e2cfc6674b4399c6253434f877d199d2e865548df4954327845898c771cd12aa65378bca95c726f460b8c0515c63962726c9e112c2258c7264f19972216d41b78a7493cb2fc44a388b915462792765cbf11de237e26fecf7d17e139067208c189ce33d8c7384d77948629145208f1b1aee01ac68c4e4197d22d8272fc00902d2385a6fdc97d1bf53e164f08bf11f0a2dfc72f8c6c97230cdc5f84f638f6e2fc2618c87717e13af62c88bf0937b099c5f84a3f8dda2fc24bec40117e128560698bf09b5f233c5f84ef78bea2fc2535c13d17e139ae1008bf099c719ec5f84b05980232925e9c3a713f631ec5e98b050c912f4e52d89fb074e2f4a704cb1118f52fae5388bcb19561edc5f54b97959e2e5a4e9c9d31c113e6e4c8867b199e34346a287311a9e1df47cd4caf93c2135c2d68ea49f132a9c4a38f889cc72c3c7318caf08ea3a1a64fcb0f18f52cd66178c711d0d24ee5c48bb107523dea7dac9e115562fc433d8f6d183a26444a68b6918da3ed46a787311a193e4634d8b5f17e221dc20084751f222bb41e18ca90012311c68a8953143e309c4948a9118e21fbc59f8b47165224ec49c8b4b180225ac5968b351782327c5d28b7917ce29cc6718e6b195224a45488c71184e0f0c0048c470fde2f0434d8b5f17e221dc68a8a1f14362cfc5a384751f222ca46e98dcb180225ac5968b351eba29ac4b089bf13823bdc76a837d1162113c65f8daf16a60ed2535c169078629fc1ae8edf14d605a451185c7142a0e3c4be8bab1d522bcc6068e971832294462680090c920cac6008c47171a0c044f489ef1d7228043748d0f17821f7c68e8b4f147e127c4ab89bd071e25f419b8ac3161e3af45b085df18622f0c56f89090c5a269a4decd6f137a0e3c4be83370bbe30c45e189091ec526f65318b611eba3af2735cf5d1772328c7448df91cd63d4453f4c9f93c22f045f88877140a399c7b68c1d16d2327c7ae8a7f137a0d745c84ce399c6390464f8dfd06f9327e671897319b538e65e089091eba29fa552ca731772328c7448df915c62a92544ca5704fe2f2272ac1470119368e18285611b453a1616f8f8a9a0f00145db8b589a27344c1d74a87936a1fcc1d74cff97e2233c60c8a6f17662d82689c5170d4928464ab8f1b14fd2fa652e8b649da32fc43db8ed09dab3b545f44eeb9dd62fa25fbcbf717d1396672c8be89cb7396c5f44edd80fe3b72719cb1d14b6105c7194c7397e2233c72b8c7299df2fc433d89e1183a308c5b48cef16f925ee5e08c949c4725ec7114a5f96260494672497b92f6386a677cf1118d933a61d38f8a9e0b251c3848f0499e32bac34d8cf09d4317fc1188ea11e4527b634d8aeb13ee31ec0048929188e2a444f68d149c0b3814040821f19d138166998c0b1c0a16bc7194c9797e2233c64b4bf397562f846188bf316c13af609e8c53066e214475e8cef16fa2a3c52f4e1d97e204f470e4f13974a2fc409e8bf91e253c365f8813d15ae3872759cbf1119e2b444478d45139a388a5c8c9e1183a399c5f88ec51756255c5e58a71163e127c60c8a5116c2095c68e850d101a35947018a93166e27c45be8e5f18da282c7e58ec5163e127c7338bab14a2095c68e880d15260ad42868c1d1aca380c4f88b7d18022e446188eb3153e2fc44678b3b1d4a325c61e8eef19193ace3748bc096772a7c05d807f129a351268dcb0d020a339a505cbf1027a282a4f8cc83024a2c6a677c2b3066e17d40178acd190a2acc6774c4391da25f43db8c4293e727cc4f88d6c9a5b196c6e68b8d097e3b1458f8a51093e347465a82571dbe304458d4b4597720e3c5a28b7712ae28f65888ec5163e288c5798c7b0c9224a45b88a9318fe339414c87f5147a302476f89fd1e36277413f8d1b1a59255e4ab8be89d33122c70a4d1b9a3605a419583c31d312dde5dc838f1d8a2d145bb8b3b1d6629745918a5704fe2f2471b8e350c92195c339850d17ca33ec1bd8bb9071e3b144be83371e1a385463d89fb13ee28445618d130e2634745a78a4119fe2f3c5718a8717c22d842128d069d672cec5bb8b4517720e3c76f8a7f03b2) (ReplayFast.packedGroup 6 0x320c7624ee597822d4c7728be71a9e189c5a189471d923abc4f08f99178d353e5e08ee50c4e3c645a98be716162d0c4a38ec913a62dd44e98d4f163e3b126a7ca2317823b941ae849b1c822eac3138f1916a62f9c58589471d922d0c4f089d31c122d1c63d864912522a4c6a78a5718f600247628a431969353e76a8d1b1d8a2bcc6048f9918ee2f1c5ce8bf915de266429c4b75969e288c4f08ec515e62c7c7cc8c77178e39a45fc8ca50a7219245df8b751f123a845e78aed18113b965e0862711da23646554e099dca382278cc947106e333a4e9cbc112ae274c59f89571782251c7648f1910a224246a78e4116fe2eaa78ccf191781274e74b86271dd623b42fe8caa96ff2efc4a38f5b14da0be4644cc8d0972322278cc95706de16d478c89af16fd343617c8a6c96172d0c4a38ec916162c245878d0d1cd22a3c6408c76961727847578c8b175e39a45858f129a9f14e45fc8b4313c2314c5e34d0d975e2c3c5a18e689d931c247644991954634ec4c88aab176219347c483a91f3635146868c9106961cc44e98d4e9b93255c51accff00422fa2522ceaf1d622a3a783c53917f22f1a765cecb1e0d290e5218a4514822bcc51a8a23162231ec004864912520cac6008dc91b9e36ec6e08a9319ce339438b8d77162229045228c7b12522a4c6728ce71446290c4ef8af30c9227cc0928fc715e22bcc5758e8f181204146b94af19ad6309c5348d730b5e3c6a6bbcd771ae6346c604852d1f8e2bc468c8a0513f627fc6b682cd0ef22b9c5138da294d729ac5cb4f9b9f362fc27c4cf8917e13a067408bf0954b3c1c5f88aed1cce21dc1338aa5071e2f046fc8bc11ab63d7453f4df99bf22f3c15c8e3919b52f165f88591151e0f945fc8539177e2ee45a2838f17862eac4ca89971cde06ec4938bc4942b285472a4d1392fa344a543c97d150d2cee59d8bf09b5f36bc7114c3198623b3a75acdaf1d6929ce5398ca301ea1e0c4bd4ca399460e3c5e18905178134866908bf09dbb3b745f84f639ec62d8a5c8cb91142a31926edcf631bb52fce7b18bf29d6336bc7584c95992a29ca787cf0f17e127864f08ea4946329ac5184bb39b5e2eca769cdaf1da53b9e7738bf09f8b26f47e24ef9937a3be27dfcf631f7d3df67be8bf09bab36bc6ea4ba797222e9a7d6ca151f593a0e7b18e829ddb3bb45f84a0994d62822792cf2517e132466718c909e173c2c5f84c2b94d630aa774cf631dd13da66d78f689a2f278468b4f4f9e9e2fc2640ca6b190138be5358e2e9e7729ac79d4e6b9cd63ee2763cec717e13ea66718fa89e23338c7884f5b99c63d6a7a9cce31ea5257e4af8bf09f3329ac7cc4f299b5e3ca27a1ca6b1e8528fe51f8f3c9e6b3cd45f84f5192fa3d427a2ca6b1e893bbe7778bf09de33bc45f84f379ec63cda764cce31d91367e6ad8bf09df73bec5f84d2994d6320269dcd3b17e1342e7408bf09a8b35145f84bdf97be29ca75ecca314e5394e4de8993132e2d1c0928e5294fb36bc53e4c9d9b5e327277bcdf91e0d308e4f08c229aa7354c5f84c5394d6314a5eacbd517e1321677b8c8497f72fec5394c1d93c230725cec9e1173939a64f08e689d2b39ac74a4c419cd63102653c9bd194d32264be8c889cff25f473f4d4f9a9e2fc2744ce891e0d3a2e7838e8b17e1312e6718c4a9703338c5c049a79722269a63acb9118e929ee6d78a7a98c33d8c6304c6f92fa31ba60bc9bd182d348e75e8d229c5329ac7144e219b5e3882686cce31a1934267358d089c3736bc70d4b2f92fa088a4eec97d0d492d6e77b8b5a94eb2e4453a4ce19cd6338266ecc3119b93cfe6188cda99b32e4466c4b7f942a0232507ca151131278e50a8228967b28fc59e4cd79ec6335a66acf6319a9333e6718cce935725f41d74e1f942a1542602ca150d5d32ae7b18caa99973d8c6654b9f9ec62e7a661cce319852e0e6718b82933326f45df8bcf194e2a9c1978a7f139a305a65cc8d90a6a1c9c7b18a3f173e26cc53f8995133232e275dcbf1167e1ba463689471d75295e52b8ec49e832fc44dd8aab1e8134de12b8d3693af3d8c66a89d7173d2aee4de8abb1572301262acc3d1f9529ce5398f0697cf395c38c8c5e9e0f3c1c5f38c551c3d39067208bca9c3f2f9c7e58a6b1c3e26ac70e4fc98d3630bc5758fc9001d38465dc8a6d071e07f45e04c55959e3f2a7b5cdaf1ed53c1e4f08a6b1e0e2f9c62a8e1113c627847e58a0f0d36282c5bf4a0f93c229ac7e58a0f125232645b8832b0a4a05a43918f3f1f96281434d8b0f13be27745f8813d18f619244948c99152235ac7b08c8117353cfe5bf8c811e7e2e6c59783731612342c6948d9f0f0e34c24f1c9e313ee3f2c5018a6b13c23f2c4fb8a230d3627a44f38c8116fe2e6c56a8b0904623c8c64d8e1f001219244948c01169e2e3464c8a8d15ea399469a8a511bb218ac68e4a039e4232045cd4e1194d631545f38fcb1c222f9c5018f071f96283c4948c990012375c6e58b7102d21c8c18083731612342c6988a691ca2286c065854b149a24f2728c9e10602280c1b98b0902d22f9c7838fcb141e24a464c8a8d15ee39445058b7e9c2332045cd4fa38d363e8a732c8a31cc92936526885d1c21280e53589e11406288c783872317ce278c4fb8fcb1d7200243248929065630046238dcb1ba232846e98c99185e)))) (q (q (ReplayFast.packedGroup 6 0xf9466c8ab31a1a32945048bc717f214e45df8dcd155e255c5bb8abe9a1b32340178b5b02ea354c29a8d0c955f2c647628a5115e62abc51189e5163e33a46128edf196a35946048e0317923a144138b1a99d33b1458f89e514a22bcc5118c8d184a2c5c76f850d171a33a44f98c091cbe27f46954cb58efe12fc6728ce70e2e2ff2742ce851c05373658c8ec5194a28245e38bf90a72373458c8ca514122f1c5fc8539177e2ddc65a8ca514122f1c5fc8539177e2ddc55f4cb5991a0be45368b3f1f5937364ab8b91156a2c5c6464ab59d8a2c7c58c89e514a22ad4612800918023b7c6e68cb51c0238245ca8e3497230ad46008ab4957f12e41b78eef157e2e425bbcb771771380652883ab1c01282627f8a309633329474b8b191586282474b898b16322c444ab8b09175623645fc8a8f0a720f945df8bb916ee2e9a504ca09178d2dde00e85b517862ddc5e04ba794ea2e9c3178e40963331ec58c8c611c5e32947628a59191a3c1a58cc64914462c646b58e9713162eac6308f37178238bc46c8ca5178e2fe429c8e83191935ae7628af313e6277c6b54e8396e220743248ec51b1623b476f8a7f089626cc7418f771996255c5a3866513312c660048dcd0c92262c74b8bab18c23cdc5e08e2f194a2f1c5fc8539191a27ec3828f8f17a635fc58c8a43150131864c58bab1d2e236435c894f09722f6c630498b9316264c5888957161e2c244df89c11c8232947178c77178a2f1a4c9c98b13263a5c62e8ca51c5e3d8c46c82fd128e330c24c8b9f131e3b147c48c7b0012258c4b08997132a2ee45e78d23168a2c9c72d8bc31486285465a835716e93d8e5df853917f22f1a62ecc6d1c9a38bc63b498b931639347178c769317264c4e98c6c93273a5c4c98e711d2d264e4c9898b18ba236465288ed1ec62cfc5cf4f638c922eac79b8bc116ae263c4d98a1114fe105c3e98ef7191a2f3c29c832f17f22f545e34f3791b2124479b89b31c8214547b14f379e6e33541ae8e409317255c5f9cbab11b23a0c7208bf31bb62e9c2b182b313160d8463a8d3a932726544cb8993147a255c4be8bf90a722efc67a8d23178125f66528c53178d348e5dc8b451786007405981471a4533d62488cf4947b329451e8ec5191a27e45df897d12522a4c00488d91446310c6058723092e3e8c5418b1f17722c442488ca7168e224c1838c7f1cde2f0c14c8baf18ee30ac5474ca7977228546538bc3179e29dc0378ed50b5235fa541c2cd178128f629c8bf91c5e2f1a4becb1118f533d62da8eeb1e7d310e52c8c4298c326d46308cd51c8225f467a4ca5994a307451e8ef116fa253c5b48b3f15062c3c4f68f911d0d2a0e6368dfd17022782652cb3f147a0dbc60e8ef116fa2c3c25c8ca512522a446fe8a0f15062d1c7d04e1f86de16d46cf8e1f1c8226bc4288a74947b307451e8a9f191528f65be8b0f147a3a1c0b48e170c923db4551894d1b86255c733836f1a4230745b48f13153e24fc5518b7d1506278458789ed18da2cfc5c04f13983a2da47338a231d523c4c5be8b0f18f619244948a9118322d1c21285b51cc63a847d08bc10d3628047438f6d18da383c613894d1eb6046c5ef4c19983a3c4c5be8b0f18f619247338ea914a22aac5b48c1914fe2b7456f8b3f170a24244e58ebb17812e165c28bf09a433a5c7418bf314fe348452b8c189917370c4ab8c8b1e263a5a51ecdc312ae25a44f08cdd12d2278460e8b6916fa31ec4f6892918da2a444a38b831f12274c7d08f5b1d2e07945ef8bcf05f23bda66eca9f1c8b2b641d88c409b8730745b48b111b8639146e1896913c228147338b11165a322c6778e9718f6192459f86e90a4a17cc5e08ef7112603a4536827d186233745a489cd1e3a29fa722cb7d18f627b44948c6d1522274c15e8fa09b872c4460e8e871eda25345518d3b166e19347628b1f1b862df46458e9713ca29447224dc39d8a2c7c5578b1102d2385c4948a931b862d5c60e8b691f22309c63689d3057a28f42258ea1134530667338ea9181a306452e8b2316c20acc53a885117822a246088d8b1dc93c4e60e8b6915b20ec46708c41195e2784636807f0dd22f02645cef1153e399c5d588d91916399c5888bab1e2626cc4768b3f173d3c4e53f8e4114ae0e247b18bc118f619246088f1b04fe105c7724c8b92ae0ec45d38e831c813b967b68ef7129a2f3c1978d3a93cb127c76249d39782274c4f28ee5161a2c446458b431e253b967728ec49e273c4c6718f049e273c4c4f04ee593a63b9474b8fa913ca29544a38b1f093e2c5c15a850d101a380c6e08a93166e01bc6738ce51dda1c5c5b38d19160a2ec47c48bce962f127c52a8d1d093e2c7c5798a550c56095c76f8b171c0934ce58b8d33043e38da4f2cbc108fa251c3be8cce9d93258c7644f199cce2784764cc0d1cae3b4a7d4cb3f1f52323429c8bf9175e3b9474b89d31782251c7648b431e3227847348ba516f227944a3847d199d279661e8b0513e23b127d4cbc11f522f044248f19128e3b245ed89e51dca3a5c4e98b0b1f32320458289f11d8932067348baf18ee2fe4640853919863d4c5478bbf0d821cc45368ab51c3a38a42c180091e6a2d3c5c6898f1a393e665e0884913ca251c76489e11d5e2f1c66186c11c3a2ae477749f1800a073458f849f14a227c47004d4f824a) (q (ReplayFast.packedGroup 6 0x399c7788bab1d663f2c61e82cd19192aae6368aab1f1232bc61e8ec5179e32446468a7113ca30ca677ce6718aa2ee41c78bab1d923acc60e8b69169a274c6368cef1c3e30f464685f31e6d387e7e58c1d1d92282c5be4ce1953e3384620807f13c133be7648c1d1de22df268ac7231a293b267648e6718aa2ee41c78bab183a2da425c8cef18da387c62a8bb9071e3b2460e8b6919de31b47628e671756320c7388ec8990729c46418125179e2a9c7634e1f9552387c5e086e917722fcc1c74e1f878e387a641cc830cb600146238bb7166933be764894f1bfa08dc5c089e09d9330745b48ec918da33bc4a38c8d1c5e3f2c61e8f7d167e333a764ce6718aa2ee41c78bab1d922d345968e87154607946388a9502c6287c3748b3f1c2229c433488d9173e26cc5ee4aa398aa3b245968f6d154625345e7832f1a752f766088a7e965b2ca4391869b165a399c5dc838f175630746178bdd146e003c5a4827f179e2a4453f8aa7065e305c5a3842519e22c4c5544ec998aa33bc6468bb9071e2f047648e6718aa2ee41c78cef1e6e2f0434d8c8d1756281423a8f6d14f62a8c4a6832f1a7529ee5e78a7b15da2c4c6838d4e94f72aa453d8c3d1e763f2a764cc231d0e3b247e48c3d1f9634a45cd4cef99de3152753cb3f0ef23a9c6614cef977233bc7338bb9071e30745b48f8512d227844fd8aeb1cce2ee41c78bab183a2da43828e3f125630bc63689471eb62e0c53682f914e13e1679b89d30be631b2677cf6d129a33bc7c28f5b0ef229b27c2cc1d16d20b346364cef9cce0e3c60e8b691e6e274c2f98c6c95573bc454f8b2d155630745b48c6d19de3e144a38f11195e3e246488a050c9a27846a28f9b1f6a381c0d74a3f97820e3c59f86230be62fec53886690a6a236451f8beb173e272c7204eb3983a2df47598c9718453df61d4841b13c131565df853918aa28147b6894d15463df47558a6b168e3c947178b67176234ec7518a051eda2a8c60e821d1d2a3dec4c88b7c9d472f046fa838f177e14e47598ea317123ac45e58a35024a0cbc75e49919d462e2251aca3515513c9660e8b6918da38bc5b38bb11e4a31545028f6d129a2642535cc55140a3db44a68c1d16d229ac7be8c55177e30745ed89d116fa25ac61e8a0b1f9529ae6368dfd132238bc5b34eab98aa3df45028f6d177e14e460e8b691d5630f45358b6712762efc62a8a051eda253464e8f7d1cd63aac61e8a6b16ce30745b48ea3132231b249dc93b059a31b2755ce2f1f9539ae64e8c55177e30745be896b187a282c7e5496b983a2df45028f6d12d639ac75583671e51327662a8a051bfa3db2792cc55140a3c947b64f7d98aa28147b68f7d1ded3ace60e8b7d140a3db4551894d12d62b447558eb3193a390262acc2318aa30745b48c6d128e2cfc5c04fbf8042390262acc551f7e31547438c2f001e2a4c548892b1ad219446ce8bad13be311c7e48e31165a2ca460e8bdd0e461a6c5758b1517b6256c5898b5919e227bc09282bd1c16297458e8e1317ea35bc7308a190a96291c525495b97b631547438c2f03562cb45948c1d17ba2d2432887230d3627dc58a8c2312b62efc7a886e91e320e3c5d18bbf18463a1c62a869b0e462cb45948c1d17ba2f6c7a886e91f9214e456b8c5316ce2ec45c48daf17663da40108d9e97472aa46fa8ba3129e26e41a18b3f13552e8e5d18af314a228842928bfb015213c413e8815167a2ce416b8a751b453efe77b8fbf1d0e30bc3288b2d165230745ee83a711161c145a48e6714c6271c2f98f37071e3af41978aa715c6109426d8ba09f7f3a1c58a89f7185e24ac0d58fc915d62c4c7df8a1918122c7c4cf8e609f7f3a1c58a8fbf133e398279bcbab1d2e3cdc5e04fbf95e629645104d9f9c8237d278cc95717823c6461e8c531f953d464a78b491cce3d446cf8fbf150e3b441c780e71d11367e4a78b491cce29c462f8bab071e367c073827f1d122d944dd8d129ea3253c7338f511cce3efc1c789b5169224e45978aa91e1e376c7204b2f965e2f5c16084571bca3bac7338fbf071e26d4073827f1d7a3a245538fc517ee376c4e14eeb9bea15747758cd7134a3352597c9b5129e2cbc4ee855d1d1228dc6fa4f5194e2317c5d5838f1b3e039c13f8ebd1d122d9459f8f509b3f317c5378a711bea367c77c807b1d79376e5d98ddb187a028c7e54fbf96922eac4ab8f0f14fe390413f856307123efc5e04ed18fe63b44774830d1dd62e8253ac8dd19292fce733895717e63a5a6cfca7118be37d45378d9f16c931566118c1d16fa31545b38c971761315660e8a0b16f92b5e56b8ad318a92b361b78acd07ca00bc53a8cd913922acc6428e40941328244ce8ec4941332945048bc71b9a2ae47778b1916ee2b0c5fc8539177e32347d68c8d16323b145578b91162d3eb64ab82f914da2cfc7d64b7795862fe429c8bbf16322d1c5bb899d1d892dde7628af314a22ddc4ab89e5163e2abc6728b91156a2a4c68e8c8d1a6e18ac6994dcd994a28245e38bf90a722efc6e68b1112ae2ddc6528a09178e2fe429c8abf191a37345848a8f1622255c5df8b1906de0f940178cd915662d6c0ba8d530a6a0be45364abf994a28245e38dcd1622255c5fc8539177e2ddc55f4dcd9b9a26747624dcd994a28245e38bf90a722efc58c8dcd151e2abc4ab836f16ee) (ReplayFast.packedGroup 6 0x32344e985f318d92e767268961173a0b346368f0b1f1239bc5e781e515de39b252cca051d8a29447178bc717f214e46468a5914123abc2868c0d1e8a29744e28cff16ae3cdc5028c0d141229447178bc71d5e3d1452e8cff17f214e4646850d1e3a105c5d24f379e6e105c5084f45940a30347178bc717f214e46468a091d5e29fc7a28ccb1d2e2f045d28e5712ae2b4c56f4f459d5e332c3ad8e9694a33b145048a511d5e2fe429c8c8d1e8a31dc5618dc9141229447578f4518ee2fe429c8c8d1d8a297458b89c514ba2b0c5048a511d5e3d1463b8bf90a7232345df8b5317ce2f0455c8b6117c239341668c6d128e3a9a58bce97162e33fc6068e4d0eb6274c2f98c6c9b9337245fc8539191a2efc4d3875b1d2e23b465c877914d9269e7268bf90a7232345048eaf1782274c5f385f318d937266068a7f19963a5c3ad8b171782255c6e48adf8b6a2b7c4d34ccb91b223b46654ab98f1229f2561ca0914a23abc7a28c771d8a2fe429c8c8d15862ae45698ac715a2255c5478b171d2e2f9c46c88ed178232ac4768ec5163e2fe429c8c8d14b22efc15e8a411b163b7c65c81050c3229b463f87a510122a4c69c4a41857a3b1458f8a59097e31fc67281050532290476f84171c6638dc6df8d7f179e254c1978d3a995739bc5d58ccb1c821e2459f8caa999706fc4d98cca94a328147178bc6974b2e945028ec514a228245bc89e5187a281458f8bc10a1a20347018dc115262cdc7178bc71d5e2fe47b48539151e2efc6468b0d1a3601bc6728ce71ae62f3c5a38717138a3c6c68c8b491ca62aec7b58baa987b2c5c6468539187a2fe45e38f45959e3d127b5cf6b01fe39025f3ce9717ce2364476849119552e965d28a05940a30745b48c5518da2d0c4f08947189531565028b4d18aa2df4587869b167e3a1c64f8c2f16f93a1e7438f6d08622d7c4b88c2713da3e8c5b98c2115da2d2c50f8c01168e2a947c8838f1d15327e5be8c5503562dc464f49ed82d23152502cb7d18aa28140d58b71193d281650289ed17820e3c4fb8df514e22df434d8c55161e27e461785f3167e3a1c7b68971184e2dcc6108d1515da2d2c6008b47143e3a2455289b9155227c458149f9940a31545be869b185e345474389f91b2e3bdc5e08bba93db2df434d8c55161e27b46cb8e86940b30745b48c6d140a308c4a38b3f170128165028f6d1bfa2df462a8c27128e27dc6528f5b071e2fec5dc811b1dee37d417c8a7096fb30745b48b7d19ba3db44a68caf183a2df44fb8cef1d9229c2657cc6d195e2cfc6674cef93ee31546778cdd1d0e3db44a68c1d16fa2a7c7338bab071e2ee4594807f1dba2cec6a28f4f1dee2d2475e8169189a19242f98c5f14de2d945908f8a9653399c5d5838f17722ca46fa4cef93ee33bc5388ecb183a2df456c808719c13b2e60e8b7d0be61ba45e08bbb1d9533be60e8b7d15b233bc57b8df499df399c5d5838f17722ca65948c1d16fa33bc7654cdd983a2df45b48cdd12d2278460e8f1116f93376636896913c233744fb8c7b13ee3154588895714de0e3c62f8bb90be63b2a63dcec914e2317c7338bab071e2ee462a8c7b0c922a7c7658f8f059a2f4c75e8df516ca1c541978749182d3b2662a85f31d962ee4652838e93ef30745b489f718da3b244b48b8313c13b267438c1d16d227dc63689471d920e3c62a8ca9183a2da44fb8c6d195e3242654cb7d161e11d46548c2712522a447c48f5b05fa3af45fd8aed055e33e464a8b4711b22852744cbb91dee3af47448e7e93ef27dc7b6894d1d0e307477d8b7d153e3154764838f17722efc29c8ecb1e8627e469d8b67166e0cbc75e8f211de20e3c5dc8bbf0a7229a4791838f17722efc29c8ef114d2279c4fc8c5502d22a7c39180090c9224a41958dc71ba23264687862314522e244f389e918aa05a45848f7919352e265c48d090b522dba684cd730bbe32541ab8d089e43345479081ab17122dc45658f2395ee31541c78bb9177e14e45b98f2316222e2456683b115520b346fa4acd859a37d45668aa895ef224c6704d09924e3422534c9e713d227e462a81690e462b0c5658b73171224a41958c9b1932343c7bccf7914d22bdc75685a9164a296c7c38b2514b635fc7d74f879afe09c43fe8f8693ef307477d8b7d153e3b241c78bb912d227844fb89e913ce3b2c7a18b671c8a310462a838f17722efc29c8acb1712326c561896913c231ec5e986491ae63e3c4e38105012e0b3475e8e59155232545398b3f065e2aec4e68df5082630c2620c96913c22a7c6208893059a28fc6fa49f793ee315468a81ab188e2dc461a89f71446345261acc3515fa31ea511c1ab16e224ac4fb8c55144631ec70a8e9915f6125c6b98a6514413bee62a8b0f13da1a6c764838f177231547438f6d16be32a44b88ef700122bb44da8c471d7a3a244b98efa9d93329462a4cef983a2da41668c6c92e72cfc4a789ab1a2a25cc4fb8f6c98ab31545dc838f19de2f047338bab1d923acc60e8b7d16d23bc479d8c1d1d922df47788c5517720e3c6778bc11cce2eac7598b691556257c63682cd1f7a30747648b7d14163f2a79dcaa915b23cec4af8c6d1f9630f41668c8c92bf2a7c657895e955731545dc838f19de2f047338c1d1d922df47788bab1d662da45618aab183a3b245be8ad518aa2ee41c78cef1782))) (q (ReplayFast.packedGroup 4 0x3b7c7548b1f168e14344cc8e03166e01bc4a789aa968f255c4da8e9713ca29445f182571a3926667178bf90a722efc5e78957138a3b7c4da8e9713ca2ee44068a9313322d1c0b88c450fea2f0a4ccce2f17f214e44e2899897832f044da8e970eb626d474b8ef112ae279453f899f181a2fa45288be31c5e2fe429c8bbf1a5a3a0458e866518221f4c6728c450ce61dfc71b8afd161a2ff45f28cfd047e33ea740ce81179d255e5d58e2f14123abc4ab8fbf14a2255c7178a091d5e2b6c5698eb5021a3d02569cbab12ae38bc5048eaf15a629f47204fbf82ee3efa778ca511de2253c25c8dfb17aa31dc7378ec5136a3a5c7178bf90a72322452a896312c22efc7298d0b14a212e47178bf90a7232244da8e971b561d6c5e04e5392ae2c7c7298c0300de3a045e74d0b94a23bc44a784b91bf62f5463b8e6f1d8a26d474b8e2f17f214e46448a5512c625845048eaf177e342c5078bcf168e2c9c0378c05164e2d3c1b78ebf12ae196c52f4c05980a14d45368c0312ae10a43bc8bc0980727945508c02936b38bc5048eaf14a223644da86b913ae33540df8e4118de2eaa507ca0f1352278a717ca051c5e2f1a528ca051d8a2824528850d1c5e2db45e38c771d5e2fe429c8bbf191a29645ce8bc117ce28147178c7714b239345e38bf90a72) (q (ReplayFast.packedGroup 3 0x2ee65dc838f167e38bc5048eaf17f214e45df8a511de22eac72b8ee71c822f045e78ef112ae3b9c53f8b1d17822eac7208e57136a3a5c4f28a5117c630347178a091d5e2c845a68eaf0cb6001425f8b8d1ba636945db8bc9169216a403d8a451da6375453e80ff18e634745678e210b0631dc6668d171cd21a6c7b04b2194be2c825e7cbcf10de136c2298abb1e7e276c70d4b219da6375453e80ff159e388463b821d1cd13b9e77889571c5e2fe429c8bbf1cae29447738bcf1642271476f89b51d2e27945048b47101a2a4c68d8a449caf26d474b8ef112ae27945288be3181a38bc5048eaf1cae2f044e289bb139a) (ReplayFast.packedGroup 0 0x28c427f8a0517722efc29c8bf9178d28c65188a0517722efc29c8bf9178d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x10004040000020100040181010000008000040480000002040401800400000120 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10004040000020100040181010000008000040480000002040401800400000120 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
    exact eq.mpr (j17.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun a => (j5.mp) (eq.mp a))
  have b33 : plus l z d 33 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 33 = true ↔ _s 32 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 32 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j10.mp) (eq.mp a))
  have b36 : plus l z d 36 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 36 = true ↔ _s 35 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 35 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j20.mpr trivial)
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
  have b67 : plus l z d 67 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 67 = true ↔ _s 2 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j16.mpr trivial)
  have b80 : plus l z d 80 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ _s 15 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j9.mp) (eq.mp a))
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
    exact Bool.eq_false_iff.mpr (fun a => (j7.mp) (eq.mp a))
  have b100 : plus l z d 100 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 100 = true ↔ _s 35 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 35 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j19.mp) (eq.mp a))
  have b104 : plus l z d 104 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 104 = true ↔ _s 39 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 39 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j15.mpr trivial)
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
  exact peel_all [5,8,34,47,48,58,66,73,103,106,114,135,160,168,175,176,186,200,209,234,242,256] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b4,b17,b23,b24,b29,b33,b36,b51,b53,b57,b67,b80,b84,b87,b88,b93,b100,b104,b117,b121,b128]) rfl
