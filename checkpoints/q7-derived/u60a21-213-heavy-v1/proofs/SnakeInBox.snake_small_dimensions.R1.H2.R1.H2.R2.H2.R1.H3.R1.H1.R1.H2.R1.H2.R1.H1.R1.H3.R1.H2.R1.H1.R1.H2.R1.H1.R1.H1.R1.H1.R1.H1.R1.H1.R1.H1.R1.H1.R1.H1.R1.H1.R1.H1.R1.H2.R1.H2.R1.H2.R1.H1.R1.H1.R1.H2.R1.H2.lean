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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 851768033450251791294591041560)) (leaf 4309253)) (.fork (leaf 453979579121) (leaf 4440565))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 4473257)) (leaf 4325655)) (.fork (leaf 861672762837928402911926845516) (leaf 455858856691)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 53762445)) (leaf 473443525411)) (.fork (leaf 136905775308983) (leaf 476665144109))) (.fork (.fork (leaf 55530505183301) (leaf 4227441)) (.fork (leaf 4210967) (leaf 26))))) (.fork (.fork (.fork (.fork (.fork (leaf 4587997) (leaf 58384737)) (leaf 4522491)) (.fork (leaf 68725718556701) (leaf 4260217))) (.fork (.fork (leaf 57285435) (leaf 43488321625)) (.fork (leaf 48934106505241) (leaf 123709085573325)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 4260113)) (leaf 671)) (.fork (leaf 121509793800269) (leaf 452637237995))) (.fork (.fork (leaf 44535523156041) (leaf 100615582834823)) (.fork (leaf 4506061) (leaf 4489645))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 60, 12, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(incC true 28 56 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 25 9 (by decide)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 827006209981051255601953849414)) (leaf 639)) (.fork (leaf 106115691372719) (leaf 4522489))) (.fork (.fork (leaf 4563499) (leaf 4243821)) (.fork (leaf 841863304062539150880236142612) (leaf 4555259)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 1158785629363652716749034913876)) (leaf 841863303177095435342177665044)) (.fork (leaf 136904298930329) (leaf 99513654517813))) (.fork (.fork (leaf 134702591025205) (leaf 55777923)) (.fork (leaf 1010224360840251973481320841240) (leaf 4440477))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 86322064891931)) (leaf 2431034422976244434814670925645829369170640906)) (.fork (leaf 50601672770) (leaf 53328528777233))) (.fork (.fork (leaf 96214717030447) (leaf 4276563)) (.fork (leaf 35737953558581) (leaf 762606125262424593148619816980)))) (.fork (.fork (.fork (.fork (leaf 4489629) (leaf 53975463)) (leaf 67626341195803)) (.fork (leaf 58399683) (leaf 460154348287))) (.fork (.fork (leaf 130307497500845) (leaf 1188499817268455153417690808416)) (.fork (leaf 98) (leaf 14844950634499))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (leavePort h 12 (sub (by decide)) [14, 15, 9, 5, 29, 45, 78, 79, 73, 69, 93, 109] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(incC true 19 38 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 140204578889967)) (leaf 87420906365063)) (.fork (leaf 105014032031895) (leaf 4243813))) (.fork (.fork (leaf 136903762026649) (leaf 35736342700049)) (.fork (leaf 46734143692805) (leaf 4309323)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 29139004465157)) (leaf 1109271653573455062324326301760)) (.fork (leaf 641) (leaf 440556167885))) (.fork (.fork (leaf 4571561) (leaf 681)) (.fork (leaf 114912724033613) (leaf 4588003))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 4440501)) (leaf 4210999)) (.fork (leaf 1247920940039705221736103870584) (leaf 55417431))) (.fork (.fork (leaf 106115691307167) (leaf 38655893521)) (.fork (leaf 35738356211759) (leaf 85214097530899)))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 85218258296859)) (leaf 455590388467)) (.fork (leaf 69826572574823) (leaf 4538781))) (.fork (.fork (leaf 53565813) (leaf 62129856897103)) (.fork (leaf 132507192058031) (leaf 66524279136309))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56628540203047) (leaf 56875785)) (leaf 120407194820635)) (.fork (leaf 647) (leaf 136904298930389))) (.fork (.fork (leaf 56630687899719) (leaf 96218610196615)) (.fork (leaf 101716973494325) (leaf 92919001391241)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 99517815234611)) (leaf 18144022437905)) (.fork (leaf 58384693) (leaf 58384719))) (.fork (.fork (leaf 70926889525313) (leaf 47245819920)) (.fork (leaf 135805189939383) (leaf 56154801))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 4268551)) (leaf 85214231765019)) (.fork (leaf 4374789) (leaf 812149115899473287231209766920))) (.fork (.fork (leaf 65427854778423) (leaf 452771472107)) (.fork (leaf 132507057627309) (leaf 881482221023039860632889884708)))) (.fork (.fork (.fork (.fork (leaf 475054334761) (leaf 56924943)) (leaf 4522465)) (.fork (leaf 458543538941) (leaf 846815668756404478836625522758))) (.fork (.fork (leaf 4276601) (leaf 4407751)) (.fork (leaf 53332690001951) (leaf 454113813233))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(endC h 38 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [51, 43, 27] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 8 (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 673482905652448238364382052364)) (leaf 70926620958785)) (.fork (leaf 53330676293661) (leaf 134702322065461))) (.fork (.fork (leaf 4506097) (leaf 55433817)) (.fork (leaf 83022322917507) (leaf 66524816023605)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 99509896421429)) (leaf 4596271)) (.fork (leaf 96214716899371) (leaf 54628696190))) (.fork (.fork (leaf 4424185) (leaf 62129722466349)) (.fork (leaf 615) (leaf 688339999733990172990103502854))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 68727732084829)) (leaf 51944013910)) (.fork (leaf 99515801968661) (leaf 4260119))) (.fork (.fork (leaf 4309357) (leaf 827006209390692394298373619726)) (.fork (leaf 458812007165) (leaf 478275953455)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 7129)) (leaf 74225826193411)) (.fork (leaf 4506031) (leaf 123709890863261))) (.fork (.fork (leaf 135805190037703) (leaf 4260185)) (.fork (leaf 4407731) (leaf 53286355050))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(monoC true 15 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 577)) (leaf 4530727)) (.fork (leaf 58203051) (leaf 64328208916533))) (.fork (.fork (leaf 4489723) (leaf 5218911)) (.fork (leaf 4555201) (leaf 135805324288227)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 437468783299)) (leaf 452368769771)) (.fork (leaf 464449839883) (leaf 54893079))) (.fork (.fork (leaf 4407791) (leaf 68725987057741)) (.fork (leaf 96217938911367) (leaf 66526963769429))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 4366867)) (leaf 58383297)) (.fork (leaf 139103322218653) (leaf 4587991))) (.fork (.fork (leaf 106115288719541) (leaf 4325717)) (.fork (leaf 1228113899115955198964373258352) (leaf 140203773255855)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 138003542139035)) (leaf 139104127393965)) (.fork (leaf 70927023611969) (leaf 96216999387271))) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 62128917192721)) (.fork (leaf 124808194449539) (leaf 4440571))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 48933166964805)) (leaf 4555181)) (.fork (leaf 812149115309177476872504115208) (leaf 451160662759))) (.fork (.fork (leaf 4243787) (leaf 57269049)) (.fork (leaf 4424105) (leaf 127008962797667)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 54843921)) (leaf 4456953)) (.fork (leaf 4588017) (leaf 139104933028021))) (.fork (.fork (leaf 4571585) (leaf 475322802985)) (.fork (leaf 66526426767385) (leaf 139103322218709))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 4260209)) (leaf 4358509)) (.fork (leaf 140204578660475) (leaf 41743278143))) (.fork (.fork (leaf 100616656707719) (leaf 56859399)) (.fork (leaf 52883652708) (leaf 95118293082253)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 871577492225609516479219892256)) (leaf 53582199)) (.fork (leaf 931005867408065628105368862776) (leaf 48933972287513))) (.fork (.fork (leaf 67626206978075) (leaf 4227345)) (.fork (leaf 54876693) (leaf 4374835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(monoC true 23 5 (by decide))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 55040553)) (leaf 4260161)) (.fork (leaf 827006209980988204657079271438) (leaf 463107498759))) (.fork (.fork (leaf 42145980485) (leaf 4325657)) (.fork (leaf 1223161534459014884902752075886) (leaf 136904298930391)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 4309321)) (leaf 85218258313243)) (.fork (leaf 52212482138) (leaf 124808731320451))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 103915459813421)) (.fork (leaf 127008023044231) (leaf 443375084243))))) (.fork (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 66528037642313)) (leaf 653)) (.fork (leaf 45636067449) (leaf 54319569))) (.fork (.fork (leaf 4440523) (leaf 139103053717709)) (.fork (leaf 792339658304644129070137081888) (leaf 51133264076869)))) (.fork (.fork (.fork (.fork (leaf 4538837) (leaf 4456849)) (leaf 58384669)) (.fork (leaf 53959077) (leaf 945862961526514563876414799934))) (.fork (.fork (leaf 4243837) (leaf 44025258081)) (.fork (leaf 35736342749201) (leaf 1178586625400023222798062420060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(monoC true 7 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 4292891)) (leaf 66526426865737)) (.fork (leaf 623) (leaf 4227421))) (.fork (.fork (leaf 123710025097375) (leaf 56630151028807)) (.fork (leaf 101716972740661) (leaf 1084492905179650891422031331382)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 57629541)) (leaf 861672762837928402911926845468)) (.fork (leaf 4235779) (leaf 4358527))) (.fork (.fork (leaf 1148880899717676649354309533776) (leaf 66526963769417)) (.fork (leaf 24740152582149) (leaf 139105067032699))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 4342101)) (leaf 4358525)) (.fork (leaf 4440475) (leaf 95119232573485))) (.fork (.fork (leaf 119311441764505) (leaf 440690401997)) (.fork (leaf 70926889525345) (leaf 53331750363153)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 54499815)) (leaf 1143928535577245169356555534414)) (.fork (leaf 4227405) (leaf 69825498701903))) (.fork (.fork (leaf 4440533) (leaf 4243789)) (.fork (leaf 827006209981051255601953816590) (leaf 4522453))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 120, 72, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 4571571)) (leaf 140202833862815)) (.fork (leaf 44535388905489) (leaf 58384765))) (.fork (.fork (leaf 4358521) (leaf 56351433)) (.fork (leaf 4587985) (leaf 4391293)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 62129454243913)) (leaf 4325755)) (.fork (leaf 4374813) (leaf 4407707))) (.fork (.fork (leaf 40132468775) (leaf 140202699579551)) (.fork (leaf 124801482793059) (leaf 4243717))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 1010224360840251973481320742936)) (leaf 62128917192777)) (.fork (leaf 1079557465668652625655670014100) (leaf 822053845287203942044074016780))) (.fork (.fork (leaf 4374809) (leaf 58384727)) (.fork (leaf 68727329169461) (leaf 4506059)))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 4243805)) (leaf 69826438291503)) (.fork (leaf 53332287348809) (leaf 679))) (.fork (.fork (leaf 56548065) (leaf 114912858316945)) (.fork (leaf 4440531) (leaf 4538849))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)) (by decide +kernel)),(endC h 42 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 70927023808609)) (leaf 53331750412361)) (.fork (leaf 4210971) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 4292893) (leaf 4391281)) (.fork (leaf 935920755438411884356153589818) (leaf 29139004497941)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 4374849)) (leaf 55056939)) (.fork (leaf 123709890896077) (leaf 66528440148023))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 96217938927759)) (.fork (leaf 822053845287203943693542785036) (leaf 40266702889))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 121510330736797)) (leaf 822024830477183337389646970892)) (.fork (leaf 58384725) (leaf 4555189))) (.fork (.fork (leaf 62127843418129) (leaf 114912858317003)) (.fork (leaf 1059748007188411278803332268172) (leaf 101717107974297)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 458677773053)) (leaf 31339772813337)) (.fork (leaf 105015642808479) (leaf 4342021))) (.fork (.fork (leaf 921101138278652443468940214356) (leaf 4571545)) (.fork (leaf 464718308107) (leaf 4489713))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 64328745918563)) (leaf 4407743)) (.fork (leaf 4587981) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 55450203) (leaf 96218744414255)) (.fork (leaf 4276533) (leaf 53332555735117)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 51129505521691)) (leaf 53332287332425)) (.fork (leaf 70927023825015) (leaf 4243797))) (.fork (.fork (leaf 136905372803241) (leaf 132505178579089)) (.fork (leaf 58186665) (leaf 35738356146207))))) (.fork (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 135804250415303)) (leaf 55958169)) (.fork (leaf 68727060930605) (leaf 56335047))) (.fork (.fork (leaf 861672762837928402911926779932) (leaf 5021748)) (.fork (leaf 56531679) (leaf 990405230067978467210733617168)))) (.fork (.fork (.fork (.fork (leaf 4424189) (leaf 55531042086981)) (leaf 132505178595473)) (.fork (leaf 655) (leaf 96210421899279))) (.fork (.fork (leaf 130303739125805) (leaf 106115288703145)) (.fork (leaf 139103322218701) (leaf 625))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38, 62, 14, 110] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 58219437)) (leaf 4260193)) (.fork (leaf 4358513) (leaf 466194883345))) (.fork (.fork (leaf 67626072629275) (leaf 41877512257)) (.fork (leaf 56908557) (leaf 68725987057749)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 18144022454287)) (leaf 56892171)) (.fork (leaf 53823291506) (leaf 4473271))) (.fork (.fork (leaf 58384741) (leaf 460288582399)) (.fork (leaf 139103053652125) (leaf 65427989127267))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 65427854876743)) (leaf 454248047345)) (.fork (leaf 137997233119323) (leaf 51272843340))) (.fork (.fork (leaf 56367819) (leaf 472369652513)) (.fork (leaf 871577492225609516479488393248) (leaf 135804653068487)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 1262776220732490710621275799678)) (leaf 34637770743823)) (.fork (leaf 76425118900227) (leaf 53328528793617))) (.fork (.fork (leaf 42682916941) (leaf 80823165411331)) (.fork (leaf 99509627953173) (leaf 55630449))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 8 (by decide)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 123] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025212121) (leaf 34636696870927)) (leaf 4325661)) (.fork (leaf 4276505) (leaf 470624609051))) (.fork (.fork (leaf 4325757) (leaf 54335955)) (.fork (leaf 4473315) (leaf 4260151)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 4292941)) (leaf 123709890928845)) (.fork (leaf 4325697) (leaf 4211027))) (.fork (.fork (leaf 57056031) (leaf 18144022454295)) (.fork (leaf 4407759) (leaf 70926621089889))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 443777786579)) (leaf 96214716899343)) (.fork (leaf 4571549) (leaf 120406925860891))) (.fork (.fork (leaf 94018647187587) (leaf 18144022437911)) (.fork (leaf 4243763) (leaf 47830836387863)))) (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 62129722695761)) (leaf 125909315919971)) (.fork (leaf 132506789388457) (leaf 62127843434569))) (.fork (.fork (leaf 54663675) (leaf 131403384971311)) (.fork (leaf 134705812644067) (leaf 4260199))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 40] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 4571575)) (leaf 4587989)) (.fork (leaf 461496689413) (leaf 139105066262651))) (.fork (.fork (leaf 28039358603267) (leaf 4260225)) (.fork (leaf 130) (leaf 132506252353741)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 836910939368709853920291733522)) (leaf 58384743)) (.fork (leaf 53332555767837) (leaf 4440499))) (.fork (.fork (leaf 55531042021381) (leaf 4235779)) (.fork (leaf 68726792233005) (leaf 35736342749209))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 53332287234073)) (leaf 461765157637)) (.fork (leaf 70926889607261) (leaf 84122371432583))) (.fork (.fork (leaf 48934106603593) (leaf 48185458718)) (.fork (leaf 455456154355) (leaf 1238016210762704572061983604852)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 33538661785629)) (leaf 4456945)) (.fork (leaf 4473335) (leaf 70926084087873))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 133)) (.fork (leaf 1247920940039705215139034103928) (leaf 61029808201775))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(endC h 50 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 1247920940039705221737177874552)) (leaf 4391289)) (.fork (leaf 57662313) (leaf 4456929))) (.fork (.fork (leaf 53330676293657) (leaf 55827081)) (.fork (leaf 57039645) (leaf 4522393)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 87421711769627)) (leaf 136901614280857)) (.fork (leaf 631) (leaf 128108474425541))) (.fork (.fork (leaf 35738356211743) (leaf 4440517)) (.fork (leaf 645) (leaf 140204444672215))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 66524279119897)) (leaf 53942691)) (.fork (leaf 443643552467) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 59930162520133) (leaf 18143888220177)) (.fork (leaf 72019286728707) (leaf 1049828770395719859609753681960)))) (.fork (.fork (.fork (.fork (leaf 62129454227529) (leaf 841863304062557166928214392852)) (leaf 4309293)) (.fork (leaf 473577759523) (leaf 66527500738633))) (.fork (.fork (leaf 47834058006599) (leaf 112711552966797)) (.fork (leaf 4522397) (leaf 53328528744465))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(monoC true 24 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 136903762043093)) (leaf 105015105675311)) (.fork (leaf 42334217707533) (leaf 134702322573365))) (.fork (.fork (leaf 42817151055) (leaf 1119161876109595754168954421316)) (.fork (leaf 583) (leaf 43433863553039)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 4440525)) (leaf 103915996995637)) (.fork (leaf 58022805) (leaf 96210421866511))) (.fork (.fork (leaf 450892194535) (leaf 467805692693)) (.fork (leaf 55401045) (leaf 841863304062557166928214507588))))) (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 72018481422339)) (leaf 1158785629363639204299945443412)) (.fork (leaf 140203907735727) (leaf 58384657))) (.fork (.fork (leaf 4407727) (leaf 85221614641283)) (.fork (leaf 4432411) (leaf 931005867666333557035696324664)))) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 140200551833759)) (leaf 4505997)) (.fork (leaf 68727597867061) (leaf 134702322327605))) (.fork (.fork (leaf 96210421899303) (leaf 66528306044981)) (.fork (leaf 66528440279095) (leaf 1257824460501553204927940493436))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 139104664461493)) (leaf 35737953542169)) (.fork (leaf 70927023349823) (leaf 4456873))) (.fork (.fork (leaf 54696447) (leaf 812149115899509319876720771140)) (.fork (leaf 140204713140347) (leaf 1158785629216065251710269030484)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 4473285)) (leaf 1153833264669796396540917596242)) (.fork (leaf 4432411) (leaf 1134023806189564056888371396682))) (.fork (.fork (leaf 4342109) (leaf 43085619283)) (.fork (leaf 139100905971885) (leaf 57072417))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 812149115899509319876720754696)) (leaf 931005867666333555936184696888)) (.fork (leaf 99516339658901) (leaf 4334095))) (.fork (.fork (leaf 70927023808577) (leaf 1247920940039705221737177612408)) (.fork (leaf 123710025162959) (leaf 708149458509379421723259224078)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 473711993635)) (leaf 4227357)) (.fork (leaf 96218744217647) (leaf 4292961))) (.fork (.fork (leaf 120407060602907) (leaf 54483429)) (.fork (leaf 4227413) (leaf 127008827564131))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 96211495673871)) (leaf 443509318355)) (.fork (leaf 123709622509781) (leaf 55530236715013))) (.fork (.fork (leaf 107213323526147) (leaf 121510062301261)) (.fork (leaf 55073325) (leaf 56695539)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 47380054034)) (leaf 42336097181701)) (.fork (leaf 122609976598687) (leaf 29140078338053))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 123709890961617)) (.fork (leaf 4309361) (leaf 85222151577731))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 5021876)) (leaf 53330676293649)) (.fork (leaf 1049843277800734667185862017064) (leaf 24740957921293))) (.fork (.fork (leaf 54352341) (leaf 1168690358751333830316596461656)) (.fork (leaf 473846227747) (leaf 55974555)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 136904835899561)) (leaf 1084509830362490931463398277174)) (.fork (leaf 4260169) (leaf 467671458581))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 4276553)) (.fork (leaf 1015176725534081272640691126410) (leaf 438945358537))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(monoC true 22 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131406606491847) (leaf 1109271653573455062323789299776)) (leaf 45631544647683)) (.fork (leaf 55528894341157) (leaf 62129856700463))) (.fork (.fork (leaf 4588005) (leaf 476799378221)) (.fork (leaf 4325725) (leaf 121509793800333)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 89619258433539)) (leaf 911196409186092209084383756336)) (.fork (leaf 1158785629363652716749034520660) (leaf 226))) (.fork (.fork (leaf 57729796874309) (leaf 4358465)) (.fork (leaf 99517413531813) (leaf 45099130993))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 4211031)) (leaf 136905372803301)) (.fork (leaf 66526426865689) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 139104664330421) (leaf 69825498701855)) (.fork (leaf 86322065793051) (leaf 55531042054213)))) (.fork (.fork (.fork (.fork (leaf 4506029) (leaf 4489665)) (leaf 54680061)) (.fork (leaf 136901614297269) (leaf 4465183))) (.fork (.fork (leaf 58384665) (leaf 55990941)) (.fork (leaf 40669405231) (leaf 42334217674757))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 119] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 70] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 52] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 11 true (by decide)),(monoC true 18 7 (by decide))⟩,⟨(carry (bothC h 22 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 53331750395921)) (leaf 56171187)) (.fork (leaf 121510062301325) (leaf 91818415939715))) (.fork (.fork (leaf 470893077275) (leaf 24740957888517)) (.fork (leaf 4210975) (leaf 57596769)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 1168690358751333829216279134296)) (leaf 4571547)) (.fork (leaf 4211071) (leaf 55810695))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 1010224360840251973481186525208)) (.fork (leaf 767577834835439090877182820374) (leaf 124807791796355))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 48934106112023)) (leaf 87421443301511)) (.fork (leaf 48051224604) (leaf 886434585716887172541300916262))) (.fork (.fork (leaf 4456857) (leaf 136905641074869)) (.fork (leaf 101716973658265) (leaf 140204578824415)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 11545744547843)) (leaf 4440493)) (.fork (leaf 123709622509721) (leaf 4407687))) (.fork (.fork (leaf 118208171532423) (leaf 757673105447744466510940487698)) (.fork (leaf 68725718556749) (leaf 118209782145159))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 70] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(monoC true 27 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100, 124, 76, 44] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 10] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 4563499)) (leaf 53332555767885)) (.fork (leaf 4391295) (leaf 4391245))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 113811198828687)) (.fork (leaf 55530505150469) (leaf 42280214599)))) (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 66528305913909)) (leaf 599)) (.fork (leaf 29138736029701) (leaf 132506252353681))) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 99513654485043)) (.fork (leaf 54303183) (leaf 1163730740281207899548793618518))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 69823216607263)) (leaf 105015105904687)) (.fork (leaf 53330676293663) (leaf 950815326183454880137596502112))) (.fork (.fork (leaf 43756789853) (leaf 742796666782183246296282071052)) (.fork (leaf 4538783) (leaf 466060649233)))) (.fork (.fork (.fork (.fork (leaf 673) (leaf 109410601984131)) (leaf 463241732871)) (.fork (leaf 85214097530891) (leaf 54155709))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 478410187567)) (.fork (leaf 44535388905541) (leaf 4358445))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 4 (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 136904835915945)) (leaf 4440573)) (.fork (leaf 1010214688548219814063071363096) (leaf 4456913))) (.fork (.fork (leaf 56679153) (leaf 1064700371882249584611865968782)) (.fork (leaf 58384761) (leaf 54712833)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 137997098901595)) (leaf 1049843277800734667185996464168)) (.fork (leaf 57613155) (leaf 472235418401))) (.fork (.fork (leaf 49796268086) (leaf 4522493)) (.fork (leaf 4538839) (leaf 109411541508227))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 57219891)) (leaf 4473241)) (.fork (leaf 95115071037453) (leaf 767577834835439091427274178582))) (.fork (.fork (leaf 476933612333) (leaf 1109271653573446052925511303232)) (.fork (leaf 100615985488007) (leaf 441898509007)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 657)) (leaf 4260129)) (.fork (leaf 62127843385361) (leaf 136905775325399))) (.fork (.fork (leaf 123709622493337) (leaf 140200551833775)) (.fork (leaf 48934106603603) (leaf 4243741))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 22 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(monoC true 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(incC true 27 55 9 (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(monoC true 25 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 4325715)) (leaf 4588001)) (.fork (leaf 136905641205941) (leaf 4342033))) (.fork (.fork (leaf 767577832769376733023948816406) (leaf 44535120453701)) (.fork (leaf 121506572230797) (leaf 4374811)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 132507057823917)) (leaf 56138415)) (.fork (leaf 95117218521101) (leaf 50467438656))) (.fork (.fork (leaf 44964896879) (leaf 1158778375661147563935220793428)) (.fork (leaf 54494462076) (leaf 62127843434573))))) (.fork (.fork (.fork (.fork (.fork (leaf 114912724033677) (leaf 643)) (leaf 111610833232003)) (.fork (leaf 69823216672815) (leaf 62127843418185))) (.fork (.fork (leaf 4538779) (leaf 53002939)) (.fork (leaf 54532587) (leaf 4473337)))) (.fork (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 140204577906811)) (leaf 4407803)) (.fork (leaf 4211023) (leaf 693292364427837482149534138376))) (.fork (.fork (leaf 51407077454) (leaf 35738221977645)) (.fork (leaf 911196408632676376074215096368) (leaf 92919001325703))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 70] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 461630923525)) (leaf 123710025179351)) (.fork (leaf 92918464454791) (leaf 39192829977))) (.fork (.fork (leaf 4276597) (leaf 4506085)) (.fork (leaf 4522457) (leaf 42951385169)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 53332555702301)) (leaf 99513654485013)) (.fork (leaf 4489725) (leaf 4260121))) (.fork (.fork (leaf 4342099) (leaf 698225385127853240133640929290)) (.fork (leaf 4522421) (leaf 4358523))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 4587987)) (leaf 4309351)) (.fork (leaf 464852542219) (leaf 4243757))) (.fork (.fork (leaf 4325659) (leaf 69826975162423)) (.fork (leaf 48933703852101) (leaf 4456951)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 931005867666333557036501762104)) (leaf 473980461859)) (.fork (leaf 4407711) (leaf 30239992635415))) (.fork (.fork (leaf 4587973) (leaf 470356140827)) (.fork (leaf 57645927) (leaf 66528037642341))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(incC true 26 52 6 (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 861672762837914890463374573596)) (leaf 439079592649)) (.fork (leaf 100617059377319) (leaf 70925010083873))) (.fork (.fork (leaf 136905775456473) (leaf 673482905652448238364382052360)) (.fork (leaf 4243835) (leaf 4358503)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 118207768879239)) (leaf 4596271)) (.fork (leaf 120406926319643) (leaf 47782756376))) (.fork (.fork (leaf 138003407790235) (leaf 53746059)) (.fork (leaf 5014110) (leaf 131403384938543))))) (.fork (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 106115557138605)) (leaf 4407799)) (.fork (leaf 53332689936415) (leaf 57252663))) (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 172)) (.fork (leaf 4342093) (leaf 51132727140421)))) (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 585)) (leaf 44535523156043)) (.fork (leaf 140204578824383) (leaf 34638307647519))) (.fork (.fork (leaf 4374801) (leaf 931005867666333557036501631032)) (.fork (leaf 70926889607285) (leaf 4325753))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38, 62, 14, 110] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 4342041)) (leaf 58006419)) (.fork (leaf 4227437) (leaf 4424081))) (.fork (.fork (leaf 69826438094895) (leaf 822053845287149898848545570828)) (.fork (leaf 4497955) (leaf 4292929)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 125909316690019)) (leaf 1148876064014398190837610709072)) (.fork (leaf 69827109511271) (leaf 827006209981051255601953849358))) (.fork (.fork (leaf 4292987) (leaf 62128917192783)) (.fork (leaf 132507192074449) (leaf 4374837))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 35736342732825)) (leaf 4342043)) (.fork (leaf 44) (leaf 69825364353055))) (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 132507191861423)) (.fork (leaf 66527500755017) (leaf 43891023967)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 106115288703129)) (leaf 123710025162911)) (.fork (leaf 132505178595533) (leaf 131404458745903))) (.fork (.fork (leaf 4424177) (leaf 56498907)) (.fork (leaf 46732801122309) (leaf 67626072694811))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 72, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 46734412161093)) (leaf 46843117578)) (.fork (leaf 69826975162455) (leaf 139104127590573))) (.fork (.fork (leaf 42334217805837) (leaf 70927023808625)) (.fork (leaf 138003407855771) (leaf 1025081454921766890906921844766)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 62129856897071)) (leaf 70926889394241)) (.fork (leaf 4391271) (leaf 70926889607277))) (.fork (.fork (leaf 136901614280873) (leaf 58384695)) (.fork (leaf 4227353) (leaf 123710025179345))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 693292363247137775041065943048)) (leaf 101717107974313)) (.fork (leaf 56187573) (leaf 5014111))) (.fork (.fork (leaf 99513654485029) (leaf 65424633258007)) (.fork (leaf 4309265) (leaf 451026428647)))) (.fork (.fork (.fork (.fork (leaf 96211495673899) (leaf 4407779)) (leaf 4301323)) (.fork (leaf 112711552868493) (leaf 122610110881991))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 871577492225609515379708264480)) (.fork (leaf 965653078595662189055595044870) (leaf 767577834835439091427274276902))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 53332287348821)) (leaf 45501833335)) (.fork (leaf 822053845287203943693542834188) (leaf 4456897))) (.fork (.fork (leaf 99509627953203) (leaf 435857973953)) (.fork (leaf 4424129) (leaf 4342045)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 464584073995)) (leaf 30238650343447)) (.fork (leaf 53332690018337) (leaf 43354087511))) (.fork (.fork (leaf 122) (leaf 4342113)) (.fork (leaf 35736342732817) (leaf 50064736314))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 117110136348821)) (leaf 629)) (.fork (leaf 4243795) (leaf 4440549))) (.fork (.fork (leaf 673482905652448230117843501064) (leaf 68725718491165)) (.fork (leaf 665) (leaf 70927023743041)))) (.fork (.fork (.fork (.fork (leaf 57731273482311) (leaf 70926889590881)) (leaf 4473301)) (.fork (leaf 18143888236565) (leaf 911196409186092210184164016176))) (.fork (.fork (leaf 140202833862871) (leaf 18143888236557)) (.fork (leaf 4497955) (leaf 1084509830141125496230477217846))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 16] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 4522395)) (leaf 4292939)) (.fork (leaf 132506789404841) (leaf 4276531))) (.fork (.fork (leaf 51809779796) (leaf 62128917192781)) (.fork (leaf 4506001) (leaf 4440541)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 4489631)) (leaf 91819355463811)) (.fork (leaf 123709085556881) (leaf 1247918824308831417896466317432))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 56711925)) (.fork (leaf 53331750395977) (leaf 57730333745221))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 58039191)) (leaf 70927023743073)) (.fork (leaf 57105189) (leaf 901291679798411096616602468428))) (.fork (.fork (leaf 53926305) (leaf 117110136316053)) (.fork (leaf 69826572574767) (leaf 1109252612881106658073752371264)))) (.fork (.fork (.fork (.fork (leaf 140204444672183) (leaf 86322065875085)) (leaf 792339655980340863884071403552)) (.fork (leaf 119307280507029) (leaf 475188568873))) (.fork (.fork (leaf 123709085573265) (leaf 70926889590897)) (.fork (leaf 98416693764227) (leaf 4538773))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 70] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 108] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 649)) (leaf 693292364427837485998026178568)) (.fork (leaf 673482905652448238364382035976) (leaf 64327672045637))) (.fork (.fork (leaf 4227393) (leaf 4243739)) (.fork (leaf 4555177) (leaf 137997233135739)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 58384705)) (leaf 250)) (.fork (leaf 99509359501333) (leaf 51132995575837))) (.fork (.fork (leaf 4538769) (leaf 693292364427729395758477246472)) (.fork (leaf 812149115899509316028228730888) (leaf 911196409186092210183895384112))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 4473303)) (leaf 140200686117039)) (.fork (leaf 61029808365639) (leaf 53188935))) (.fork (.fork (leaf 140204578889951) (leaf 55024167)) (.fork (leaf 635) (leaf 39058595863)))) (.fork (.fork (.fork (.fork (leaf 59929625468997) (leaf 980510172086854270676569718796)) (leaf 470758843163)) (.fork (leaf 100617059360903) (leaf 62129722662957))) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 70922862583841)) (.fork (leaf 58384717) (leaf 4211019))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [46, 34, 58] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(endC h 31 true (by decide))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 54] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩,⟨(endC h 37 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 1049843277800703140339202981928)) (leaf 58384685)) (.fork (leaf 4473267) (leaf 132506252353743))) (.fork (.fork (leaf 822053845287203943693542834244) (leaf 4555191)) (.fork (leaf 105015105871919) (leaf 673482904471784551806394269704)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 56515293)) (leaf 871577492225609516479488393296)) (.fork (leaf 437334549187) (leaf 116008879808643))) (.fork (.fork (leaf 4489613) (leaf 66528037642343)) (.fork (leaf 53778831) (leaf 57990033))))) (.fork (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 140202699514015)) (leaf 134705544077493)) (.fork (leaf 44535523123217) (leaf 125906229502117))) (.fork (.fork (leaf 48453926946) (leaf 121510062301381)) (.fork (leaf 940910596906454227163330347068) (leaf 58384753)))) (.fork (.fork (.fork (.fork (leaf 455724622579) (leaf 4555257)) (leaf 4268551)) (.fork (leaf 99517816021045) (leaf 53689057392))) (.fork (.fork (leaf 4473317) (leaf 442032743119)) (.fork (leaf 57088803) (leaf 822053844696854088489839919116))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(monoC true 21 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(monoC true 29 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2ca6440847d08262c9e33c878f118a034c2798839017d2c964c4843696471364348824a9643034c3c74b0b9616240258fcb170fa92c7619481210fc92c6e556877c96272b4c5894b198a621df258bc31712012c563798882962705443b74b1186860eb2587c82b06512c3637981c496170c5c0084b0992020c5c4794b0791021362515ca2908fa104c4c6817e960b2c143dc816f14552c164c6817e946314645184b0387760a345098b0185060d4a57fcaf90d112bf6114828306a60f1c26f87c895f7105c29983ba95f323242f54a139426056a50aca1501292bde3ad8a2a9453029c5144a278fa6289a57ac59104f12bce372840e95e303ac3d94aef898206ea576c34f00512bae46d85f895d30bd43ab4ae788f205aa572c81f0a812b8e118868e95c30ef40524adf90f6168a56ec2910e0d2b6e210810295b30d7c01f4ad7857a1caa56ac44f02712b4e3fa850c95a3081432c4acf871201ca566c0d70f292b2e25581a49593239c3034ac786061d7a562c8290aa12b0e23f8a1c958305cc50e4abf9046287255ec54b14392aee11d8a1c95731a6450e4ab78bba140a55aca1d0746159a559ca1d011a159a4e8c9d114392ac625e8a1c955f06dc50e4aad86962872555c02514392aa646b8a1c954f17d450e4aa585e62872551c75514392a8623b8a1c953f05a450e4a9d84ca287254dca1d0d86287a54cca1d0342287a54bca1d0662287a54aca1d0c06287a549ca1d05fe287a548ca1d0906287a547ca1d0cfe159a546ca1d0766159a545c5dd00dd2a264278a1c950f15bc50e4a8584c62872541c5dd11bd2a063148a1e94ff0d9450f4a7d9156287a53dc5c3143d29e61618a1e94ef287c01582569297252c50f4a75943e17ec12b4a7390fa287a538c709143d29be2118a1e94db1f4450f4a6b89aa287a534c361143d299e50e8609143d299650e8305143d298e3b08a1e94c3287c2438a1c94bf287c0bb8a1c94bb287c3508a1c94b728741e68a1e94b3287c0598a1c94af287c4448a1c94ab287c2d58a1c94a7287c14f8a1c94a3287c4588a1c949f287c1198256949b287c34982569497287c1248a1c94930f5c50f4a478172287a522c891143d290e1558a1e94831c5450f4a3f8bba06ba51ec87b0b46030a51dc70104c128de18b845a942f285c263828c94431b7450f894b144128e63e485af091a28d426f83c71472285c4f28a2d05720f54146830d098e08f40858141146d28e61418353051928de2c18a2e946b279428c8a30946714644f38a318da628be4aa8358945b284c464897512e608a40ad85eb143128ae2d38a2983a2289e48389051312262c21b88930af60afc32f4a2585060d4c1e34a238aba24841254a218412016250ec8531439287e2ba8a1d8cee0e9a50dc3bb12e21a2250cc3bb14061a2250bc86f142b2034509c8c905c12846173849e941f1d2c24f4a0d82be127a505c811093d28260fb849e940f127c12c818e940b127c3c2818e9407127c191818e940313a42b349ff83c2159a4fec6370acd27ee1b8856693f3013c2b349f79176159a4fac1c90d6527ce01d86b293e31ca435949ef8d7a1aca4f6c3ed0d6527ae06886b293d3185435949e78d6602f41f049e58d66225c1f049e38d661c641f049e1893e069c06449df893e0cdc06449dd893e005406449db893e23a406449d98d661ae418e49d78d660fa418e49d58d66033418e49d38d661e2c18e49d190ce159a4e7c3550acd27362b3803504ad272e2b385b904ad27262b381f504ad271e2b3864504ad271618e80930d65270e10880c893830cec06449bf91de03224dec3d3019126ee06482a70f0126e606484310f0126de06481e30f0126d606483730f0126ce06480510f0126c606488bd0f0126be06486bf063926b606483ef063926ae0648793063926a62fe8566934f0bdc2b349a58eb2159a4d1c31d08f603224d0c31d02da03224cfc31d0a8603224cec79b0639266e257831c9333005c18e499791d60c724cac60b0639264e184831c93230c740898000931f0c740268000931b0c74459800093170c742e6800093130c741668000930f0ad40c7498580d2063a4c1c849031d260612e818e92ff1adc0c7497d87ce063a4bdc18f11f6127a4bcc18f0c3a127a4bbc315031d25d60c7824d093d25ce0c7889b093d25c60c7871f093d25be1ce825692db021412b496b8b12095a4b4c27504ad259e36f825692cb21341f0496384be0f824b0c0cf07c1257e3c683e092bb05f41f0495b906a0f824acc3e10fc61aca4abc3e109da1aca4aac3e1074a1aca4a9c18f021a1e024a8c18f0fae1e024a7c18f09c21e024a6c18f03b21e024a5c8dd04ad252612b80650acd251e2b58256928b095c12d85669287095c0608566928320b43c0493f816a1e0249ec88d0f0124ee2d68780927322d43c049378b9e1e0249ac2cf0f0124ce3c0866d019124c63c08083019124be3c08861019124b62c3878092571e0425c80c892531e0401080c8924f1e0446880c8924b1e0417580c892471e043a880c892431e0423880c8923f1e042198000923b1e0408e800092371e043f080009233095c15d8566922f04dc12b49158fe6095a489c50b04ad24461018256921f194c12b490d870a095a485c8cb0001242600084c90639241e000837d0639241600080610639240e00088430639) (ReplayFast.packedGroup 6 0x1b2627c97b119930e653a8c3897a7276c57387f897a324c42258aa9075205445e8873717a60c3a60cc9d118312bde5698af69823252c6084a2d95c228b25d9caa917652f865698be097370b445cd4b1b959a2c6a510cad314412d4e5708b5297db2bd45f64c4d9592303a545c9ab151528fe5268a3e965f29dc5974a1b95ea286a600cac91801312e570878314c21282624caf10f3d2c4e4e88b12988f2aa45e84c4588ca22940434c4395c225344a8831114921282620c9d11552306261fc12f100e1ec261ec96b106e19ec1ca4c3b95c220dc20288fc98732b4c02c822309dd28ce567870498432d1c32884d118412c665468acd040e2c62517ca2f061a16bc1ea848d05722d2c5194c3791e630d618b868c98671ed45f34c3188921ec431c8674964b15ec4828b2497bb1aa438d837b17b930a613b8a13829a2e160f28b6196c202dc1868b850506284c1ff8c290a312cf659e878e985f0c341ea4b478f1e2d1c5154c25984a171c3e44c2590b63092616c5d71857022c51dc4bb17eb11d4611c5a118460e0c5fa4a35826a309e6138a3515fa28ea614cafd0571309e5a58a34984b0cf42ac811b0bae022c25d84750b4230843c78b3d06ba0e0a611c35d131e0982610c98f04c1307e567827b0fed307657a8250983729f4139846298332b4c2ad4c1795b6131260ac6e90a622c2e5668a8d158a2c2c3ba4b6f8ae20c4a57ec97512e62bf257cc907120a176414282151259301e56787f6945328a41254a239592086a57bca7501da07aa4afcaf508c6257c2f34b29931e09842688651159226340bf87fb165128ae4c6817f137226dc2098a2b15ee288a518c36f07f52f5653a874f06de1b3c0f58bd50725279e4c8826113ce03fc4b989750d1628c45198c070d122be45b74a31946217ca582c0d31609304e57a8a6114b6231a608c92f03b92fae4528bea981f19cc54b8864981b254c4a6896b09261152605c8a90a1d30264388647128d301e5ed8a32980b1c4c45f4c038cea1ec250aca150519300620f8a5b0b3d2fc65668bf0946b14641ff830d016e07940a68277004614f43e687010d1609842f98a351463102c24685250b5e0dd257ecafd17b62bfa4f3c99113ce28bc130830d01fe1a2c2f9840b0a4a0dd42d783d5091a0ae45a58a3097ff198c1bb4a1989a20802516c417129a25444b98975145a28642cc8255013a29f40c94b4f969e14b25fec969068a03725fdc9d115a61dba580ca2d16020a325fcc9d115a620ca50dc05d14ba1d0a509ca07140a08a45098af914352fde56281010d9a1cfa5a3c0d3168d2fd659e878e97e710a41974b0b96161df25f8c73116352fbe02b87690a352fb61ee8a9910792f9e5698a7517cd2fae33d83fa97d31bec2b680fa97cf1e7453784ee97cb1fc435d4be3845216625f0c9d10ab52f7e15188f713d12f760a9886c96b72b4c4e8876e94730c5c3bd4a3b85722d840f2814d04ee008c29e87cd14761a2c51c8b5a97b7280c512c3bb144a0a325ecc90516e52f5e1bb8bd58cc60ab25e9c343058d2f460a88bb2979f2cdc0054bcd88262bdc2ae4bcb946e23ca5e4c151176623cc1e789010a622c6a5a5c7c909be2d2c1e34bc78d1603fa5e2c34301452d2e5038b4b12e21a241468af917870d4c1148282978329fc47e4bbf882e0ed4299874914352ef656c81de977719d40744bb98486146a5dbc285001225da5dac7a309192ece4e88ad30edd2ec65c983c709be1f225d7cae1064128be4f38b41145d2eb657088fc9757238c0564ba9891206625d3c44d0d752e6e57885bf17352e96579867c9747149437081fa96cb2d943e44ba18f1e1b0424a4b9f813a0eec5098598973b195454e4b9b8a6e1e7a5ccca3309192e5e20b8689172b1d241da4b9388d208a4141835305192e161ff8b850a312e0e57e851907fe0c342d783d5091a0ae43d18b830ccd2cf62548b3c960b060c5824b5f96be006250bca170a992d865b0824696832d042c14a1988d228625bfcb7f0f7d2e4644288e305192e3e13084d10ca12e3618b84ce97172ab42c5877d17131cf45c3c42900052e1614687c906a62d925c1ca0507760a343e485330c5a105c4718884970311743704b7f8d122df63a4868096f7048418f4b79950e2b0c04482b3114e276656f89d896ef0fcc29481cc96eb105c50cc3b50a661d2450c4b7395b218d25b8c31710bd2a0e4cf8a8295fb2bf41464b6f95fa0a325b6c69b0dfd2dae13e85fe96972d2c1464b6988ba102a594cb29144e2c6c3534b678c5a199a5b2c3c709bd2c86590883896c72ad43e14b1b951a2c6a50fcacf143d287644788be943f0e2c32d8a1f021e28725b0c8f116bf09bc5a0c1411682285c11e4b5d8be61a2a5a8cb510a592d6e2f98b5986ea2d5e292840a942b0d4c50a809c96ab12242ea4b5391422a6c2dd4b5180b61e3c09186c1092a0f625a7c3d90246016a5a6c34302852d2e50283bb144b1f245098a2509bd27664d789d913be06525a4c0e310612d1e41c8b458cf202fc27988c496871b4c2464b4182161f2259fcaf107f52cf62af8b05913207b42f183ab16092cee24481909673124c2828670965b0d5c5964b378852042259aca8d03152cce1108b318f1e066c3608776965f25e41bf4b2d8636031c02e8965010d265624d899504a52cae4868ac505b624f60a7893d043d)) (q (ReplayFast.packedGroup 6 0x2d8e4bc86f308362d8a63ac6f30c0231d26ebc6f30d3a27126eac92f0de61e846524dd3949e06346324dd192f203d45b14dcf92f20a1c5b14dcd92f2025c5b14dcb92f2166c5b14dc9925e1b446524dc7925e03846524dc5925e0ff46524c0f959219742258c0e983729cc60d4c0d8cf624546064dc395e6055a4eacad713aa059a5b9c95316e52ef64a98bbc9b83253457384849b7f253457381749b7b253457388269b772534573830092372b1c48d87889b7329d456980589b6f29d456983789b6b29d456981ea9b6729d456984ee95bf2b7c4ef84a29b632b4c4e884909b5f2b4c4e888329b5b2b440f44dab95de0ce26d4ca8d159a1df259acacd1669369e5468acd107d26565668a8d132936965668a8d04a52b665668a8d0935275e4eb8ad913c21a8a48fcadf123e2272541c9190852130c5414a8b94961fbc54549d3923206fc5414a3d923e28f255bcad513a62ada5ecc95317b1368e4a48663029219ba6d0c94910d211643374d9f929213fc290866e9b3b252410b866e9b37299c27b810703a931464ab84290a0e31426ccc957062e07fc6284d9792ae1bcc3278c509b2b255c0998c50946b1e3c0cd8a350ae21862582c78f160a066a5b7c78f146a2dba5b5c17f16d615725e6cbcd02fd2f765ee817e9b2705fc13e82f8967b05fc209847c984b092c3538545084d289e12586a70d22289a5bec28d077602743448b7d184a03c42404c258e1630925d5c28d17561bfa5e1cbc305192f1e14682fd05352d061ac80390da61daa617c35905722d046174bbb86b200e45a0860c96872d0c1ac4b4996920d62615c2b9089230ac447805296bf0ae401c8b5f07a92e1615c83ff185d287650e82b8985b30b415482b8970304bc0fd8b85170128ee51d821d025d2da60978b8516d1284e509858d03f52fd60fd8bbb17e930a6130864d18520d245e34a1984c21aec50c8b3c96bb09845ae80fe9b2300bc2ae4d8f8776027429986ee96ff2dfc1dd4b95813a1a245ca86ee97c72f8c04e4b6196c213ac2244d8d8c7211226c5c64d11aa027a611cc2305e2193250bc7c90dfe285c26f4b6796ce1f226c4c7c9008e01fa6c3c03907fe18325d3c0390f461daa613cc27174d251e33184fd128d28fe3318401147d361633187109b07198c1c94d818cc601126bfc6631171298e27b833514c535f627b80e5147d35ee27b81f09af313dc2b04d7789ee174a6bac4f704592826090872114112e760908b9c939f048420c89ce9ae7048447f4d71824214fa6b7c42901e6273a6b6c4290ec935ae21480369ad310a41644d6788520f024f4c317065a27a254ec31700e22a726b2c31705b9358e18b88a29ac302ec3cb8a62925b02ec39d892c982302ec1528c109abf02ec1388a3e9abb02ec44a4d5b817605926acc0bb03cd316e434868518b525de434878712ed355e43487271919355643487eb128d2cbe4348445165d354e434820c9aa321a40924d4f90d216ca4dec4a7091626f26a6c4a71039313e1a1801d189d352e1a184fb141132c61a182c7196135261a186a5137932461a186cb1921351e1a184669a8b0d0c0d44d43868617c26a0c343086934fe2ce828b18b531862ce830b18c134f62ce8215125934ee2ce88729a73167417d4d378b3a1f7a69ac59d070134ce2ce86ac9a6316742284d2f89fe0c9c4bb4d2d89fe004c5314d2b89fe147c4964d2989fe07e45974d2789fe1f6c6084d2589fe1e9451f4d2389fe2392690c4ff0d69347e27f824e9a3b13fc2e24d1b89fe046268cc6a7077e109a592c6a71102289a605c8930b62302c5924d178de61fa45044d158de6003c4f44d138de6214454e4d118de6132c4e74d0f8de609144de4d0d8de61cba685c6f307c9342637981789a0f1bcc2de4d058456316a681c725165d34060968b2e99ff18945974cfd819625da67dc19712ed33e6252897699ef0adc6464cf58fda3232679c49d191933c61588a6299df10fc4a34ced822a3042675c42d182133a63878c1099cf138c6084ce589f23042671c805125933860a3892c99bf115c4964cdd8daa28fa66dc05f147d33660948a0899af11045044cd58f2227a2669c387153933463e089ce999f0dac6584ccd915e32c2665c17b1379332641789bc998f01dc6484cc5835a20c2661c753013d2ce60e08b38987729f461d4be995922fa260dcaf5183524f6562893c97fb2bc45fe4bc195c22f02660cae30de132fe5708004997b2bc41b44cbb959221da65ccae5111532de5628774996b2b740c24cb395ca2002658c9310e6d32be562873e959f2b3c3e74cad959e134a655cac90df532a657a8462994f2b842214ca5956606aa651caf50d5d32865708722993f2b840954c9d95c20aca64dcaeb0bc1326656483a0992f2b240444c9595c61eaa649cac90b15324648483f6991f2bd44634c8d92b2192a4e2c9c5015d322e567813a99132bd42b14c8795ea0312642cae50aa5320e57588d899032b2407d4c7f95d606e263ecaeb097d31ee575834c98f32b840c94c7795ea0b6263aca670eb92b6e56d83c498e72bc406e4c7195e212ca637caeb0bed31b6575802698d72b1410f4c6995ba125a633caf10d9d31964ab877098c72b144044c6192621d8a62fcac50a4d3176562814e98b725ec37c4c5995b6152262bcadb1041315656d823898a72b6c34b4c51951e) (q (ReplayFast.packedGroup 6 0x324a78cc3111a493bd63818ef49e2f393450c8b8f071e31647898e4b16093c560b18b969e2729a46f14c59948a243c156843917fe28fc6918d2718d60c444c087451b7528ce16f8a3297931fec5e44b898ff6112c2988b89189930ae14a8c9a97eb2874574810509ae2fd4615870304fe07f462c4f11971e3c045908b451e1e3bec4d38f029e1f2c944c68b3c9e1b2e4c12a8bad14fa285263acc751a253c2e4c68e069e1328a44c68b3c9dab2ab476a4f079b663c163138db49e0719745568c149e032e3c77f8b0716422d144c68b3c9dff241c6054efd964e381277dc5af06ea2d5c6118d8b1806308450e8e05168a2e3c5904ef9971e2c8277bc04115362a1c5e98dcc9deb09fc62e4e27801a389a779cadd0c7e3bc65d1870318b93bbe2368c5c9ddb1bf44b68dd29dd725bc1e583949dd30a746724bfd88d22ff46248afb08de280c5cb4ee78e623692772cd5318e53b8e2d48a79119e34a2766ca9f1d992b6e0508657022e2b6a770c08119013b7e42e8c809dbb37543114edb88de0d145db4ed988de0dbc6394ed794b203b407b8c09130a2eda76ac7311615314e381863318a531be2068c6e9823245c6dc8db714ba296c0768c1119ce2edc681c96f1a0533a631d88c11a9e349c52d8db89c53153c48b8a5d14b638a46744ed394de36ca5bac46903621d3c5ba4ed183621d3c5db4b8997122c6a767c96f1c3937d65e182e9096e37d2766c22117f53b2e51b8e009d9327e4763cab916c53b16658830e9af335e42174ec3961e372267fc5a912de233c53c8cfe9d832b046e64eab922e3aaa62fccc315ba1d045d1870318bd32965d48ca5152e306275fca7319013af66d98ebb902632ba75cc911044a31aa75bcaa718313ad65538c189d6704046574eb188de0d147414eaf823e353c2c78c8318de15cc2d48bb69d5b29bc6dc4eab948e1a7c6724ea988562eb2753ca411d153a961218cbc986f30dc6564ea394863a8648a8e729d3f1d3c0d88e829d3b11bc1a287ad1bed3a6e3198c729d3325ac59f4e9792de33fa744c89f140e28147428e889d2b281c5028bc31d1e2c0a749cb6b124238fa748cb9f17c63a3e4b88afe9d1b23846128d1912423642745c917110e3392744cdb71d0a227c0768db915fe297452d8afb016233944a28cfe9d0f1ed46db4e85896e0ba4741caff15f53a064b58633167d39fe23484b705d22dd273ec499190d39ee5218e729cf3364c5d08b4e9cef099c3198ada9ceb04046314e738926336a6edca511bb527966ea88f9196d38664f28e189ce325545a14e6f997639b66ba87169cd7089c56c4e6993fe01ac6284bdb97b61462733cafd0a3139965578ad89cc7190c67786f518b939862ca8cb69cbf117c6d84e5d924e24ac5b58a289cb70d446da4e59984e2e8272bc9b91a9527165288317047e271272ac98d167a2f3459289b110ae28a2729c5af12aa30bc5a18b4b0a31394614b8afe9c9f081c3fd8d191815390e5b58a2892ef2cf45e689b11451251e4f8812710ea370a725c5c102b21fec5568e4905aa392a726cb8f1432241c4c68e4d16422d12726cb3d121a2e3c7268b3d1c0a24345268a7512420e3c5228bcd128e18ec4608d4f1a4e36dc07680f71aaa26144bb4947875229141c78531159a24345268a75195e31ac409846d0d061bd46db811f055a10e438b8d5d147e251c6918d271aea25744c28da30bd223b46dd87790c3e39145928aad0ff62ca42258e4306322b5c5e28e4f1bc22edc2a38cf69c9f34b45348b0505aa32b45798cf69c9b28a44d88bcd07f21ed40808db7055a2ffc6574e4b96362a4c18c8bc5146539262988aad0ff636a45c48a229c0f364c7034e419c822c6a723cb9116cd388653f8e2098f715cc63d4e4594de3202721cb290896390664883189c7f364c5914e3d92d633ba71dcb571986362c71c8e27187d38e65ab8cc31b16003461f4e319b2638c271bcaaf132938d65e68b3d124228a2718ca271c622c92719caaf163138c64908b6a985b30146168c0319863082717c7c71ba538b645b85bf18cd38ae44f896f0b52114c67f8a5d1b7138a62a78b2e9c4f24545248cda9c4b1a7c48b8394945f16bc5178afd17312efe2348bbe9c4725545dd4e21997e2f041ed891e9c3f2c845a24e1996ce386270ec89f08d2357457d8be3003e29e46814e1b92aa2d0a70cc9551691385e6a983669c2b2d9c709cde5172138466c58e0f916e2faa706c98d1b2624ac4938e069c172b0c03584ad193d38264a9894d1bda362a703cb25144e26c45b54e059256381449389b11452263459e4e05931a2f32701c98f171d38065428c929bff263c4c68d149beb37d45814dfd924e28a4495898f131a2d745b5850916a137ee4958b2516d6263c5a78b5d1be137e64ba89731bef2f8c5cf8df594062bfa6f3cde716d5302e4c58c0a9be7364451349e793ce37c62848ba09bdf2a9c6d44ded827e25143ff4deb954e089c1108de99b522c245fd4de79b2626c45914de592ea25cc2348b7496f32b845648b7897172b345468b8a97cf14445628be717ae1cfa5e4cacd154e2f226f1ca7515a60d442774beb95e225ac5f54de194a213dc31785ca9bbf294405d87d90b95377625388251389329649784a704da32926edc34307922712632ca510b3a01242e54a4f949e13fc3088c649bb3294427f836d0b95) (ReplayFast.packedGroup 6 0x36246588c8d0c86031c3588cdb0c263bc45d38b6715da2bf428c8953129e300c602837516820bb44698b0117222db46fc82db0732314c0438ba302620a4c6c64c8d92ea25cc5218c03180a0dd470a8ba7191a2f1c2128c4316fe30fc50083f51d812496486837516ae2d742848ba1169e38145a28973154e290c5268cc3124a24345538a8d1d86190c56e8c6a9d8724347028b4512ea25cc4a6894f16ae2d742848a431986300c6028e151d86117c110846b166629ac4d98d3b19022e9c29c8bff18bd3b0e4868a431d86310c61f8b5b1e96183a492ce5d02a214c449286431eae336c6358caf14ae29ac30981b30a760b6c23686830dea33bc5988d9f06b633d45798cad178a0c3c5ad49258a620ea40a8890d12ea25cc4a6894f154e290c6018c05198a0dd470a8c8d188634ec61f8ba716b612b4005830f17522e1c6f789931b1232c45e3842516fe280476049c597ca29bc4e289b7137228a45d08b4f1c7e2dac77f890d1e9d271650e892b17422d3c6f38eff0a2224344e28c811976212c69a8caf10263b4c49284389a6b176431d8d351a9e378c48d4ebd8c86227c75e49c5902e14e46a78bff1d792df65218bfb1d86183c6218f4b187d3236602834110ba36345d381cb191926ce4d489b313a20e6436c8c3f151221544e78dc71b922df44e28abd173934ee3a28c6b18fe35640474c438622310c6af806297eb2a9c5218c030b5e0dd450e89b71372276c4ef8a2b14522d145d08b4f1c7e2dac77f8f61121a12c446080551a4a14c46ba8ad51ea62cc45998dff162e30d45c68def132628cc78c8a951526329c61f4ef195ba1d047784de79bce2c1a51dc1cb09ae32c2492c90d18d60d1c6924c8d89ae3b12761c9a91806301442e86d9174e30fc3648b5b15123b0a762cec516b53da677e8a1d164e28aa79dc207134e30526ffc8f317f539de2cb8e769ec3243408084b1195d3d7e4868eb29e233c447af898d1ec12a465868c9e9483240c42b8a6f148224847228cbb10961b6442e891b1bb219227abc64303e6336c7a3cc6b068e32027b0cefb171e2c845a28b3d160e3d8477f89a71e8e0ea44898a4d1482252c29882071eae286453788571522217472288170a721a1c6a78a3f1a4e28846d986130162367c4c14a9190ae29bc7378b0506b6081c2988a8d134e0ea448989031482248458282d515422c643118319178a350c6488a33195a27d454885e51bfe27544ff8ae31a22250c79d86870c92246c65d498381ee3022737ca4110ae29bc4898a4d12960d447898e6f055a10e438b8a3f1a46349c78c8f3b1aea36ec14481c31902260c40c87af1ed2198c2238c8c9ed315dc6964dd992262934491894b1a46349c6dd89831bb234b27b0cb8f1e8e244c5268c211482252c77d857d1ec229945378a6b14e628645828f690c86339466d8caf18d61bd4677874505b60c443098f669ed315f44898f6906b605441d48927143a24942ec8d371a722ef451d8b5b17ea0c3a51dca41122623042be8d271242249c51d829d016201546ba85d91a6a240c42e8c01123634ec6998a3d176e04c406a8237198128ee6928ad508d230b45d38f190c2628ec5d88519168227fc5618b6717223d945f14f6995ba31aa7b3c9851b460ccc6dd4f6591a6265476fcb3b1b293d8e31d8f511a9e3c4a7b0c57d12262934520894b1ec21bd47b189131482230402a8edf1e753d8e6358f3d0e8a1a1c64083470db2337451f8d5506663ce46754f619ec215f44898a41129632bc31d88c100aa349c6928d751976320442e8d569ec315f44818a4112423d4479e86870c923d6276fcd751dbd355e52687791a4636ec4c1898514c630242bb86c705121ebc40c8d569ea3290449085d900aa34d46ba8f589ebf2e3c4c68f5e963f2c7c56c4f5f9ebe26c45148b3d1df22d127afcf111c3e3c9c7af8f510dd2290c77d8e1f0a62081c4d48b0b15422c141a88f49179a2c845a24f519432081c70f86e91df626a465b8011162e14c46f74f5f9dfe3d7c7a88a19121a290c77d8c2109623acc46080551a4a35d45218f53160a3bf450e8ecd0c1e3d2c1888a3a9ebf2f345908b449ebb2b1c56b8c909eb7081c5538c149eb3320465d884b12353d5e5538b0a97eb2fd46584f558e8a31aa7a9ca6b091e32ea7a8c90d1e9e2f345908b449e9f04043da8be69e9b0c441cf4f4b93522a2442a8dd49e931e742478e6e9cdb29bc6198e6d17d139be5378e6f1b653cae7368e449e233c447a38f411e5626345c78efb1c3e3c9c4d48f031dfd3d167a28cb69e8f263479a4f4597e62aa40058bfa9e872bec00f8be29e832e3c4c68f259e4a2c92795cf111e553cfe4c98c989e7b243c6578c6b0dea1d1479dca45149a252c6918d271e32302479cc9851b753cde5a6851a9e6b24845c78f16939f26a41c68a01139e3722799c5c114653cc65248f189e5f2f2c5114f2d955214c478f8b1711e62f826ebca511bad387e70f8f089e572e3c6108efb1dfa28743fd853116362e1c2988aad1842262c4c4873d199226a43fd8b1b16f62a144868add1b92380442a8ae5147629241888f1905a6218c4b082189e532c9c7844f27960e3c9670f8b3c9e471fec790c53116353c7e3fd8b1a9e2f2c9c5e64f0f94923c761888cda9e232e3c7888f1d16422d147878bc91e2d3c764d88f091df22d1278dca8703b6)))) (q (q (ReplayFast.packedGroup 6 0x1dfc2f48eb11e0b22dc6244bef8a562fba77dc9c51df63c144d38f029e0b3c147888cc3180626dc4dc85af06ea2d5c5ae85091ec62e845a789c51ed23bfc7728f111986300c2d7837516ae3c144db89b916ba14247b18eff17422d3c4f089dd138a3bec3fd853116360c6458b8b87162223cc39e8ae317f6100c36b8643121a16bc1ba8add127a31745b5870314522e8c5228c1719b626741888e0a95c7330c3fd853116362e1c39e890d17422d3c571891b121a241c48289331986300c2d783751b1a32ac78d8f31187d246e4608ef095c724345718c03180a28145038bbf17222d9c3fd853116362e1c39e8623161a24344ef89db0b5e0dd446080551e6235dc61f8a87171632ac78c891b15aa184c6538ac31691246e3a2886312c20862571cadd18d53b965f28d3b1dfe24345158b450b5e0dd43fd853116362e1c39e8ee50c7623046a78f311e2630fc5988a870b82288a772cadd18d53cee104826b1c85354e6a988a5189134ee1fc838f1c85363636686611a55318656388a718c20fc46c64b8b950e2b240ed8b8a9de326e44db8c030b5e0dd456e8ef1127a34ec6554d8f8d9a34ee3308e42938b26342d7837516ae27147828b5d136e26e469d4d919b22215c5914b719902212c65d4d3b8a122d447184e1591e628dc61a8c9915263cca655ca07140a2efc7aecc05174e2e445b34f059e22330c60185af06ea2d5c5ae85091ec627147b48efb143a0dd45ab8b5d0a122e845a78e0d1e0a0dd45ab8b5d0a122e845a78e0d129a253c6618c03121a3d741ba8b5716ba14245d08b4f1c1a2b946558ba1169e1fec7064f5d9eba310c61f81451b1a385469d84531e5a2f9270acb5716ba14245d08b4f1c1a24346218c3f0222076c4a8894f180630145d38e150aca04c46608b6701562dc27aec7fb06ea2d5c6554f059dfe269c7814de386a23c146f14e0b987e2a1c5114b95972a2f1a621ca49188532ae55685311b522e245c38dfd0e7a38026b8c34719b53c665728c0306ea0b9425a8d8d187e229c737ca87192d371e2988da89797112c6238bcb18993b2e5428ecb1b8d27a65ae8508938b16bc1ba8b5716ba3c446618c031ed23bec4e289a713d239bc42b8f5b17c939be2d78efb1e22330c6018f69138a27a44938a1d1cde0dd45ab8b5d0a1228ac5a28f1914ca29bc5358be516662c6458b88f31b613c664f089df13b6244c4d38a431806301464081f30a721a1c51f8f1915aa184c61f8d71169227fc56181d3046a02a459d8b8d194e2a5c58c4f63960e24944938921174228745a789b916d5317e5e28cad0502317a6b8ca05140e2efc5c88b6698bf350c5e28c91195a27d44ea4e6f86ea2d5c5ae8cc318062b941a086d910ba363461f8e6f10ae317c5f24e6f8a12290c73789131ae229ac37489df13b6290c5538531040e2c643118b7b161a3d8c5a983b915aa331c6928ac70d0e32ea737cbe514de39bc5208dd90d0d27a677d89c5134e16bc1ba8b5716ba290c7888cc318063da460289e91956269c1ba8b5716ba14244db89b914522e845a78b6b0f3a3d6c5f24cab943a1ba465589a71eb532ae5f28a6f027a32ac374837516ae2d742848ba1169e269c6618c03180a2b941a083990db2363461f8531040e305465b8a97155e185c47c8df9161a3d2c72e81cb19220ee45c88d1516ce382c5d34cab8a62081c65b861700222c5c59a8aed15ba0abc5d38e1503e6031c6558f5d010d27a677d89c50b5e0dd45ab8b5d0a12290c7888cc318063da46028cc513d22f945378d8f148626dc4dc8a2b14522d145d08b4f16d61ed47a48f3b1661363e50e8d8f1c0a2d144d38c03180a2174772820715423052772cb311e26227c70a82af174d363e72281f3102e379470a8d4f1b7216d46c48bab055e1b745d34b9588d225d44b98b951406363a62fc9a71eb524964928a1d12562e845a78de6924b26dc5a88e3e96e337e45c84f3b95423cea4f4cefb138a269c5538207182935c65158b4513be27745988b3305be2a7c6b88f630c1e2d6a7b1c9df13b62c3468a806b16a535c63e583b9076232546568d71073527162d7837516ae2d7428489031e22330c6018f69138a249c4908913174228745a789b916d62c1c77f857d1ec616bc1ba8b5716ba14244e28ba11e22330c6018927143a28ac4908b4f13722dac5838eff0a6215f45a28a07140a277c4ee89db1226290c4818efb154e27a455385310afa244c5218cc318060dd457283410db221746c68b711bfe2494599833319d629ac6dd8981130a3d5c6618c03180a33146c48bbf17222d9c5d3871d0e822eac56e8c5f174618cc772863a93d332346408c0114d62b1c5988b331bfe2c5c61a8b8d1aca26545198cad152a2a4c4f889e913de234c6538dc3187e2b8c78c891a9ec72f945378f63195e204c76989250559246e324891a991b14e43438bff1e792dc658b8b711bde265c4c98c94924b2ffc56e8c6a938b16bc1ba8b5716ba142452189031e22330c6018f69138a16bc1ba8b5716ba14245218f111986300c6028cc51df62a345538bf512562e845a78de71dfe243449287fd191a290c5be8cdb062230fc7a5860f17c12df64d4897512e624cc4e88a431806301470a8ba70d922df422f822108d626cc6218c3f151237244e78a08991b39740a88bfb00160c3c5d483a90a622e1c6f789951326) (q (ReplayFast.packedGroup 6 0x35045e28b4d1e0627344e38b7b0c4614c45158b45140a19746618c0507be227c7ae8ba71d2a2d9c60b865d15ba341c3748ae11dd62adc57d8aff159e2cc46d68a690a362bdc3a7816316da3a441cb83d1128e345260bcc3f150e2c446498b3102220d445348e91182e36d263ac2ef18e9251e55d8d96959f17045888c4d198e2a6c5498acf128e27d46cb8d14987b2ab458c8b1711e631025d5cb77138937f6556865d0b5e0dd45ab8a1d1bfa269460a4ae39d2229c46dc8c3915c5322e469881b1a2925065148b5116d53d8e2d7837516ae2d742848a531ec63bfc7b48b8f138a245452b83df0c862ddc11284931b1a382466d8a1d148a26dc5148ba1169e2daa57ccb3116893dc652985af06ea2d5c52b8f710b5e0dd45ab89c514ae26dc5ae850917422d3c7518e309ee328746fd8ea313893a6e4b58e9a94a7294c6018cc31ee23d0479a8b8f15f2387a78bc7b51e2d294e6018cc31e6a26cc77f8b8f1c3e3dc47a08a85138a245452b85b70c86089462e8e7314a6296c4a086831c922b1c2e08c8b16092f1e1128c6a9413296c6d94f71938a3a8c52bca571ee216bc1ba8b5716ba27145048f35124e330c6018a1d140a2efc4908bcd168a2c842d78375178e2eac5548b19162e23cc6204bab97ca124c5bb8927185a33146c4865d122a2b740f786ab17462eac5568b19170e1cf478d8c3f0d3e30f470b8ed105892f1e4938cc3180628746168cc51b122f1c502850917422d3c4908bcd168a2c84522892f122a32ac4438d9f15522c6458b88f31881367e5f28f3b1b3e349c21c8c1098df349c6374a579ee216bc1ba8b5716ba14244978a0914ae2e845a78e310b5e0dd45ab89c5124e30b450e8b5d198a36245e38a051ed2291448a8a4d120e2dfc1038531154e37bc58b8f6e96ff2f9442b8b7f1b920ab252bcf711806330c79a4de9840e14c45538de896ff29bc4a58c391d5a3c4c5bf854f12fa33b46f08a629ee328242d7837516ae3dc452b8dfd134a3c0a52bcf7114ae330c2d7837516ae2d744e28a091682300c50e8a051ed216bc1ba8e4715522c6458b88f31881391e5f28c03180a33146c48bc7177e197456e81ef0d562e8c5d58aad16322e1c39e8f1b187e391c3a78f6a9c8f29243198493122a354c66e4b4194ae330c6018a1d136e28a42d7837516ae2d742848ba1169e2dac6028cc51b122f1c5028bbf14123dc47b489c519562d045048f7115522c6458b88f318812d065f28f3b1b3e3a1c1568d83023e1ed46018c05198a36242d7837516822eac56e84f51d5e2e8c25a80a1187e31847234f6b83622dfa723ca871c91379655b8d969c2f25ac31983951c2e31ca7b8ca571986300c2d7837516ae2d742848f69138a28247b88a571986300c2d7837516ae30146628a0912e625d46f28dfd1bf636245e38b7f1c8e16bc1ba8f6b1389391e7238269040e3db27b8ca1d136e28a45d08b4f16d638c47b88aa71ede2c5c58c4f7197ca30cc6e482ac9edf23cc60c4f6d8dd226944f28a9718293dae521891516ae2ddc24983af147b38246af862a9a6725bc6aa4b4192d614bc5a0828918e52e7667e85a91a05372652189151b913bc654d8dd49c8f391c5d34a579412295c7784d9f85d212dc5bf4b8b92d614bc6394a57971e387c4d28f0293e327c46e14af9934a3c0a778cf4114862e3c4e289151412387c4d284931a4a10e47618f5b14313b0e6198b27179928265048ec31986300c2d7837516ae2d742848f631dfe249c6618c03143a16bc1ba8b5716ba14245d08b4f148a271448b8225092634946be88c1115a10bc77a8c6b17b224e47788dec9d873cd45044eb989263ae45facd7d00a928265048cc3180616bc1ba8b5716ba14247b18eff17ea16bc1ba8b571bfa24ac5ae850917422d3c5b58ec3164a2a147028b45138a2454112849315f21cb44608c5d16ee382440986831c9222b456385c11afa2cc45298a5b19152fd65048cc3180616bc1ba8b5716ba14244e28a1d136e28a45d08b4f16d62fd46618c030b5e0dd45ab8b5d0a123d8c77f89c5122a295c66185af06ea271446080551d8230fc6018a1d0b5e0dd45ab8b5d0a123d8c6bb8eff138a124c11287fb155a300c2d785311e3e2e2c5c38cab0e7a3c6443189610431295e56e893c97eb330c6018a1d136e28a42848ba1169e2dac7188cc3180614247b18eff122a3da47a78bf517c9310e6218c3e95f3124c4a9894d122a34745bb87fe9d87290c2d7837516ae271448a8225092635f44568b771c11314e7898f589e4b0ba425b8bb6941328247928b8f1dfe27146298a191dfa3b0c24989150c7623046a78d2514b6273c57c4ec395fa2f345908b449283250478b4ec1922a00345248d2498a72aa43fd85311b522c5c4798c40968329d448a8a4d12d61b7460484391b6d2bf61fc8f5e939f1ed41fc8db294132e3c7934f25971e3c944d98eff14122d145c78b209413290c4e28915179a3d8446084931a4937262498a3e93672e3c7934b7d8896015c1d48aad1e0614c458c89c706322d346588a0f941e146a5a4c643122e33943b38c6a9b1b2444112893c96232a8c588491b95522f824ceccaf128236ca4ccc9991445305e0b18ae3803e3a0a588c5c114453b961fc8e749df72a9c4ca49c5931a27145568efa9e0b2efc3bf8eb108ca3c12777cc71189225147774f11977e) (ReplayFast.packedGroup 6 0x2ed25eec8e113cf1bac5a789e716de2f72602cc051806330c6168efd9c063bf25cccb65132326445cc8a52936b27fc4d489b51a122c5476f4b3393fe21544d489b51a122c5476fc1d30aaa275a5d8c3b71a6207cc5d8846900623b7c1e18a1e96e32dc45ab8bcd168a27145ab8eff16662f344828907125e2d144868a4319c62c846be8b8f19862a9c1888c3f1e96183c60c4b339e8e2d5c5ae8509179a2d144868a43149a294c5d08b3116662d3c54f82271bfe2dac58b8c35145237bc735894b0afa264c5768cad15e633ac2be890d12062b543098f511e7a32bc635868308da14ec67a4ceb9a4a337451f88c119d632bc63589550dea0b6c6d08d549e8f29ac5ae8509121a290c5268ba1169e2dac514894b0afa3234640885d0db232ec6928cdd147e23041998ceb195e36ec37a89851aa932ee5218a6b0afa3234640885d1976252c4868f470c76230402a8d571a4d36864c28da09ea3190c7a88469176229cc76f4f47921a290c7a34d899a7a17625b8ceff14a6290c4868f610c86230402a8469176234946ba8ad50c263b7c539839917d13b7e28c8bb5168627fc5b38b9117c62aec4698edf1c6d34d66cc8dce9c13365c24c4cc5951e27fc6b749c596422d745f249e993d22dac5d08b4e9ed33c9c5e684b11dfd294e4c68a5292132a1c6894925854231325dcc05717713c5648b8a451ce53d0e2348f4317c6280c78a494194fe340a50ecd2505a6218a75ccedb18e1396e5348e5a96932454522838f169126761fc899c96932d2466d4a538b5e0dd45ab8a53140e3ae450e8b5d0a122e845a78941124e24944848eff16fa38345218f69171e271448a8cc5092635f44568add1c1133165bb89c4921325045298a071d7228742d7837516ae2d742848ba1169e3da45c789c5122a24ac4848cc517ca34d47068a430a222dc456e8c6a998b25045298a071d7228742d7837516ae2d742848ba1169e3da45c78cc3138a24546028cc51b122a9c5f082250016183c4798b87146e26545768c8b1cf6383422587fb144631345438ae5188539ee2498915148639ec6928b9505a60e644314de394d2378a4a0ceb90b5e0dd45ab8a53140e28745ae85091256249c4a08a3d17562c246fd4bab8b5e0dd45ab89c514a63ae47b48a07143a2e3c521891516ee124c6be88ad15ba382251ec9c514a63ae42d7837516ae281c50e8b5d1ed22e3c2848927124a3bfc51e8dfb1756330c48a8c0516ee1fec55685311e3e2e1c39e82250926382451583df115a384c6be8ba714923c6c61f4bab9ed22f94554845f17f6002c5c38f22947b16bc1ba8b5714a6281c75c8a1d124e2d7428489251dfe16bc1ba8b5714a6281c75c8a1d14863da45c789c5122a2ddc51e4eb99806330c52989b31d722eac77f8b7d1806330c75c8b8f138a24c45938a431df228645908b45167a314a77ccc03198626cc5d58eff1bd23ae25d5cc03198627145d58a191df20e3c4e58bc69df3300c6618eb913623c2477c8b4497573ae45e48c0319863ae44d88bab1e123be45a24ccd946e3332593cb2716493ae66018cc31e6a2e3c70f89b31d723bfc5848f41138a300c6618f35171e387c7ad8a191b920ab47614b09934a3c0a61bcecd153e30da48dca37162138861e58e209413269432e89e49eb726947ad4eb99806330c5c789c51d72286478b8a0907f22f345908b449413124c48a8bc70c7623046a78a091a493ae66018cc31e6a2e3c77e89c50a623ae47a0891b16123c7a75cc907120a290c6e48eb9096233826a0ca9b1445294e4e28b7714a616bc1ba8b5716ba14246a08cc3180626e450e8ba1169e249c4988f2f138a2ddc52985af06ea2d5c6a08cc3180626e450e89151486124c6af862b15ba3822797cf0b08963cbc5258e489e5f124c48a8b571abe18ac56e8e08976705445d98aa91e5d2b3e4058ed588a631aa69ac44b16ee24545ab8225092638244568d7d149639225b8ca6f00aa35d45b88d35197528ae40584531c1231ac6ac862a947b08942498a3c98a7240c5928e5514de314a6a0cd41138a2ddc5298b8f14562c845a28b3d082226c44dc8acd0a6237a450c8ed5148a240c4988a6f10ae314a76acb2508963b547248b891652273454d8a870c460c6459d8b17159e164c6e68e56959f34345e98b6319b1314e6e485010a720ab46294de982a237a25d3cb67174d28ae5298b8f13623c245908b44964f2c9c59e4d459486336a6a0ca531e0227146a08bab179228641c789cb178d35065298b8f13623c245908b449397291448a88c1092634925d5cb8f16422d1452289c5136237f475cc9151d7137f659e8f090afa2c927b1c96f13020e525e3c915178d3dc625a8bac94a7294c4c58f711ec619745468aad1bfa276c4ee8a0517561ba42988b191e06188c18c8b3b170e2dec4e389cd1396341c5a68bc51a8235146a3843b0e7a28ac78d81ef0d562adc5678dd71b5a2ab458c8b1711e631026d6cdad0a3636ac4f189f3193632441508c7494573d8c52985af06ea2d5c5ae85091ee22ab47b48bab16322e1c39e83191a8e2f143118d071e0627345bd85310dd237f45d08b4f14562d144db865d14ae227c61e8be51eba3cec7898b3116222b3c5438ab69ebb27142d7837516ae294c7b48b8f14ae3dc47b18b5d0a1237f45d58c3d17ca124c48a8aad16322e1c39e83191a8e))) (q (ReplayFast.packedGroup 6 0x257c50d8a791ca13ac66028b4b14a63a547588b6d1c3626ec1038a8d140e28145c88c531d2235cc28c89611b4a2ab43118b870e7a0c1c73d89f70b6a1aac6c38f3b13a237ac6eb8909190a37944538d409cf730145a58a531d2a3ac45b68e1b040e25846d289910c46256468a49099586242270dc51905da386a4b0cc051696294c74a8eb116da14644b089f712aa2d0a4b0cb4b14a614644b08c051d2a3ac45b685b5180a314c74a8eb116da35cc6ff8b87060e39ec56186ab197139ee6028e7b169e37fc5a58e951d622db427a8623136e26444dc8e31140e28145c88c531d2235cc5728d9715aa2c540638c2106ae3a7a4b0c9551685314e6028b4b14a63a547588b6d1cf62d3c6b98ae5162a031c4c88519184226e44db8955168627dc2398abb18a6258455789951eca188c56a85b51bca13d431881111b0e38c47518d8b13c20862629cc0514a62d2c28c895516862aec74a8eb116da11cc4fb8e7b169e35cc5728b15018e264461089b9136e2abc4ca8f650c462b542da8de509ea04447188e9f9d46362c1cf850514253ac660288a51ae62b945a58a5317222c5418d8519140e28147588d871d3e30146298a53169614647588d871ae62e4458a8c21140e28146168e2f1d2218c41578b691b153a7e5a18e9f129225a457d8aff174e3a443188abb11a60abc4e58e329d3f30146298a53169614647588d87114a2e4458a877f168e281c50288b7172a319c7488e9f055e38cc6148b8717ca002c75a49cb9bca188a629c8a5162a1dfc4b588b70cf62cfa758cc05140a281c5c88eb1114a2b7477ccb150efe22dc6244e03940a281c7588a4d162a1dfc48a852f17163b641448aff19de29dc57d4e7b980a3a5473d8b6d114a30145a58a531d2a39ec5b68ba10a12380c614896b16ba2e4458a877f0a32281c5028ef91d62361c56e8b3f0c6607bc5094ef9980a3a545b68c2912d62c543bf88b718cd2e9e29b8bab852e286a571c77f12d238b2616ca8112ce1dcc6e9c0fd1ba5380e6028b4b14a63a5473d8b6d174214245ae8b91162a1dfc28c8a07140a17941578a131b0e3ac44528e0296a717bc5a94e2f8c2638ba73dcba10a122d746b98ae5162a031c56e84f50b6a284c61484930a0a08625f0c32b149210ac5408bac9ae72d2c52985191ae62f843558d8697c335cc5f08b4b14a614644aa8b431cf60bb46168abb13ee37fc6f28622985b30145a58c2d1cf630a4529851912aa2d0c6b98b9115c62a9c5d54e7b8b6a35ca616cc051ae616d45f08a53169614643558d87185a281c5028b911cf63a444aa8b43157627dc6f286231bfd37966838de49cf7294c5a585191ae61aac6c384f515ba2f8458a8255018e30846618ea917021414249858506ae148a616cc051696294c5c88b15063614645038a0515da25545a184731d2230b467f8afb15fe0a5c2c28a1a9b4b2ab46d24ea9949200347544c2d962a281c502881519fe3a0a754ca7d0f523aa26b9cc051d2a2db46b98c051696294c5c88519140e28141578d87114a3c126b9cc051d2a2db44528d729d3f281c5028e9e9ae730145a58a531d2a2db445b8d7317222c543bf8519168e281c5028add18923ac46c38c2d167e25ac4b48c2915f62f943a78afe985b27744ed8c2d163b2c7464d4d73980a3a545b68b91162a1dfc5038a051d222e544b48afb15fe2b745cd4dfb8a6e0dbc6334b958b7e2c543bf8a07140a22dc7168c6716a72bec29b8afe97c325545f04d5796ba278620a8a129e7730145c88b150636281c5028af515c630a41ab858519fe2bec57f8297102a286a571cb4b13222d1c4dc89b70a122f945718ba1169e3cea5f0cc0514a62d2c28c8be11b0e2d0c5618b911d2a2c543bf8a07140a27844ef89db15ba355c4d3806b13fe16d45a98b6d0f8a3ac46b38e6903a62bb44b58c709aaf2b746ab4e519ca22bea6abcc051696294c74a8b910a322f846c38d5716da2d0c5618b1507be26445a38a07140a277c4ed89b9136e2e547428dfb17ca39646148b4f1d46124c48a8e311ec62a1c57d8c9d15fe03e440a8d731d123a425cacc051696294c74a8b910a322f846c38d5716da37ec6028b4b14a63a545c8851917c2361c6ab8b6d16862b0c4ef89db172a294c5a5851916862b0c5258a9713ee2c5437482ed040e2c643118b171b2e004456a8cb71232336a5cacc9d0f8a2e1c5ca8e7b155a0bb47734bab93ee0bb45d54a2b9b620cfc56c4dfb954e294c5a58519168627dc1768bab96322e1c59d800b053228f66d886d719793a262398ab1190d39ee4f38b15113e2d2c4c889b9136e38c45a78e591cf63a247438df29cf7279c4dc89b7041239ea5cacb15113e2d1c6218be51d4630a2621c13d1d5939ee1358df29aaf281c5028eb11aad2f865298b4b0a322d0c56189df13ba276c64d84f10c7a2e1c5868c9d152e2c626abc8b7162a1dfc4528c4899d725a457d4ae3962a227c5038a0515c537fe103853116693b7e5838b4b132226e44db8e92962b30145038a05177e2e42717c96714f638ba684c0ab1435380e2cb85d118913a6e3dd8e9a985b2aac60c4e2d8bde38b2601cabb0c6239a45b7c621190d2ed658389c5168a2cf25b3cb8516ca1462605cbcd167a2c1c4838de9181524a64908929167a3c245838f5b181538665218f529c3f3cd45c78e1e980b301470c8a5316ce) (q (ReplayFast.packedGroup 6 0x3cfe5428f3f1c0139f64c78ab91726384c5b3837516ae2d742848ba117323a545038ec9054239f273dcb4516623b9c0778b870c422fb2502cba1169e2c1c71f8b3d168a2cc40778bed000e2d543fd8e00940f2d3c6c98d19144e3bfc4d28c14962b263c5a78d931a323d0448689151b1616d477f4e9594a62e4c5b2847312aa2d0a721cd191dfd314e4c78abb1726384c5b3837516ae2d742848b991696322459280ef15f32be459e4aa394ba25f46da4b4b85423a22738cb651ce1275e5018b9717213a0e4b989751d05378650a8df916cd291e34f8a471759377652989e3168630bc5808b649d5f24ac7574f57921a3d5a6ecca451bb12f565698af117a938864b98e20986f088461b4c15840e3052518caf114612b3e4888ace9dcf2ab47734a5194a2377248ec91d1bc1319648e8c649baf26b46eb49a39346275a48fc951123d285e50b851896cb2d9428c4c5f954a317a596caf516593bde5428ef693cb26944f249b7914a26da484ca8f12113a2655d8e8894132a145044d179696345a799caa31e653d260de8f489cef028473b4ba78b7e2e9a4dcc51113713ba65238ee89c5325bc7144941879625026a2c90d1a8938d64c68e349a7719846724e939d262c1a512cb85144a1462716c9691c5937ce5d28c1c94a7263c5294b478a6a2b624c8ca7102c62bda735caa11cd53b7e1218bdc9d6332946e649b78dda14140434e61934e39827a2c151134e16547a24c0594e236d262ac7dd0a0a3152506ca0d19612d9e5a58b6696bf2d2c2d78b5f1cce361a617cb4b185d2db65b68c049c27384c60249bd969626f2664cb4b199135265a58d4899af2d2c66b4cd9969633626a5cb4b1a952f765a58d1699972d2c6654d0f9696343a5c2cb4b170930965ee8c2497232e4460249e788c22d2e4c78b4a937324345378ebc96972d2c4dc89e70a122e845a789b71d623b7c77f8991168e37cc5f28d3b15ba314a6f9caa713ce14245d08b4f1dbe3ac477f8b4b132226e44db8df31c8638c43fd8eb700162e1c2988da89be7279c2848ba1169e3b7c7588eff15ba314a4f3cc0513ce3ac46f98e95122a3bfc5a58b5d14a62e4458a8519140e28144dc89b71c4e2da473d8e9109263a8c7398e8d14c2292c52d8aad0ff635cc7768b431586386c79d4d73980a2d2c5c8851903b635cc6c34e69958639a273dcb5d162a3a547588df31c4e2da448a8eff14a639ec4f38aaf122a2c544ef89db137226dc7518e731d1a292c3fd8111193a386e3e2841d170e2d5464b899b1e3d3a566028b4b16ba2d5c5298b911d2a2c540638519140e28146148e1b16da22947828d8716a63a4477c8b9512661ce45b08131073d2e5656a8613168627fc7b24ef995ca24ce6028a07140a2e4474a8e1b16da2d4c7488aaf16ba2d5c1ba89331ca6234c55d8e3716df2e1c5b74b53980a22945c88b150636281c5028b531df22e544a2896915f62bfc5d38297068e304c66d4e1b980a279c5a58eb11be614c477f8edf169e294c5c88b15113e07cc5038a05137226dc70d8d91169630a452985191e2230146148b5d1722281c50289dd16760a643118b4b185227ec5298e1b16ba2c5406389911d0a2b5465e83d10aae34545098d570a0a01ac5b484b504313a1659d82990c4627ec5a58a531c3626447b28d1507a232f24eece910b0a2b7458a80c705ae380c5094f118e3a361a6c8c9951e3e38dc5328aa71d1a3a4472c8a43073230cc6c88c809c0714141ab80869ecb2abc55d8f649be72d2c52985191be6361c70188a51e21380e6028e9516da301458a889f14a62d2c28c8df31b0e380c5a789dd1cb2114c5028b91140e3a146dc8a591b6e29d432180ed15fe2bec7158c291636204c16b89451aae318a4eecaa713ba23cc75b4cb9921a0b6c6354df3980a3a546f98b6d19722c5432182db12c2363c4888c6a9b1f2d7461486330e82284a4b0c8a505b62c543bf8643167e25146354b53940e28145a94df3997237cc38e8c289be7089458a8643122231aa4eecb4b14a6386c58b899496372c5407b890d19dd32e67018b4f19722c6c278843b170e2ea42988f1f13ba279c4dc89b71be5277675b8e58963730144868b5d1d2a2c543218b1b15ba30a458a80c713ba276c64d8ae5114a258258dcb6d0c7e3bd45094df38a220fe41c78df2997324345ae8b150c861d0477a8a129c0730145a58a531d2a14647018b6d19722c6c6c7871d1b0d2c6e56e8c529b1f2d2c4c889b9136e363a65cccb90a622d2c6148a53132214644dc89b71c8638c43fd8b1b170e1cf464989bb1ca1324e4db8b4b132226e47218e31155a1fec5ae8b1519262a1c7138b6899732b746294e03980a2d2c5298b91132214644ee89db137226dc7018cb914a62d2c4c88519137226dc728890d16ba2c5432187411dea284a65ccadd121a2c543218c6a9c0730a4298815512d6314c7018e431b0e38c44dd87fb16362e1c2788c9a9ca3363c6c34e43969626444dc89b7096215f47214ee194e61ff47704d7386ae35cc2c28e509bd708846d84f3b93be276c5258a49193a2da273dcb151696146455e8abb16d22d0c524819d19b538267048c869e2330145c88a07140a3c424b0c49310c535ce5038a05102a233c7414c53921a2c543218c6a93772d7458a8b4b132226e44db8ea31c4e38c40ed8b689ca32c5418d8a07140a) (ReplayFast.packedGroup 6 0x2d1459e8a41164932164c7846917222f8c5388f431c360dd45ab8b5d0a12396c6dc8b31168a39524edc46917222f8c57d8a7914e23d0c53a89da941b24c42348b9117c63d0c66e8b87060e1cf459d83190a620ea450687fb089631347248c9119622a6c54386f7190a10940168bbf14023732506c46917222f8c7a1898f178a29c42988a75075224c470d837516ae2d742848b9108d228344c78a71075224c44838e1b06ea2d5c5ae850917262e644828e1301da264414b84e5023e10e438b8d3d1a7e35ec5228ae9191e34c46588a7d06b62cc45a28b3d1caa2c947958dd8941b275c5cb8afb14f2276c72d8db91caa2d14598835b141a32b266ec99514a629c453a8b9316ca2e44234895516860bb45b68cdd14e229d4076899117aa0ab421c871713b625146c18d7b14c234944ef8347174d33764eb8afb14f238b44b489db1aa603dc6da4a5f94ea03dc0b08d5318cd276e5268907120a384c08f84390e2e34f46bd8a451a62276a4e4ca531e32260c2988a8d14ea0ea44c58b9316ca2e4455789a3132a0c645c38b7b178a2d3476b8b6d16ea272452f8cdd156a275c55c80ed06de24945a189591eca24644e3846b1e0201ac5a38d8715162ae45018aaf132a2e1c310873d0632351c3fd844b189a392c0258ba519112a2e5458cd31bb60d6c6568cb115e62ba469f8c5b023e25d46db4919931e2e4c4c18ed716da29d42988f1913462abc4ca8319162e2e445ba8a5f19ba275c1b780ed156a2d344e48b870e7a2f1454683a91c360dd45ab851b19a2270c16a89191b16274c5c78207160a2e5464880310a8e357456b8cf69e03263c70d837516ae362c7268c151e0124965c989831dae2db453a85311e32268c557899506322e445ba8a5f19ba275c1b780ed12ce2f546338a5d10b2184c5274cdd969a0ea44988b9108d22efc57d805712d2146c4a18d53116e319a6a9ca4d120e2414709858110b234f44898c0894bf268c5578995170e18845c98b9114be263c2f68aef13063c6455789a3132a0c645a68b931dae2db44e48b9116ea2c5c5c3873d178a2a3470d837516ae2ad44eb8cd101da24646c589d3171e081c5ca82ad1b062b744ef4a5f977e282c7388abb19112e565908b451262396c6db8b051526395248cc9191726260c76b8b6d134e294c5c98b9116ea24c44838b65120a384c5ca8a5f05b6354c66f8a4519b9297e4c78b931732386c1ba8b5716ba14245d08b4f1dfe38fc5228b9116ea268c5578995170e1cf452f898f14a6241c5c98b991c360dd45ab8b5d0a122e845a78d9316ca082442b8d871c9e249468c4a5f9b6e28fc1564925889624924e4c98f17222dd42988a75075224c452689071c360dd45ab89051c2611a44a489c9139a3d5428d8aef18ce160442c85151a7a35744898c0901ee36dc1c78a5f182a3c0457d8a011b153d564c789cd1c360dd45ab8b9100ae2efc60a8a011b1639347804ed793462abc4ca8319169a14c41d48b9118b227244fc8bb9177d31664d18aaf132a2cec14c8b870c42188c6838b93172232f41218bbf1ce23b1c55c8f65190e15fc0338ab69e33263c70d837516ae2e4c5c8846915da3c645a28b21171e362c4528b6d13f60d5c5f18e370c462cec14c8cbd04862efc7388ec70afe3d9278cca53130624c470d837516ae2e4c5b28b99167a25dc78c8d8b114a2db462c8913160e2e4473f82091dae16d47aa8efe98b31c746c34f19931e294c4c1893117262e644bb8a4512262cf45768e1b06ea2d945c888a516da3c644c78b8f130624c45c98b9912ee2cf4726838f18b22a8c7898a6f160a392c5924f199e0237fc1038b870e7a13d42da8c2317461aac6c38e7f041210547958b2508962ab478c8c6f053a382a795c85d1e56310a551c913071e2a8c4878db311823aea549c2d516222a4c7994ed7922618ec6a78ed69307263c70d837516ae38d45a289c5131e260c4c4898b172633245c38e35168a386c1ba8b5716ba14245d08b4f173214c46ff8e6b1e3e3bb45988e31121a3d3c7a34983931e26244c58b9319922e1c70d837516ae2e645ae850917422d3c4838b91120a384c23489830e2e35d429889a31e3e2f8c7188a710732290c7228be910ae279a4c1c98f1726386c1ba8b5716ba142471a8b451732387c6c58989131633244c18e5b16620b7c5c38ba1169e2a8478f8b191c623bb42888eac975702045d54b1f8dae0cfc58f8cbc93472e4c4698e709acf27ec4e88b93166e32f42f68e71198a01ec6284bcf8486397c5e78cbc9a6334c45368e1300620f0c6478a5514f2307c5db4d6d9ada359c0e98555134533a64ff8ac31b293cf61768e70921f29141c7890f1722348c7988f3d1a4e3b5c4c08e7f1b753b5e46085d914ea384c6dc8db71dae33a2551c2ad17fe3cf421c498394a62e4c5b28b911cfe2dd46c3871d16d9297e53a8939126e34a452f898315452d1e55f83f514022ad455788d31d8e372c3118b4719893c161358e8693b7319469649df916e312279dc44b17653a2e52282091d15386e5c98e1316cd388e7118a52985f2c044aa8c2e9ddb3bfc4c68e929ae72db450b8b0117092d465a88e929ce339c4529497b92f62efc5c84975920e24144ba826b0412337a58acb1515ba39d2746cb4f1b2634643558efe96df24bc7498e311dfe0a845b78ee69ce732243108b871329))))) (q (q (q (ReplayFast.packedGroup 6 0x393477f8b091e563d027a7c98f130626c46c48b8f0a6226a43648f19055e3d3a6c4c98f14a6260c70d837516ae2d745c98b651b1627645f28d891b0e2e4c53f871d16d929fe4c78a7f0d9226a449789071726386c1ba8b5716ba14245c88b99120a384c23488a516ea22dc6758b9116ea22941568d8315ba277a675ce5b19d629945388be315763b2c55d89ff0d9226a47638dcb0c4635b44f78e369d972efc57d896918ce160469e8ecb167a2d1459889a301de39ca675cb9116ea11a46da8af70f6a275c6758a5e94ff2e4c7384ecb8f6a2c1c6da8c331d0e299459283f905423b2c32e8efe9b13263c4978d8917262e4473f8e1b06ea2d5c6c58cc31362241c5cc89051c2629fc5c88e7f04d63a1c1568d8317262e4473f846919f231ec6a78b6d0b0a37126a7c2ad1b062e4c5c88e7f08d23dc45f18c7b1a9e2db253fc9e91a5624b421c8063188629fc504890d0e8a3b52795ca431e55328e48681010e8a3172504cb071dfe1ba45044cf997262e4423488a506ae2db46e2cbe31a9f27ec62c4c7b88ca277a6dece131b7a31ec5db4f718e2e35ec08f8e1314e2286c6548a79052e2eda504cb07164a282477f4a7f9c360dd45c8846915ce0e3442a8afb187e29fc1888a491ee136265c88e7f120e2414709863b1b12353c78249d994a6386c1ba8b571b16330c4d88b9316ca2e645908f27168a2f344ec8eff121a3714364885519f2361a6e2c9b10a62386c1ba8b571b1627647a78f1f170e2a144d48dc499f330fc5fb8f3111813b6e5c98b911c2611a476d8b6d13f631645f188cf102a33e27a7c98f17262e647938eff121a2c845a28bcd1c360dd47098b271e9e2dc278cca851dba3c7a4ecca531c360dd45ab8b931b162d944ec8cc31c360dd45ab8d8b0dd23c645c98b9913622c845a28bcd1946330c70d837516ae362c3748f1917262e644d88b21168a2f344d48b9108d22b9c1c6885515f630fc18884b51782018c6ad8b09182a2c9c53280db1901328e5048b2710ba036c65180db10ba0c445d78311172211a46c18a3f128a2ec45c989d70b6a2db4452846514612ec657d8a7f128a2e4c709870d17820f8c42285b5165e3b6c5b64baf8a7220ec2b48c81180229743b6891f175d328e61f8ca31b062ec40358e709763294c54489b117262e643748a09164e2c845a28bcd040e14c442e8e1317622e442348a6514e62c645f18623157a342c5868ca7193d2ec65f483b71762294c5c98b651c26188c5998b430b6a2db456e88a51d712ec66ff8da915da2a8458285b50dce123c5b68add1d722ec2651cb911c3611a429c8c811c3230045328a73160a1db458c8be318622e1c4d18281157a200c65149d9855e361a75cc9671d71329e653880313b1328e3108ca29e33386c1ba8b931732290c5248b27187e21545044983931e2e4c5cc8e1b06ea2d5c5ae89831e3228644e28be5176a29ac5828e4b14a629ac5c98b051a6e3bfc1ad82d512622e645a28977148a244c70d837516ae362c661890316ca2e442348b271bfa32347ac8a5312062e4c4ab8ed714a62a8452289131c360dd45c98b650c460c645e28a33152a3d4456a806b1a4a35f461f88c119da32e477a829d16da2e8c31f8d869ea3294c4ff895712063d446cb8cb919e93b5e73589ef05da3d4465c8b6c9eb32d0c3098d251182192465c8f5916da29cc76b4e418ff6390267ac2ed16d934de70d837516ae362c4d38aa1182929ae4988b9317322d144bb89131c360dd45ab8d8b198629ac2258e1b06ea2d5c6c58cc307522e4c29887fb1e3e0c646488ad719ba3bfc69b80310a623c7c5c3873d0ff62ab45648e1b06ea0b6c45b8cf51e6230fc5438a2299eb22945c882d310b2172467a8671010e2ff41e18171062232ca69bcb6d1986386c1ba890515ba16d416b8eff1746243477a87030bb234dc69c8bbd18a929ae5c98b99164e39c45a28a5314d624c45c98b9912ee386c1ba8b65172227245b688a5116e32ec77f82af1b0e2b742f28bfd10ba2e8c03e8d77136d33764d38f02990b29ac4988b93173225dc5228b9108d237f465d8c8116da0e6476bced717c532ee522891317262e6416d8dfd19762fd463549c993fe29145c98b91173211a462c85b517c63bfc1cc8dfd191a320257ccaf916493c664c789831262386c1ba8b5717262e445cc84691e3227245f18f43190a33747808b87162e1cf44e9898312623c644e48c851722276c4c189311e3211a45c889c917c63d0c6428cdd170e1cf44c887171af60a5c50d8ae5191e1fec2258c4c991f3c642348b9113922f8c4c8811f1e861c5c6bd8905130624c44838e131a7a34c46ba8c85191e0b545064c8f931e386c1ba8b5716ba14245c98b99191d276e5cb80571419274e6c589d3171e2c845a2897713b6275c4c8811f0e2e35d46bd8d31052e290450d8b2715ca303a4edc46917222f8c5388f4312622efc4ed8b7d1caa36e2780c98312623c644e48c8517223d0c7808469172227245f18f431e32260c5068a5314e22a34498890717262d945c889051c262b4402b846b1eaa36d45df8b97023e0ab421c8717156a34f46c18d7b19a2244c5228b17132a34944aa82971686286c176834713be2db2642c98f08d22e4c5c88be31e86241c70d837516ae2d742848b99120a384c5508aad190a047c38b8d3d1aea35ec6988c8f9662) (ReplayFast.packedGroup 6 0x27e41768995170e2cec00582991b621b5c65e499f9306124c48a8abf13f2386c1ba8b9316ca24144cf8d87075e380c5b984550a2e2b9c7348dca9a7b361c4cfcadd0c7e380c5d14ca99952261c63b4a519306124c56e8862935b260c48a84931a493c865248c3a93d32e4c5ea8b6d17262d942c28d87003610141cc8ae513f2275c5cc8e1b06ea2d5c5ae850917422d3c6c98a9d164a34645938b8f198630fc618879914a6183c31e8b9317322cf45a28b650b0a361c57289831c360dd45ab8eb71936271426b86ab132227a477f82ad17fe363254eca8d172627e45cc8aad153a330c3fd8b891c3e380439e8b871e412a7655a8e1b06ea30fc6188ac10f32294c5438dcd1b9e052c54e89ad14a200f464c4d6f9342267c6b74a5395821e645b14bd59726275c4c18b65172211a44b5836f17aa294c5f1853718ce01f46bd8d3d1b0e354c5d38c8d930625ac5c989d706de14dc63385150b02386c1ba8b5716ba2e646468d5f130625ac4eb836f0a6e319c76d88589abf2f945da8b051abe0e642028aa11dfe2c9c61f87311e361cf45c3815917e13b6e4c18b931c360dd45b28405187e2b043cc8a4f168627f45b1860f1d6d293e53d8181149d357e4c189070926357a646c98317262e646618b8f1366286458289070926357c0ac8aa71dfe3064103800b170e37ba6a9c98312d60dbc29b8c6700fa35ec69885809a7b260c4b589d706de11a45c88a5317c614dc6338581120a384c69e89d708d22e445298be31306221c48b8921129625ac1b7853718ce01f46bd858110b229146a98d27052e2e9c14780f71a7d34f64838d3d10d615cc14b8d3e94a72abc5b8cab913462dc46438ae513ae260c4b5867b092628c403e8d7710c52dc63108b87134638da6afcd59130624544828e131b1a32e469e89351abd2f560768bd4931f263c5b84e1f931e387a5dac98f176927164c789c493d3263c4f44c8b931e322a4d9c98f13653cd64c78f349e83263c7a04adf931e26bc56f4bbb9776294a614c98f1851361e6c38a5296bb263c5ae4cd5931e33525efc98f17bd34564c78d1496872d0c5294d89931e254c4a68ded18512e3e4c78b8e9433263c50c4acd94022d8a4c1cacd13053afe0a88dae93e32f443db8bca93b32c845a289769307260c553898f14a627644d889831726386c1ba8b5716ba14245d08b4f16ca2e644f88d871d7e362403c87fd1c7e32326c4c98f14a63afc5c98b6513e2361c6c489d91362260c5cc8e1b06ea2d5c5ae850917422d3c6c98a271a321984646cde91dfd3afe529898f1d7e002c5c38c8d17262d944f88d871b1227644d889071732386c1ba8b5716ba14245d08b4f1b262e4423489951b8e2bb44d18be31db624c44838b91120a384c2348a43010229cc64083b7102e1a1c69e8d511226349c0588afb176e359c5d54edb944e393c48985850e8a31ac2ec863b00aa2ffc6a88d771db6021c61bc96514353afe4c189d902a22fea646ca53131e2e4c5b289f11b0e36244c189d902a224c470d837516ae2e646c58b8f16422c9c5a28977181632345c3800b1b61323603c8a43172211a44ca89a317c621746468ebe93e3263c6c4898313b205441d4893113622e4c5cc8b5b001623cc1878b871aca28ec4f8898313b205445ad800b170e2ea41d48e1b06ea2d5c5c98b911b1614c46d489931d8a10945df8a0107ea373455f8e7093e32e3c5908b27168a14c44ca8da912ee302c4d189931bfa3b1421289f1186e2c146468c849b13260c5e489d89acf260c5c98b9108d220542378be316da2ae474a8d6693b3263c70d837516ae27645c78d8b1986260c4838b9317322d742848ba1169e364c5c88469154e14c46c48b8715b22c6478f8da915da268c5f18f69131e260c5698b931c360dd45ab8b5d0a122e845a78b991c2616146518a4316e229cc5838e9313d224bc5f483b7102e1a1c6ba8d511a461b8c60d88cf102a2eda60dc0db14e6306c6548a791b79328e4c78585120e2e4c5cc8e1b06ea2d5c5ae850917422d3c6c98b251c9e27a43a28ca30bb218ec02a8bff1aa235dc76d8a1b12ca021a7b4cf69131e2e4c4c18ad31c360dd45ab8b5d0a122e845a78b991c26290c5b8839914e62c1c74989e9125e2ca45f4860f102e1a1c7a58d511a42348c61f831114fa306c6df8bac9ed338c45928e4f165227a4486860f1e9630fc79888c11dea2cac5d182d716d936260058eb7130536fe4c08dbe96533adc4c149d993062e4c5cc8b21168a2a9c71a8bcd13b23d6c4948b29170e002c6c48f691ec201546ba8e19160a08845ad4d89931e260c6208f409653263c5c98b9916422d144c18bcd125238d44ec8531154e2e442348b2915b23d044d18a431ec22f8c02a8a73073235d45f44d139bae344a4c1ca53131e2e4c5cc8983136236245c78b21168a2f3450c89b316ca2e44795898f130626c46c48b8f14322e4c5cc8b21168a2f344d98e1b06ea3d3c6118a0901b2270461f8a491e92263c524831117262e644c189b11b122e3c5908b45179a28644868bf515f93d2677f8f03182a3d045508f49160928264c78f4f1846260c4d88d89171e28642988b9317322c845a28bcd167a26cc70d8375172228245218c331cda0ab436c8bff187e3d845448eff0dd2081c4f24a099e82282478c8e4d139a3d0c5ba8c5916d93cae6c38e7f04d6)) (q (ReplayFast.packedGroup 6 0x3a546734a9d953a241c21c8983120a384c51187b5125a337c52689151a652be670d837516ae2d742848b9317322ac45528af899cf2a744838439130624147098ce7186637246704ce7953a241c53a8b9113062414709846919ce244458a80ed0f6a275c66f8afb149a25bc07b8d54962b2c545c98b6519c62e746c38439144633b47384d3394ea260c70980ed01ee34cc67e4b1599ce2e4c6718a9d11822e6470d837516ae2d742848ba1169e2c547034ce797262d946718b9d1b0e339c70d837516ae2d742848ba1153a10e45cc8d7d0f6a36cc5118a65140e28161508d7d12622e4c70d837516ae2d742848ba1169e2e445cc86ab1dfe3bb45028bbf04d239f26becb931c360dd45ab8b5d0a122e845a78b991bce1aac77f4b9d953a241c21c8b91130624147098e7f1e0a36e46db892d14ba03b45ce4ce399ce2a7421c8b931c360dd45ab8b5d0a122e845a78b6517222e646718d7d153a339c6718b931c360dd45ab8b5d0a122e8426d843917322bac02187b514462abc5038ced1ce135f66c38e7f1e0a379c4bb8e071dfe2d144c4898b16622ab44ca8b871c962c246644a23972211a45f18f431809338e5c98e1b06ea2d5c5ae850917422d3c4838b9913062414709891107f225dc6718e07168a2cc455689950ff617045c3873d1446124c5258d7c99cf339c5c98b910872396c7a18b6512aa2d0c55d80311bc6361c5348f1306a22a7426d872d1c360dd45ab8b5d0a122e845a78b991ce6273c6768e069ce72abc021893b1ce62bcc50f4ce788723c4c5c98b651bc6361c54e8e1b06ea2d5c5ae850917422d3c5cc8c330a22379c3558efe953b10e45c98e1b06ea2d5c5ae850917422d945c88b99153a3d0c5ba8e7f16da361c6738f1310ae0e3c7388d8516963a32673cb9317222a747a18b7516da2d9473f8d8719ce215c1c78aaf143a2efc7388aaf1d2a36146294ce797262e447a18b7516da2d9473f8d871182386c1ba8b5716ba14245d08b991306339c5378e711b0a2d2c5e38e8c99cf2e447a18b751cfe2bd44c189170a3a10e453a8c390cd6153c4be8ce69b0b2aec74a862109322cdc38e8d8499db0a8474a8abb1d12188424c871d166e3612673ca4d148a339c6768c6514c52a76497885908722e4c70d837516ae2d742848ba1169e2d945c88b9908d2396c6088d871c52215c1c78a9d1b6a2bdc56889d7172e2bec73d8a9d126a24e44918a751722260c2348ccd17c629e46818ddf149a358273dce351dda38c473d8b931c5a1aac5b64e7b97c60a8470d837516ae2d7428489a31cf53336212893512720e3c4908e1b06ea2d5c5ae8509199a2d145908b31171e2a944d18cc301de260c4b78e1b06ea35346448a67157a2cbc61f8187108a26b2666cb9317322cf472a8b0705423bfc2258411199a303a54ec93512720e3c42b892f12422e4c5c88b99130611a452e8a6514e22f8c54e846917262e445388be314ca0e3c42b898313ae28745b6896b06de2b746394a9d977e2bec4b78b2f030e211454e8b3d179a39545838b7d1dfd2a765c98e1b06ea2d5c5ae850917422d3c5cc8b4516422cc44d18b8f01de2a743108b871a9a3bb47738e30953b330c70d83751306322455e89ad187d353646180071a9a056454e49ad8622388254ec35b195932362348b93172229c45f18a6517322cf472a8b0705423bfc6438c0f16aa001a50ecab91726386c1ba8b5716ba14245d08b4f17323a545b78e8d05422e22714cb91130611a46dc8db71c5203b44eb8afa9823260c7098887041230425ecc61700222f1451b8a9293bf2e444c1867b114a2dd44ef4b398cba1ba44d28cb69b0b2e444fb8cbd1bca090c5298bbe9b0327dc1ba8c3f18622b0c0e78c9b09e218f459b8b0d197a27bc64f4d7f9306124c48a8469172227a44eb8afb12de0d5c6bf8d811b0a2ce41ab898308d22e444f489d715f625bc2498d851b0235fc48a8bd917262d944c18493186e361c1ab8d831afe19c42348b93172227a44eb8afb13020d5c4b18c490e3a2db25ecc45517b214143384b398a2e2ce45ec4c3788d22e444f489d715f629e44c1896f06ae233c2c283af0b5234a41698641186e148a4f4c35713062e4c4f4897b143a2e4c5b285851b0e006c202839915ca25ec6468b431c360dd45ab8b99153a2c9459e89ad168a39a421e89c51aba26424f4cb6d12d637ec03e8d7b13d22e9a76dcbe5164d32365c989571ce126b65c98b9116ca26b42c28d8712f625545a189fd13d22db400d840507322b941ab8af51c360dd45ab8b5d0a122e641768e69153a2c945938b3d171e2f945a28cc313223d0c61f811f1a62294c59886231cd527a65c98b650b0a361c4bd8357130625ac4f48a7114da32324d6ca1d12f5294611783d11979293e4b68a4e943b0d5c50e87e71afe294250eca1d13ae0d5c4c18493195229844d682d315ba218a50ec983092624541ab8a5b15ba28724f4cb9317aa2db44f48b9313ae3b6c5b2898314f62d0c7348b9316ca260c4eb8a7b16862afc17689f91c360dd45ab8b5d173228645f28cc31a7a348468d8d1d1aa61f9c6bf8dc9133e2c9c61f8aad1e42357c4ca4edb95ea2e444c88f431ee1357e5738b630c45354e4c18493122a275c6548a611a4934f64eb829705a6190450d8b9313ae386c1ba8b65102a34f253dca7b149e19046544e69954e) (q (ReplayFast.packedGroup 6 0x2aec7384d7b972634bc5b68d7b1a3a11a45c88be31dc60b4c57d89e89a3b286468e8aa71cfd2bee4c18add06ae124c1cc886293d3260c2348b9317222f8c4f48afb14f225bc5b28edb1b0e16a44678d0115ba35fa76dcd7b1db62e4c6978b6d1a3a330c77188c1130624546bd8e1b06ea2d5c5cc8995170e002c60c8bb51de53b6e70d837516ae2d745c98b99155a2a9c76d4ef38d563bcc77f4d1d97263cf2771c46917262e445f189e9177e34bc5b68d7b1c360dd45ab8b5d17323b8c68e8d25130534765938be5154e34744fb82ed179d34765c98e709a4b290c48a84931a4933a60358ce89dc72e4c5b2898308d22e445f189e915f63b8c6c38d1d1492386c1ba8905120e384c5228d2b126235dc6618c3f03b6262c4c48d2f16da1fec5568357149e2d0c1768da50c462e1c6858b0d1a1e1cf406c8b789aef2e4c6978b6d1af628645548d771ce134764c18915092634926bbc2ed1cfd275e63b8965073d3b8e4b78ee293d327a44eb4c118f322ada51ecc511b2e002c26e8a3c9a5f260c697885912d619ec45288b7167d34be4528d2e9cff26545c3800b1d6d34be6978add1cfe01f46088d771a3a346c4c1896b120a2ddc28b8b730a0a19c2697cd2f130625ac45b8c669a5f22942348b911a5e14dc5f1897b17aa29945b84d2f9c2634bc4c089830cf6229445b8beb00fa35dc6f64c11922a260a6f6cd1d1a36260c4828b771cfe37b45b985050ce139fe24989829907036c42e8c829af72e4c5c889831af639fc60882ad1b06288c6bd8a9d120e260c4828e13122e35740478a231af62a7468e8d1b130624141358c6d04ce2dcc56e849316ee37b2636ca23172235ec73f8add18d9245e6958917041229146934d839b062db445b8b8a98232e446bd8e7f153a241c4828e131e0a30446954a2394463a545c88d7b1cfe2a744838983120a384c2348ae70b521cd44438afb1a5e34ac4fc8ec901da15cc782826b1d5e137424c811f15ca2fb45798d3f15de32f2511cb911af639fc54e890713062414709846917c6288c6ae8f431a561ed476785a91a5e15cc6824ecf9af62e4473f846917c6241c51187b51aba2a7476785731a0b139414b8d049d9f2e444c18e1313ae3b3c6974f439af62a744c18917110e08245228d269af72a746bd8983122e29142498d249af72e4c5b28d87153a241c70d837516ae2d742848ba117222e644c189051c2634ac4988d7b1e862dd45b68ce7172624446768e70922324144838a9d1c2634ac70d83750f6a260c488810117ce2abc74a8f41198626545c386211a3e321c3188f31187d339e6738a07186637241564a07955e281a6bdc90717262d946c38c731af5347e68f8d211c360dd45c8898308d22af455c8c3f15f600345248e2099cf3a5470d837516ae2d742848ba1169e2ac41508ce7000e2d5479f86ab1dd931ce5c98c7316da24144838a9d1c2634ac5cc89831dca2be45028e95120a241c7098d2b1262386c1ba8b91130611a41568d5d1b922abc7468afb12de25044ef8c3f0c62321c3108b871329281666189b30d563bfa57cc983120a241c54e8e131a563b945c98c7316da3a5470d837516ae2d742848ba11732396c6198af9140a281a746c98b13122e4c5cc8e1b06ea2d5c5ae850917422abc74a89f91d1a339c0038499137a09a47634ee58f6a244411283f91dca2f5c6db4bff84d2372a6bdc46917222f8c6bd898312de2a7470989e91a5d35ee51187171af60ab45ff846917262e445f18b651b0e31cc5b68a9d1732386c1ba8b5716ba14245d08b4f1b26260c69489311c3a248454e8d2312e224e46e08a9d1d82260a49cc7b51aba2a7468e8d1b1306241427282971a0a195c5b98939122a2b741074e1d93ae387457383571b9236345278f7116862b943558eed1c862e4423489e913ae2bec1ab8981186e006c6844c3788d22e4c5c889e913ae2bec4c0898307962d942498c371b0e2a145cb83571732386c1218d8119862e3c4d98eff1b1a17646988b050ff62ab42e081591b522e1c39e8c4c9a53288c2348b9117c62a744828e131a5627a45c889831c26275c697854f1c3924e65bb8982944711a45c88be314e22a744c189051c26288c4c88db90f6a34bc695896f14f224e46944c73953a2e444c189051c2611a44b58c730a2a360c6ae8e8717c6288c4c887b51a5e29e4680854f120e34aa743cc730a2a357454e89051c26241c7438c730a2a3024526890713462abc6ae8e5b130625ac54e89051c2631944c5898913462abc4988c3316de0a84673800716aa3cfc4de4b6f97262e6470d837516ae2d742848ba1169e364c7188d191dfe269460a4c659a5629146328add17262e6470d837516ae2d742848ba1169e364c48389051c2634ac42b8e4f1272260c48a89a3155e34745c8846914ba34a457d8ab916de32345a28b3102b2369c2498d590c45319642b8581172614546ae8e5b18ca2a7453a8e1b06ea2d5c5ae850917422d3c5c88b991c2636d457b8d2d15a22e5c6978a67199a2dba743ce871c5234aa6acc39507ea2b32604ca9d149a260c4b58a75122a302448389051c2605546ac838f07f234aa6accd5d1ab2318c2668db698e7260c4b588b715ba31ca4efce1b06ea2e444c1846914ce2af455c8c3f15f60f2c6944a9d97262a745b6885913bd339e1508b93190e2aec7384a9d953a) (ReplayFast.packedGroup 6 0x3102500c38d135230645008ef10c1d280650089a9071a3ac25c9ca1716ca31243bf8b92936b27bc4da49e9954e27a44c68adf154e3b6a56fce3711a6206c5ef49e9861e306276dcb87001630627a9ca4301b63d4a6d1c9851b453ce64a5864318d632bc67286f519de1d1479c4bff931a12c42be89769e3b29244868f1c9c032aa47008c4d089638d2507caa918313bbe3bf864305b63bba6b4c81515fd275e1ab831b018e20dc53e840513ad2ece4c68a4d1a5e190c7848b3d1296244c5838eff1bfa33bc37a8cae97e7311c4798a37181e2f441d4800b17e61edc32e8f45196e27344e3844b176635a45d48ef702a20ea47478531141d32765af88cf1dee2892664ccc316ae30fc71c8d8b14fa291a75fc9fd04d22d8a6e8c98b1312002c6e88ebf1532332464e8cd713fa2ffa6e8c00b183130ae098808699532d946c34be386ea2d5c4e24c9f95762abc7b288d3132a188c5c38b63193e188464380671bc9327e1608acc937f26fc1ca4cb59a5e227c5e18a1513222bfa4dfc4e70cc92a7e5ae85089723280c5814e819a5e1dfc7404e839d062e42748ce9117213a7674e8b90973f2e7c5c84df79bee2e426fccdf9172128b65168b909d4f01e47534ab9957228041fa8dca9bd72a7c6f54e978a9e29e474b4ca59352344269acd2f0c86263459e8bcd160e34d459249298dd232da605c9291815326e0358d96971b3c8c5848b87135d24fe49f8db8963b2ac40888c86927f24fc6da4d359ec23bfa70ac57915993b362e082211c2a3b324ccc65d150a269460c800b11e62fcc51b8999196d28ee51d807b041634d251dccd1198a36642bf8dca97b734bc44f8c3297072e145c18bdb17362bfa4d5cd2f113e29bc42b8ce5130236e259bca43016201e44898ce497d72a940778c889d133a240888ab69c3722dc70d877f17d535ae3108d6b166e12646178abb13ee11cc65e8c5104863a3c5298ab692e72d5c1ba8e7f12e6378460ecaab185e2aec4e88a8f1832183c4798b0f1472307464382810f7a27ac6898e8f13563b1c4c482691476332a6f0cde11721327622f8dae94773afc0a8830f075228ea4b9cb5706ea30bc73f8973193a2c745018abf13fa09a45b18dcf1b9a183c30d863d09ba2e3464d836316ae0dd46178e1b063632946d78c19135226944df8a65196a1b5c65e8aed13de327c5b48a7d17c62e0c57f840519512c7664e89731cfe2d5c1ba8e8f144a073c58e80d9193610ec22f8ba91b5d2c765f18b68993b25cc5ab8375193a2da458e8c9d16d22d5c1ba8e7f185630bc4fe8abf151e35ac6e88b87185e27f455f8a031db62a9c17689e9108e19a46e68adf15ce28bc5248b4f187637c2517caf5145e14c46e38f1f132e264c7718c9504e6135c7184dd1982231445d48ab707ea37444c58d489857002c5538c18963b28945f1caf5172210145f149af9312262c6644c3b9c36095461d8c289db730bc4fe8abf151e0fd44c18dd10c1e262c6a44c9d96ae0dd46178a8f1cfe2b0c64e89731cfe2d5c1ba8e1b0efe28bc50181cf144a2c0c76d8b6d135e2c7458787e5185526be22f88b7163a2c3c4d78b4f179e2e824d7ce5d0752072c6674c9d9d1e27f43cc8dcd1b9637446e78b8d1752274475f89e9152e32744d78d6e9a93274475f8d6f9ade35224f4cba918312f3e2848beb97d630a258ecaa71cbd25ce5ab83751cfe386c3bf897312f22e147478b1d080a2f3c57a8a4913d12c765b48edb1c5a285a76dc1cf08be3b6c06c8b1d1b5d3b6e61781cf0e3a117c12189f71586274454786ab1db6002c307830f166e2a0c5868cbd1a2227bc4d082e31942343c0e58cb09db7117c6d74ca1935e26ac6504bcf985e386c5718d7313ee25e47478a79063626044af8a6505da2f3a73fcb5706ea2e4470d831b15ca0b2c39c840704262da45f18c2f16ce285453e8e7f12f22b8c7478d7313ee3b6c680898112be2994121845f179e397c576830f14362bcc6274d018e722b9452489e89db7386c18d8b9117c62d9c50a8a7d15f62b8c6b989f7184e0bb476d898114920c447864edb94fa386c18d8a2f12be29945368a73163e2c941218b3d197a2d140eb8b310122313a73fcb6916ae0dd45728b9117c62e145128bdb1dc60bb46b149e997222f8c5b383111e192bee538801f12bd358e4fe8abf0e3a164c6e78d63156e3662771ce1b06363a3c4bc8d7317222f8c5b38b83142a2e9c57f4be3949228b268eca89150e289a5dfcad500d62da42028c4a93072afc1fa8b62982327f40e38dcd1b2a0fd46084f2d88ca11bc6244e8f97223a0c5b38a251d1e2f0a617cc2f1ce13a565ae8b5706ea386c0638ae5054204445af8b6906221d144314f139a5e227c789499b931626247008c4d0896266c68786231b513c3e4d486c91e3135ee4c68b3d13622f34702890d0c862e141ba8d7b1b0e3d8457e893d164a3c3c74a8a189e1f2a145ab890d044a362c7878f2c9d2b2aa42988f1f170e002c60c4f2d8d9226a46ea814b1e5a330c61f81db155a3cfa6bdc98d13622f34486864317ed3cb67968a189a5f2e4c6978b6d1af63a544c18bbf13f22abc4ca8623170e341c76486211ce2144c68e8f6500ce2ada5dfcb91177e2f8c5c98d2f16da35ec74a8e7113ee090c65e4be39af62abc14c8b3b172634bc5b68d7b1d2a265268ecb931a5e2db46bd8e95190e)))) (q (q (ReplayFast.packedGroup 6 0x3c12745ce8b1a5d2b8e5718d2e9d533b8c7544f159e2a34ba605c98d1815310e5178c42931f26344c74d6f9ade2e9a73cc98d1cf1380e6f88e029c5b2f3c7164eb1945e3ac44ce4cb99d6232e24dcc9b91a5d322e4c68c8a9d372f3c74d4de3945e378a774cee91a5d290656f8a409bfb26346fe4acf9d622b3a57eceb115f93d867588f609b1b3ac46c64ef59d623bd2718c98d1c6135166a28d2e9bcf26346f34f5f9d623d7a7abcf571a5d3af675e8d2e9da728bc7694997932e2b6a750cea11a5d3a8e7518d2e9db32f3c76c4e77932e39da759ceb11d6539d67588e749c3f33fc6974eab9d5634ba72ec98d1cb93ab65178eac99b7336c69749c39c4e34ba672cce51a5d2e065c08cc2987f30fc6614af7945e2bda61cca2f1871307e6c58920979b26345e64cd5931a335268ac98d1a2933ce6798d2e9c232f3c70889209db73b6c60f4db39746330a5b5c98d16d52cf64c68b3c9b2726346c94c95931a38fa703c98d1c0d391656f8e44988b37c46224be995be2fa26c4cc3b1b11389661d8e2499df33bc6974e399c72248271dc9211c7634ba5fbceb117ed24f6758893c92bf35bc4af4c139ade304a518cbcf1461303661d8c0c97372f3c5cd4bc19dc62f0250fcedb143d330664a8cc0995f3ac46574db5945e36d2603cedb180d286e6b78a1a975b3b8c5d64c0195be3002640cadf190131fe6a48c7e949f352463e4c799dc631e2625cee3189531de6b78c76971f37c40434a199be20e7a6bccdf110c5247e6f8821898e32f3c6384c6b9d6231aa5b9cc3b0729254e6f8867098932f3c6244c67979e319a59fcbcf167d31767588c5c96573ac45954c57914a14143768bcf132e2cfc4b48a25129e254c62b4e639a5e2b743558eff121a398a5becb7d171926fe4fe8c2e997f2f3c1b7874f18cd3a5e6978af5196a2e4400f8e9697c326344fb8d1499b3090c66c4c25948629146124cc788961fec66349f993f2395a482cee31876292448a8905150223d44b6842b17c2199465f89bf101e2dcc6bc891e94bb3b8c52e8a5b175926ce6b78a7d080a0d5c63b4b49969234ba661ccc3124137d66fa86dd16d92486517898d12422b444d98a19171e293c6d989c3131a24844d982d51542387c4d28c1493872c144e189a5164d270e70f893100ae270c59389cd134e3bf45c38b3b162e1cf466c8207126236e45c48e491a823bdc2c98dce9b7339545908b449dfb3c8c72a8b21168924864d98a19171e293c49089c71dfa2c9e4c68f131e062c9c5ed8e5516422d1271ecd2f14ea38f277ecb8f160a26cc50c8a4f1242250c4e38efd1b7230cc4c686e91e2e276442b8b270cba2f6465b4db9945e34bc5278a4d14ea30e46dc8db313b22edc52289131d16288425b8f2519de33ec6ce891d12b6298a4bccaa11631293e5348a4f160924865c78a19124225e44d9898508962e324c2c53113661ba44c28f231c820c644f98f36930b261479a8d87136614c43748f23171a2e24720831905962d346a18cb113aa00cc28d4979931a3c4c5938bdb1caa2c845a24d419532350279ac531145e248450c8e5b1e263cd450b89b30dd228644bc8a2f131a26cc3748b8f143226445908e13168a38cc557862306322e1c2da8c151a0e2d3431089cd134a146c70f83d112622f7c72a8e891ec925e66bf8979003e384c719862306322d3476f851a9e6b28bc72d81b10e9e35fe6bf8b6492432e3c4c28a1913663bf4619898d145e2c143da8f1716422d145db8db91c963952619ca2f131a28645c78b0513662c845a28c33145e26345c78b21168a28646d98b0512423cd47258e54986725dc7848c33164e197459c8a85123600425dbcd2f01ee293453a89d9122633bc5228b0501da177c4bf8ce5176e33ec48e8cf11b76037c66d4dbb931a299c3028ae712fe25246dd8a7d1bee2a9458c862306322e1c5b18c8b1a9618845f54985945e34bc5c78a4d143229d44d98efd1bc62c145278f0701da03dc4ec8a4512263a2c1048a2119de33946dc89851e4a33ec6ce891d12b633c2527c98d14de2c9c7258b8c9e0f28bc7834a19943226cc6f4898d13663d6c70f49b3931a3ac44d98eff149e243456e8c6a93b326343da89d89b6f28bc6d98db714e2384c6c382e9096e37da527c98d13662e3c5278d0b14322aa47918b8700163062685c98d1dfe0e3c1fc897716422d12527c98d1d622e3c59389b31dfe2c845a28bff121a2b746354d779a5e290c5398f569a573ac448986610e8a31aa709ca1516c934966f884930a453bce4c689271256379a64fcd6f0b0a0d5c50d4a0b93ee0bb45578abb1eca38dc5c38b3b162e188414c8c89197a282c7478dcf193e15fc6144afb9ade29e457d4b3585da0a6459d853116693b8656f8a431dc134ee697890d110e291469d4bb59a5e3a8c6c54ca593f63292786ca491e192e6678a8d2e9aff2c345e14e0f979e383a6b5c71d1ad5340677182411781328669788b7114a33ca4d0cd6f17862bb41768a1b142e14dc2f78b0d97222bfa541c9fb19793ca64a58f289ba70f444fd8cbc96a326345a849679a5e259c3098dd29e4f26346978f27164e351477f4d6f863634ba5e7c77f1a5d35264208d2e992b15946974ee384aa34ba4cbc6b11a5d30ee1ef8d2e9be3031c6974a2f913e34ba76dc5b71a5d2b7e0f98d2e9d63190c6974ef19752) (q (ReplayFast.packedGroup 6 0x321c64486db17493bce4fb83911b29304e5538c1900162e1c3078d73182635c45c18de09ec7255c6174c13954e304c4a8894f1ec635cc60c800b0c1e2e1c7798c1911e630d40058b870c1e24ac49388a51a922d1416d890d18ba1a0c409846d167e30bc4a48e83114a0b6c4868c5d08da2cfc4a48c2f1b1630640058951129e2da44b98ac31bf23d4c4ce8c509d072d74708850913062e847418b4f08be371c6b885311e46264c6f08e0714e60e645c7896518ee29546038b31195a02443a08cc30a0a04c45b08ba29de73bfc7798b4f174214245ae8d7112e63782609cd73129e25345af8a4f15563064005860f170e35c66458efa949f293c6f04945928a304c6b84f639ae63d8c6f488a5185e3d4c45b8f5b15ba2cfa7adc9491ec93b6645284651db225a46bf84e51e593b6676c8c711cbb0d146bf4de99bc22e0e5c288a51c5a35fc5c18dfb1ade14dc14b8945068e304c66d4f63929e25444a68f631bc237a45d0850916ba293c4b98b5e9bd32d3c6f48f5b1cb925ce5ab897316c2006c05581311981293e2328a4e9633262c4c48aa71bd23d6c58c8b7b19953d8e7b1800b170e38ca7b1caab1831293e2c28e9d149d28c64b58a3118e235fc61d8f629a932cf46a48ea3164a24545838add17ba2aa44cc8bf31c692f7677f8b99127a25da6a4cb3d1a92290c5ee4d49964a2aa46a48e3502a236c43078f09148a244c6b28de11c0a0d5c4df8b3d160e2744521890b148a2c9451489771552266477f8add1279274659e8b071c0a27447298ec7164a2aa460c860f11e628dc75f8ae5080a16147008ecd1e7e2d7c32e8dd71c6a3c2477f890917a2244c77a810517013afe59e8ec7164a2aa460c860f1c0a394c4fb8a4d160e3afc5128a7714f22b7459688cf12fe398c5af4b2d965a34ba4dfcd731c5a2e0c5128d71137e3afa5eecd651bc22f747638d729a9335946f0892f12ee28f44978977167a2c1c5928c19133223cc77f8a37121a2cac6c58ba71e7e3bd46b981db17022da416b8c1e947b290c539839917d1359659e8b071556359451e8d65125e25dc4d88e0515562b245ee8d351ae630643078add0d5613d42da8b5f183e217406d8a1304ce352463f8ae713023b245124a3d964a30644cc88f31dfe28dc5d382a11e7d35965558b3d1c6a3c244898a4519b62b543098c2f157635945928bdd1ae62a0c4fb8a3c9acb30bc55d8ddd155605446d888f31472359459e8b0717e62f4477f8ba7054230742128ecd1be53afe7028e5316ce2f0c5018abf15fe0a5c50d881516be3afc529898315693b1e59e8b0714e60e646408be917fe25dc77f80790d562d7a5eecea3148638145c288a517ba38145558b851d8e25a445b8add167d3b1e5128d7f137e0dbc7968b5f1832183c5298ec704d20fd455a4bdd9bc20e646b78e2d1afd2ad67848c1f12262da41888cda959f29241e58bc0950711cc6174af1970e18846438abb185d2e9e5d38af11ae62a0c5674a3b88e627ec65e847315762a3c4fd85ed04863a3c55a8a3a99a32ad4668820b1b9d2a0e4fd8a8d127e2abc4ca862316762c5c14c8a83185e17b466c8f65156a3b243998d10959f2b745678c290a122e845a78af11ae62e9c5af890d1cea34ac5ee89771c0e2d145908ef1121a114c6354ef197ca3bc47448c2e959f2d7c5678b5f10162f745788d73188239a45af880b1a76243473a8977168a2c845788d73174e2f945058c2e9d13001c0e38abb08e627dc7448d9495e32d7c5d38af11dc237d456d8e9511a630ba74ac5e91a56243473a8bdd1cb22d3c7038977168a2c845f28c41185e2aec4ca8b870c42321c4528e9495b72e9c4ce8b5f1dc217a45ee8af11bea31045d38c1900162e1c71b499d91a630ba641c111187d3b865af85e9116e22946244bdd921a1ff46354ba796be37845d38add1bc22d7c4868e7517ba102440a88cf1dc235fc6418b8497bb2f745af4ba79ae617a474e88b70b7e312263cca4914fa31e2641cb5d121a3bd450982d71b1330a42498d8897bb37841ab8585193e25945c74e69985e284617689f71df6188c5c38b3b00160a646d88cbd142239a45ee4c419a56243473a8aa71cb22d3c5568e069dc314245d08b4f1dc234ac4bb8e07168a2c845f28c411b4b1fec6d2893f85da30ba620cb870016310273ac6cd1ce9368e5228cdb129629344e286131b160e3c79c8ce5195e32e419986f51b4633ba74ccc2f1eca37826e5ceff17b6379a758cd930ff6241c66d8a5b148629147278eb11c0d335e6e58cd69e5329d45f28f289be3378463eccb5003e2e4264ec1b10e9e35fa756cd931a322f6c75688571bcd35166a28efe99ff2f9461389c518522cc403583c313662da25dace591cb628d2627c1cf189d24865da89209ea727bc5558c1900162e1c77d4adf95be3d4a79ccf391a5d362e78e8d2e9ddf3bbc69749d793ae34ba664c9211a5e2a1c702884104aa33241ba8b5f1b162d7c67f8ef71449362e6c58b69053a327463e4ee392423b8c6644c2b9be230aa5e7cbcf1d312efe7718bbe966f2cdc6974a2f945e24fa6a4cd49190530165178c049ae335c46974ea79d4e34ba796cbcf1e593d366f88b5715ca1ce43188b6116d204c47a64dfb979e37ea5c1cbcf1705396e5178e5a986330c466149b79be226da523cee3148d25de4c68976932328bc4c84f05945e) (ReplayFast.packedGroup 6 0x25f642e8ba698bb35245ed4d35967a2c1c1578efe9cbb11bc72e4aeb955e3d944e68c1497b72f6c5ab837515d62d7c7028b851a6a317459e8b25160e3a8c4be8b3d1a6a2c945ed8f2717d22da459e8b071a6a2c947938e031dfe2f6c5ab837515d62d7c3188c2f155e38cc4698af092fb384c1cc8a73170630bc7018a1712fa3bfc5828be5055e30a2582cbdb16ae0dd45828aa11ce92fa652186d906222fa466d891312ed380e5218bff1ead3c9e5ed8b5706ea2bac5af8e05167a34d45928ea3170a31745838a651e4e29945ed8b5706ea2bac5af8e05170a380c6078bdb16ae0dd457586ab16bd303e50b88a51e9a234c5788dfe9c072f6c5ab8c2f06e93c9e77f8f271b162ffc5f28c2f16d232e46148a171506300a5d3ca4319022fa403c897695d72f6c5ab8375185e2cf45838aeb174e3bfc69a8b251c0a217476c89f709ea284c20a85051c06247c56a8e98996f1ba465b4e75927e34364fb899516762c5c14c8cbd19b22afc6084d3597b634d45ab8375167a2c1c7028f23155a1fec3118b871a1a1cf473a8eff16122e345be844b181e3a3c7248a871bd20a845e98ed89bd32cf45838aad0ff63c8c5c3873d1cea3bfc5c68c0f15ca112c7248b0915ba2d5c1ba8e0516ce2f0c5be8aff1e122cec18c8b851c2637a450b89f90d5613d45af8a130d8a33225e9cbd31d9139d65ab83751b162e9c78d8b689a6b2f6c5ab8d351c0a2d5c1ba8b3d160e39d4497897713522a147028b5706ea2e1459e8b070d92375447c8b391dfe243477a8b2b14260b5c50b4e759db22e9c2da8efe9a6b3c244898d351cea3bd43a08a129ceb2cf458382af1dfd34d67028375167a2c1c76c8ba70b6a3bfa5edcbdb1a6a307c59e8b071d462c9473a8d7b16123bfa73acb991e1134d67028bdb170a0dd45ae8b3d1a6a361c73a8b251486217472a8be51e4e081c76989a710ba290c497897717d2299460a4ed39e12244c03c8b3719b633947748c8115aa184c5738c3f14ca29cc5a18ac31b8e27fc3118f65159a2e7a73acd87167a2c1c66e8eff1a5625dc4868bf69af735ec6974d358a6238145ed8b8506ea2cf45838d351c6a39d42988d351c6a2d745648ea31da62f941578f269ceb2c9466e844b1dfe39246c58a87187d34d64d88f0f055e34d25edcb3d17b639d46268e7517b62d745648c5d17ca0abc7934c4d964a2cf45838cdd1dfe24343fd8aad1c0a362c2988f231e1e188c5c38e351e121cf42258a451e3631346a08cdb187e2b9415082cb15aa0dd47098b6116ce30bc05589ff1342365a793cea314862b245268b3d160e3bfc69a8f27121a3d845ff8d8b197226c4309897719ca3ce45d98da1034539d65ed8b3d15ba39d459e8b0715be3bfc3748531183e3c8c5c68b7b1712331c57282a115ae1aac6928e1310f2285a73ac92116492f3e45b8bce95bf307c5cc8d8d12ed2f6e5ed8adf183e245459e8b0712420ebc5928e751e462cec14c8b870e7a188c6868d0716f62c5c3fd8493075e24542988b090dd22e34784844b1e062e246638d41110e39244e68ae515ae2dcc5438d2512d62f4c55b8aed142e365c61783751dc6384c7648eb29ceb3bfc6958e7512ed3ace66c8cbc95bf2f6c59e8b0715be26c47848eb319ba34ac77f4eb3967a2c944d88f0900f2291459e8b0710ba34ac6408eff14ca269c60a4adf8a622f6c5ae8b3d1c0a2f3456f8bcd167a2c1c5c68eff0d9a3aca56fcb2518ba34d406d8be5040e1ba442e8adf18022c1456389790632324456b85b51db2285c2f283751cee36ca5edcb5d17b62f946fe89969d6724347594997967a2c1c4cb8eff179a2e4c71a8b5f06ea2cf45838eff1b1630fc54489a910aa38d42988d351dba3c7a5c9cd8d183d265e71a8bcd167a2c24592892116be0dd456e85e50b6a36cc50b86330a0a22944cb8b93167e25fc6bf4dfd967a26c47848dfd148e26c47848a451226336c56a8e450a62104410389210732269c4be8b0b15422c12722ce131c8a3d947114a47964a2e24572844b16be0dd47918f0319ba392431189cd183e2a1c6838c3f1c723b8c5238e1315022adc7414dfd93622cf45838eff1bfa26c47848a4512262d7c1ba8cdb15aa2e245728b99183e3c8c59d8d8b0c2630fc6548bbb0222051456189ff1b2a384c4b98c309bfb2c946fe8f2717662b544a4895d177635dc7b28e129c8b2abc4e68c1492e702ac4d04bdb97b625cc5ed8b3d160e39145728bdb16be0dd472a844b15ca26c47848cdd1c92307c5438ee31c4e384a722ceff18ba39144d88f0912262d7c1ba8ebd14e2384c6c58c8292e72e2462e4e839eca2eea5edce35179a2cf45838c5d16122bf477f4c5d967a2c9462e8bdb179939161c783f912ed395659e8b2514de290c5f48e551c893b6e6c38b5f15ca04440a28e1318622bec1ab80ab1afe058c50d4c7d98fa384a4c3cd8717822eb46bf8a55130e00c476d4ed3967a2c944d88f091262290472a83511da53a5e6c38e131d2e32a2713c9b11e123a2c5af8375022230fc7138d2e98bb2cf459289b11e122914489893114de39544d58c391afd3b665c28d731db22d7a754cb6d142a285c6c38e1f1d5201d461f4e818f763a02495cdf5186b361c64e8a169c3f285c5b68d87142a387c5814e6998262a9c734497d86ae29b41e18031143631dc4be8a551db635fa5d2c7470932))) (q (ReplayFast.packedGroup 6 0x35245908e69185e3b644fb82ed150637841ab8df11542089c735862306322cec58b8bc5185235246178ed905da37c47358b3b05320c645e2822715422a0c6f089f71cd233a452d8c2f1db20bb46f88e6b167633a418c8bc5044e2a845418de114e23a3c53e8c05187e2b445018c9f0e3a2d7a52dc9c516ae2da452d8b1f1405296e6f0840506ae26cc50d8a5b145a1c7465e8b6716be090c6b48bc29853307c6148b5717ca29c468b8ac3163e280c679829913ee102465e8b5f18223362679cc05193e02640b08b5f19e6141431f8a129a2f2d5c6f28b69157e345c4d985db14072bcc0558cad0f962d826f8cd49150637846178ed905da39a46f88b3b140633a46b18d4914da26cc53e83c31d1e35aa6b1cb6916ba27142848b311bc6358a501cd491be22cec14c8b170c4639a45418de114da30bc76c82ed13ee2c8460f8c290a122f9459883c31bc626cc5af8b69197a294c66c4e8f8812358e38e8b5e9be335247348a831bc229b41ab8ed9164237c46a48a831bc2358c5af85851cd229b41ab8c2f1db20bb44fb8b211d1e358c5af8a831bc2280c6138de3081232d451a8c4316ce2d3c7918e0c984f35246178abf1cd22a0c6f08a6d1db20bb44fb8b21138a309c67f8b311b320f0c6e789b30af22da2747ce8f048632f426e8afb184e33fc5988d970786299c63b4df1985214245f28ba116622d3c1e18f131cb60d440188df1180e287c5b38a551276249c63b8da50732381a57dcde315f6102451a8a2518862d3c6d28e0c9ac71c7476c4a6d9a9229c45368d6b984e2cc2541cc2f1db20bb44fb8abb15062abc6b58c870c62358c7478243197a137438e8de49db335246178e69164235cc45288b71db23d346b988b7114a2efc5788d731db22efc5838c57185e27fc6ee8e9914e2039c53e4e999bc22abc55d88d31d322b544a68b67144a2e4455c4c57916e37746178aaf11a6300c6258c570e822e02578cde101ce2b746244f4d983e30a45f28f4d114a039c56e8c489e9b3d346f04c4b91a62abc55d89ff14062ae655c8983174a2e1c735494d955e25444a68c4b1c6e2b945784e99985e27fc74c4a7d94fa10144af4bbf9a923b646b98e69138a2efc5c28b8316d22b8c6a48e69138a35cc76c8b57177e2e0c5b48c2f13fe2aec55788d31c122b5456c88a50262057450c4ae39bc22b8c2028d6f1afd2b665b0873915e2321c56c849903120cfc3d389831d1e1ef46274e0991a62abc55d8b571c12365c73f862309322d8456c8c8902622b2c5798ca0970730bc5c18de1155e234c6014bbf9a9239a472c8b4f1b26271476c8d73114a30bc4a88927129a3d346f08bbf18f22da42568ac3152235246178e69138a35cc4528ed91e9a37841cc89b70e82284a548ce0d1a3a3c8c0ed8a910c4531e62028c789e9b2abc4698e371e9a2bc276ccd491ae630bc7348b2116be3b646fa894f129a27145f28a4f18522abc4698a3b13292c1e45288b716792bde3a78af6967b06c44b48c66950730bc54189f7167a3b245418e369d93188c59d8b171d923ace14c8eb2967b2d7c59e88d3155e38dc6a48ae7157639a45af8b210c462e1c3108a3b18522f946fa89f7190e37940338d9694772cec14c862315762d7c4ff8a3b1b2e3b6456a806b12a22da425a8c4a967b35244698e6916ba271460f85091bc62cc47358b3b053228ec6facd731bea229445b846518912d161ba8b87154e265457685a510fe30c46d9801b03fa2b745c74ccb9312262c6654cd7953e364a61cca6f10ae30e254fca9f169d33164ff8cc513da335a6a4cb451a912a7e54f8ba09a93352459e8b0717b63bfc6958977121a2fda5edcbdb164a197471a8a0f16722c9271ace351e8a3cec5438bf306ea38ea507cb2517b6067c5878a0e9a932c945ed8d49033e2c3c5074d499a9226645af83751816361c50b8b250cba2f6c55489f1167216d456e8e351e123cec5e88b13179632dc5438ae917522b944e68e39199225b47098e89177527c66a48bdb164a197459c8cb71c6a269c4f88c1f16be2d624cccb250cba2f6c554899913e238d26a4cb3d160e3bfc6a48bcd121a2b7449e4acf801a2b3a6a4c9b11e122e645928bdb17a224346058d491dea0dd46d98b57020a307c6c382d7142d2c9659e8b07164a28f4784891317fe2cf45928c0b1a6a317450b4bff9dfe2ffc56e8c6a9a6b302c5ed8d35147a38d47848913167a2c945218e05170a0dd45ab8ac500f23a9c59b8ce51dd2307c5738c3f02a22fe430785b516da28545818abd15992b167028b8506ea2d5c5628d869a6b302c69a8a1712fa2cf45928a7301022e9a4becb3d164a16d43558b5f16b2248269acb3d164a29cc69a897d1b0d34d67028b8506ea2d5c562cac5167a2c9469a8920947b2cf45928b07147a24bc4bb8b3d1ec22c9251eceff125e25dc51e8c0b1832302c5ed8aab1bc228541ba8b6d16ae16d44904c1998ba285c5b68e05170a0dd45ab8bdb1832183c52189211e960abc5008c3f1b0e2c0c36c83110e1a2f0262ecbdb0b6a24845ab8d4906e9302e59e8b0718163bfc62e892f165625da62ece35167a2c1c6058eff121a31741ba8bdb188e2cf45838c0b1dfe2ffc65c4c47964a2aa42258c4717a223cc51b8d8b1dea0b6c61f8db3150e0a4c64c8c3115ca22946154e3996ae307c61f8e391c49302e5ed8ac51815) (q (ReplayFast.packedGroup 6 0xc444c6891319b5365e4e289af0a122e8466b8d97169e35c45a18eff184a346464a8913135630e46bf4cfd914a2db25becb7d19fa2c046fc8e6712ae39c267eccfd12aa254471889af1c3614245208e1b16ee112c1d489c519ae14c43fd8f231c82188c5c38b3b0e7a29bc77f8a9f1ba629144898f2316762e1c31083191a86188c55889e3157627fc4698c871eca33a4572804b05422b5461f89d51a020b5c7748b65142e2c0c6da8acd15ce2972774cee91b0d374e5a18c8b053233546e9809b142e36cc64e86ed0c663122520ce6f183d254670d895116ee271466b8d711dfe346454f8a4110ae3c4a4a8cf29183d399e5578e6712a2253c5a18abb11a638dc5c386211912321c57986db15ca30c40988cc09bef06c46fb4b7d96fa386c5e78e331312262c3118d0f16f614c43748cdd1712331c60f8ae515ae2b746924bcf92aa38cc58b8011170e188418c8b4d1312262c3118d0f1a0e081c2988aaf149a398460f8915138a24845e78bc31c7a335c6458a271d162bac50b86ab1de62eea5e7cc1f155e2f3c4ac8b6d036a2f825becb8d1c36271466b8a1516fa386c4e28a15134e16d45b688b7167a37dc57b8a6518292df660f89211c22289c5b68e8b0d563a5a5c6cb8d19ba2e24791844b16fa3c0c3118b3b1c923a444e68a9b1dee164c5b14aeb955e2d0c6c38abb190e2bac3188ab69c7b25ac71e8e81197e250c6d98bef15fd2f3e56e8bce99fb285467e89571ce133f667e8f2316760a641928aad142a384c5a18d9316ee383c5b68f3d18d1364e7098b431c3627142988989131633f479186231a1e2dec1d48cc715ae112c59d8b870e7a1fec55689af0a122e845a78d93142a307c4ff8ac91dfe32544898ac305da2db445b8b3d1bee37845cf4ac39c262d0c4ff8a15158630fc4868e131686285445b8b3d1bee2e7c7968abf182232a2486cb6d0e3a3ba46544c6993ee32f4686855718d12b2660f8ac9121a362c77a8da3187e36cc68e874105ae325c6548b6d15ca311267ec9af0a122e845a78d931c3627144c38eff19fa26bc2848ba1169e364c70d8b771ae133f65a48c1e97333a8c5cc8a26930f26bc2848ba1169e364c6128d19192a30e448989ab1bed39be2258ab1138a1fec7918b870e7a39bc249898d14921a7c7458b891c962b941508b3114ba261c72d4e6f987e04447374ee984123ba2537cab1159224346c58da3187e34740888c969e53245452689af1c363ca44e28cd716923bfc54f8c251a3226ac5378c3910ae33f467d8f131d56377c6cd8a62969324545a48a2714de144475e4d71937224346d18a269b2f2aec4ff8ce91b2e30fc56a898d1492244c66d4e1b9c3637e46658eb7170e35c43074cd796ae335a54fcb57153e325270ace151d51368e5ab8da31a9126365ab898d1a5e2d742848ba1169e26c471f8f1d1dfd24865ab8920986330bc61849c596ae27146a44907920e393a6efc9071bbd30fe70a8c3e983f2d5c60f49af96ae2d72708cb571c2136ce70a8db296632cc46a44e3b9c2a38ea58ece0f142d2af655e8b1c9c37386c57689af1c362bb40a88aa7132a2e1c0058b5a935f26bc5c38efa9c37386c5ab8f15183d332e0058eb69e2b3c546658b0f1d6d386e58c8b7712aa386c5558deb16852aae4ac89551c362d0c5558b6d18ce2f247184c6796ae386c633895516862b4c5ae8509131e256455589ff0752054455385311b62002c307830f1cd22e1c74e8da91952264c4c18ec5084a352a4c7c98f17422d3a633c8b71892319c4a4896916ae2d742848ba502a225545a18daf0c1e39a46fb8b9f142a37825d2cb5105b63bfa78acb5716ba14245e48ba1169e364c7518f15144d37ae5538a109c6338c44d74aab9316262450a8aab157639a44698deb1b62397c5d281511a1d37864c18f2d1951386e5ab8ad316ba14247098ba115562d3c7348db102a226bc4c78e31970e3c8a4c7cb571c2a2d742848b51131e38c2734c00b0c1e2e1c6b84b5796ae3856617837495832b0470a4db5993a2bdc6da8d7f02c22cf264dce4b16f6332a566cabf15992b0e5618c9a985f30bc56e8e691c3637841ab8c13127e28645d0850916ba3d8c72c8a7113ae2da45af83570b0a10245c7896514352d7e5af8e6b0e3a058c00f8d7f1b122e12609ca191ec6304c6b98e651cb139ae4fb8a531cd62ed2529c62316762c5c5298eb29ccb25ac0738c709c3728645d0850916ba3d8c7348aaf11a6396470d88d3155e3d8c7798e6513ee2aec4f18a19174214245ae8b571cd63a946cb8ad50f4e32f43ea8a391912321c36d8ae516c204c448f89c3075e3b645b44e1b9ae622944b5867b1c362cfc63889630dba2d7c6018b69106e254a752c4dd1d4a2e92779cabb13c62cec7798be094333d8c50c8d73181a37744b38a611d4130366a48f63143235cc6068b85114a2454249867b146235e45578e69185e234c73a8e5d16be312c6018a25036227144e18b689ceb3d8c452867b12d631c250ccd79155e286473a893f1c6e2f863118b870c4234545f08abb1b2e37947648067190d39d64f18c2e943330bc6bc893f1ec62aec7798b3b1c6d35e65a78d7916be3d8c7518c2f1b26286473a8aad1a321aac77f8b991b1a381a50ccf631c1e35ca6bccf63092637841ab8585075e35e25c7cb8f07d628627b1cf6316413b663188b5e9643) (ReplayFast.packedGroup 6 0x2acc4e28a7116122aca4e2ca71138a081c29889af0a121ba44d28b77183e0abc2da892b1cb62cc45508b0a96ef2ddc4978f4b135e14245d08b4f124229c410385310dd226945328b0a924324847034a65938a299455789a7145d3d2e5bb892f135e14245d08b4f1e96271453882070a621ba44d287b5195227145388ad3040e26944948c1511f2004454b8a65155e375458b8a2f04d237fc57b8f3d1a922db45818a151ae6007c5f14ca999523c1c5328b0a9e9724847034ab3925e2acc53889c51e96124c48a8b771cf22a144d7850917422d3c7588a8d0a623c8c5568623170e2cec39e8d8b1dfe379c61a8f1b1c92266c5888c3f114e2b941508b311a2629246188acf14d2396c5338bad15ce3c644e68af714a22e4465a4a51938a29a414c8b6d14a22e7c34a89b2973f2e7c55f8cd4986b27143da8b870c421cf459d8623092624544d7850917422d3c7588c351b0e27143da8f0504d612dc1748db71afe322c7448abd1686241461f4d879952361c63e8b870c42188c6458abd1c7531f650a8c7d18092bde4e280e715ed362e4e28f23170e1cf45568493122a2d3c7588d8b187e31ac78d8edb1335269e4d38a1498d727143a2845318d53d2e4978c1f1cf226bc2848ba1169e3d2c5598a71138a3c8c59d8299170e1cf45468623063214c478787fb150a26bc28489b9186a27ec65285ed1bc627144d38cbd191628526f1ce5b16222cc24dccab314e227143da89af0a1232a44dc8de304d632945988db708d60b8c2e082d718bd3d2e6f38eff14e23c8c60f86231b163d2c61f492b9256271261aca71138a1ed454289af0a1230d45348b11166130d64e28a2f1e0e30d24dcc9c519522db436e8f049cf326bc2848e7917422d3a73cc92f138a26bc2848e79137234647038afd1dfd26e64e2892f1372372a569cad3138b27144d7850917422d3c4ac89551a2a29c44f48a151c5a2a9c6f589ff1df627b44f58ea31676374470a8dcd1c3d3bee53889e91df628ac6e88e1513fa387a4ffca7113d22a9c60f89ff1e1a26d43078a71156626a46d88e5f08d633124ffca71156627fc4d48aa7151a3bec3118b871a22002c2358db09a2b34543078eb692ab25547384ea3925e3a8c48a89af0a1239e46e38f23120e381c112893c9e1b29c450a8ae710aa30fc20283111e1938b61ab8e2d178614dc6fd8297173625146b7495594e225541ab89e91bd62db47088e0f116e312465486c91ba23bec4da860f1d6d37465c38dd092ab29c455389e912aa384c5a18a1116da33f47088e0f116e26a44ff8c491952332c3648b871ada27bc77d4c4988ca3a746244ccb942a3744654492f925e29c2559cab314e325545388cca934f007c0b18bc294e329c44d38b7d13222ddc52680e70812007c5e18d7f16da32a45a18f3d1a1a27dc6ff8a531532272a526ca710dd214c45268a75134e2454103898b13122df44c88af5135e14246028e5b19362b4407b8b31138e383c6778aa112f225644b7862306322f0c6878bc5169a351c5b6835b196232b45dc8c910e9a370a4d3c20716fa264460f85310dd2269c64d80e7003e2f0c2da8b6c993726bc2848e5b16622a845854a7196fa29c44d78509193624542498a7d16fa326c5cc80e712d52e664c88409003e2f0c6bf8b6d19522d0c79e8d0d155a335c5cc4a7d9cb62e8466b8b31169e2e6453e81591d6230fc5438b110e7a2e1c78f4c9b96fa264460f8c9b16fa2b4c4d7850901ce3bbc72d8eff16a22e845988cd71c962d3c6b84c9b9936102400f8bc316da1c746544c9b95a626bc2848e5b17422cc466b8b4f1935332e4aa8cca97872c345e14ccb938a332c66b8aa7131626247568623170e343c005815117f527f64fe8abf16c53bbe7778b7c94572a9c311860f145525ae4b5867b10f231c2665c9c5135e14245d08cd719962d3c58c891316463bfc5148b1916fa3d7c5b58bc91e1629cc64a4eef90f23bba489c913148a252c5268b7d19ca32047768d8b197234ac6574eed96323bfc7768bc91a3132065398c809997262c4c48b7d135e14245d089c519ae2d3c75b8ccb163214c4307830f161e2e1c6878f231bde24c40a883a91326333c49b8c1f06222b046178b44958330fc5608e56926f24dc5918d451e1524de49b893519b5325664a8f0b1dfe290c7ab4caf995e3d9c37a8cee99030e646404af795ee37da756cf231731326e6b88c9b1e4535c66b88ead1dfd2df64aa8b7d130e2e344c38b7d15da386c7308921183e26244c58e330c46343c4988b870e7a0c645e28207135e14245d089c5169e341c7458de31e162a4c5984d07983e2e1c31086231a0e2abc5758ef317761aac50b81ef193a3a6a5c6ca15171a289c2da8cfc944f307c66b8e1b138a28544908cfd144e1aac7458e969d373a6c6d94ef39de62c72730ce33162e00444c4898b0c46343c1038e60930f2df44c38e1b16fa365c60f898913162bb471b86231a1e399c4d785091cde3ca24c3ce131686285457689871c262d0c5478a1515da2ddc4ff8cfd131a1fec7918b35162e32f42f68cd9157e33424c3cc1f130e2ab47918b3b19fa0c9414c8c68930f335c70d89c5130e2d2477f498d99ae386c4e289871ae23bfa6cbc98913162bb471b86231a1e2e1c3108b3b16ee365c55e8c3f1492))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x10004040000020100040182010000008000040480000002040401800400000120 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10004040000020100040182010000008000040480000002040401800400000120 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  exact peel_all [5,8,34,47,48,58,66,73,103,106,114,135,160,169,175,176,186,200,209,234,242,256] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b4,b17,b23,b24,b29,b33,b36,b51,b53,b57,b67,b80,b84,b87,b88,b93,b100,b104,b117,b121,b128]) rfl
