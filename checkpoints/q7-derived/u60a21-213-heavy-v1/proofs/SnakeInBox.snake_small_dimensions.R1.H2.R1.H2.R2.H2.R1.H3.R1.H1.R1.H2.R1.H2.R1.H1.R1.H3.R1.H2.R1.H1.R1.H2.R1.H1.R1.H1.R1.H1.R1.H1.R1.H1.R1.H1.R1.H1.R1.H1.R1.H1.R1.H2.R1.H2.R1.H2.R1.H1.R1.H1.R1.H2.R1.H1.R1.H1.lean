import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 4211019)) (leaf 965653078595662189055595044870)) (.fork (leaf 4276503) (leaf 4571545))) (.fork (.fork (.fork (leaf 673) (leaf 458677773053)) (leaf 792339655980340863884071403552)) (.fork (leaf 4211023) (leaf 131404458745903)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 128107668906183)) (leaf 53332287299617)) (.fork (leaf 4407767) (leaf 4334095))) (.fork (.fork (leaf 106115288719541) (leaf 4325717)) (.fork (leaf 4227449) (leaf 441898509007))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 4571575)) (leaf 120407194820635)) (.fork (leaf 4587981) (leaf 64327672045637))) (.fork (.fork (leaf 4358521) (leaf 5218911)) (.fork (leaf 48934106505241) (leaf 56695539)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 137997098901595)) (leaf 85218258313243)) (.fork (leaf 4358441) (leaf 66528440148023))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 55777923)) (.fork (leaf 54494462076) (leaf 911196409186092210183895384112))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [46, 34, 58] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 822053844696854088489839919116)) (leaf 4555181)) (.fork (leaf 461496689413) (leaf 112711552966797))) (.fork (.fork (.fork (leaf 4506097) (leaf 4456849)) (leaf 41877512257)) (.fork (leaf 4497955) (leaf 4465183)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 140202699514015)) (leaf 250)) (.fork (leaf 53823291506) (leaf 125906229502117))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 66526963769417)) (.fork (leaf 1010224360840251973481320841240) (leaf 1148880900271092483464258715728))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 72018481422339)) (leaf 4342043)) (.fork (leaf 4276565) (leaf 95119232573485))) (.fork (.fork (leaf 822053845287203943693542834244) (leaf 69826975162423)) (.fork (leaf 635) (leaf 1025081454921766890906921844766)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 51129505521691)) (leaf 1084509830362490931463398277174)) (.fork (leaf 18143888236565) (leaf 226))) (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 132505178579089)) (.fork (leaf 4587977) (leaf 4522453))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 120, 40] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 4292989)) (leaf 56171187)) (.fork (leaf 1178595087991454503741959667804) (leaf 478410187567))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 585)) (leaf 4268551)) (.fork (leaf 59928820162629) (leaf 34638307647519)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 140204310323383)) (leaf 4596271)) (.fork (leaf 44535523123217) (leaf 812149115899473287231209766920))) (.fork (.fork (leaf 4538779) (leaf 65424633258007)) (.fork (leaf 767577834835439090877182820374) (leaf 4506059))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 577)) (leaf 4358525)) (.fork (leaf 464852542219) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 4588005) (leaf 44535120453701)) (.fork (leaf 4440461) (leaf 4555259)))) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 633)) (leaf 473980461859)) (.fork (leaf 4276535) (leaf 1168690358751333830316596068440))) (.fork (.fork (leaf 135805190037703) (leaf 99513654485043)) (.fork (leaf 4506061) (leaf 56154801))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 124, 76, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 445120127705)) (leaf 35737953542169)) (.fork (leaf 4334095) (leaf 4456897))) (.fork (.fork (leaf 4243787) (leaf 851768033450220264447797690392)) (.fork (leaf 4506001) (leaf 43433863553039)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 18144022454287)) (leaf 4391261)) (.fork (leaf 53332555767837) (leaf 55810695))) (.fork (.fork (leaf 4538769) (leaf 681)) (.fork (leaf 135805189939383) (leaf 688339999733990172990103502854))))) (.fork (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 5021876)) (leaf 62128917192777)) (.fork (leaf 53332689936415) (leaf 24740957921293))) (.fork (.fork (leaf 56367819) (leaf 114912858317003)) (.fork (leaf 69826572574767) (leaf 53331750363153)))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 54499815)) (leaf 136903762026697)) (.fork (leaf 58399683) (leaf 134702322327605))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 42414448713)) (.fork (leaf 98) (leaf 438945358537))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 8 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4227369)) (leaf 57088803)) (.fork (leaf 4473317) (leaf 54483429))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 980510172086854270676569718796)) (leaf 4301323)) (.fork (leaf 101716972740661) (leaf 62129722662957)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 4366867)) (leaf 53942691)) (.fork (leaf 4325729) (leaf 4587991))) (.fork (.fork (leaf 65427854778423) (leaf 117110136316053)) (.fork (leaf 4309317) (leaf 762606125262424593148619816980))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 131405666967751)) (leaf 4276521)) (.fork (leaf 4530727) (leaf 4391245))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 476799378221)) (.fork (leaf 458812007165) (leaf 54712833)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 1158785629363652716749034913876)) (leaf 871577492225609516479488393296)) (.fork (leaf 52212482138) (leaf 4440499))) (.fork (.fork (leaf 44964896879) (leaf 53746059)) (.fork (leaf 1183547452611514839355532492894) (leaf 131403384938543))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [51, 43, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 119] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 4292973)) (leaf 693292364427837485998026178568)) (.fork (leaf 444985893593) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 4555257)) (leaf 35736342700049)) (.fork (leaf 4243835) (leaf 693292364427837482149534138376)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 57629541)) (leaf 4555235)) (.fork (leaf 122609976598687) (leaf 4260121))) (.fork (.fork (leaf 4391269) (leaf 62129722466349)) (.fork (leaf 96217938911367) (leaf 841863304062557166928214507588))))) (.fork (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 65427854876743)) (leaf 2431034422976244434814670925645829369170640906)) (.fork (leaf 117111747322053) (leaf 886434585716887172541300916262))) (.fork (.fork (leaf 119311441764505) (leaf 4522419)) (.fork (leaf 4342093) (leaf 4522393)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 132507057823917)) (leaf 1138976170883411369896696709196)) (.fork (leaf 105015642808479) (leaf 50467438656))) (.fork (.fork (leaf 130307497500845) (leaf 48932092846103)) (.fork (leaf 46732801122309) (leaf 118209782145159))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩,(carry (leavePort h 12 (sub (by decide)) [14, 15, 9, 5, 29, 45, 78, 79, 73, 69, 93, 109] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 28, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 42334217674757)) (leaf 443509318355)) (.fork (leaf 4210971) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 53332690051105) (leaf 56924943)) (leaf 56630151028807)) (.fork (leaf 46734143692805) (leaf 62127843434569)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 693292363247137775041065943048)) (leaf 42336097181701)) (.fork (leaf 96214716899371) (leaf 54319569))) (.fork (.fork (leaf 450892194535) (leaf 18143888220177)) (.fork (leaf 4309361) (leaf 1109252612881106658073752371264))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 56875785)) (leaf 629)) (.fork (leaf 990414902064898750246514917392) (leaf 463107498759))) (.fork (.fork (leaf 767577832769376733023948816406) (leaf 43488321625)) (.fork (leaf 66527500755017) (leaf 42280214599)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 4276569)) (leaf 34637770743823)) (.fork (leaf 4407711) (leaf 54893079))) (.fork (.fork (leaf 53565813) (leaf 56711925)) (.fork (leaf 68725718556749) (leaf 1143928535577249675704961974350))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 16] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(monoC true 23 6 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(monoC true 22 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 140204578889967)) (leaf 4530727)) (.fork (leaf 4276505) (leaf 4424081))) (.fork (.fork (leaf 4563499) (leaf 4243821)) (.fork (leaf 4342047) (leaf 140202699579599)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 47380054034)) (leaf 18144022437905)) (.fork (leaf 4456905) (leaf 1183547452611514839356069363806))) (.fork (.fork (leaf 112706183635021) (leaf 4235779)) (.fork (leaf 4325759) (leaf 4588003))))) (.fork (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 4260209)) (leaf 96214716899343)) (.fork (leaf 57105189) (leaf 84122371432583))) (.fork (.fork (leaf 4587983) (leaf 990414902064898750246649135120)) (.fork (leaf 4309265) (leaf 55974555)))) (.fork (.fork (.fork (.fork (leaf 119310502125765) (leaf 127005338427527)) (leaf 44535523156043)) (.fork (leaf 655) (leaf 911196409186092210184164016176))) (.fork (.fork (leaf 58384665) (leaf 136903762043081)) (.fork (leaf 134705812644067) (leaf 1267728283084220674327277469824))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 14844950634499)) (leaf 911196408632676376074215096368)) (.fork (leaf 51407077454) (leaf 4227345))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 871577492225609516479219892256)) (leaf 732911280207620468745741565960)) (.fork (leaf 99517816021045) (leaf 141304358969585)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 1010224360840251973481320742936)) (leaf 4456927)) (.fork (leaf 68727060930605) (leaf 57252663))) (.fork (.fork (leaf 4407775) (leaf 18144022437911)) (.fork (leaf 940910596906454227163330347068) (leaf 99517816152117))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 4374841)) (leaf 46843117578)) (.fork (leaf 57662313) (leaf 58384765))) (.fork (.fork (leaf 58384681) (leaf 4506063)) (.fork (leaf 1163737994057491022556762914902) (leaf 4292929)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 58384705)) (leaf 56138415)) (.fork (leaf 4588027) (leaf 139104933028021))) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 66524279119913)) (.fork (leaf 4456887) (leaf 57072417))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 27 0 5 (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(endC h 61 true (by decide))⟩⟩,⟨⟨(endC h 19 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(endC h 31 true (by decide))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 4292891)) (leaf 4587989)) (.fork (leaf 106115691372719) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 140204577906811)) (leaf 110510650499207)) (.fork (leaf 130) (leaf 122610110881991)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 4440525)) (leaf 4596271)) (.fork (leaf 641) (leaf 141304358985967))) (.fork (.fork (leaf 47832447049751) (leaf 4456919)) (.fork (leaf 124801482793059) (leaf 58384753))))) (.fork (.fork (.fork (.fork (.fork (leaf 65426780774423) (leaf 48934106112023)) (leaf 461765157637)) (.fork (leaf 95115071037453) (leaf 4260119))) (.fork (.fork (leaf 4407727) (leaf 136905641074869)) (.fork (leaf 713101822022495500225963294736) (leaf 4374811)))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 62129856897071)) (leaf 53582199)) (.fork (leaf 4538777) (leaf 95115071168557))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 141304224768245)) (.fork (leaf 1015176725534081272640691126410) (leaf 53286355050))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 32, 80] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 4555237)) (leaf 45501833335)) (.fork (leaf 4358513) (leaf 66526963769431))) (.fork (.fork (.fork (leaf 455724622579) (leaf 109410601984131)) (leaf 1119161876109595754168954421316)) (.fork (leaf 4424129) (leaf 54155709)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 4268551)) (leaf 30238650343447)) (.fork (leaf 58022805) (leaf 56335047))) (.fork (.fork (leaf 48453926946) (leaf 4473223)) (.fork (leaf 4571527) (leaf 140203773255855))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 4407755)) (leaf 87421443301511)) (.fork (leaf 64328477483107) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 42334217805837) (leaf 55827081)) (.fork (leaf 473846227747) (leaf 135805324288227)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 66528305913909)) (leaf 4440493)) (.fork (leaf 437334549187) (leaf 4407707))) (.fork (.fork (leaf 42682916941) (leaf 18144022454295)) (.fork (leaf 827006209981051255601953816590) (leaf 35738356146207))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 970605443289509502063450554376) (leaf 58219437)) (leaf 439079592649)) (.fork (leaf 141304358985951) (leaf 55530236715013))) (.fork (.fork (leaf 141304358510783) (leaf 119311441764553)) (.fork (leaf 4276533) (leaf 42951385169)))) (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 464584073995)) (leaf 4358453)) (.fork (leaf 4432411) (leaf 43354087511))) (.fork (.fork (leaf 40132468775) (leaf 62128917192783)) (.fork (leaf 4301323) (leaf 65427989127267))))) (.fork (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 4505991)) (leaf 4399639)) (.fork (leaf 53330676293663) (leaf 41743278143))) (.fork (.fork (leaf 106115691307167) (leaf 57731139264581)) (.fork (leaf 86322065793051) (leaf 48934106603545)))) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 931005867666333557036501762104)) (leaf 1129071441495734758279361364040)) (.fork (leaf 53332287348809) (leaf 4407687))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 4243789)) (.fork (leaf 124808194449539) (leaf 4489713))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76, 84, 100, 4] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 4440571)) (leaf 66526426865737)) (.fork (leaf 42334217707533) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 473711993635)) (leaf 4407803)) (.fork (leaf 4210975) (leaf 4292961)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 443777786579)) (leaf 134705544077493)) (.fork (leaf 69823216672815) (leaf 119311039013061))) (.fork (.fork (leaf 4440523) (leaf 69825498701855)) (.fork (leaf 24740152582149) (leaf 78624276406403))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 139104664461493)) (leaf 58384685)) (.fork (leaf 140203907735727) (leaf 4276531))) (.fork (.fork (leaf 51809779796) (leaf 141304358985919)) (.fork (leaf 665) (leaf 137997233135739)))) (.fork (.fork (.fork (.fork (leaf 114908697043081) (leaf 135805726941411)) (leaf 1143928535577245169356555534414)) (.fork (leaf 95117218521101) (leaf 38521659407))) (.fork (.fork (leaf 4440533) (leaf 68725987057741)) (.fork (leaf 53778831) (leaf 1163730740281207899548793618518))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 461630923525)) (leaf 53332690018385)) (.fork (leaf 44535388905489) (leaf 91818415939715))) (.fork (.fork (leaf 4292893) (leaf 57269049)) (.fork (leaf 55530505150469) (leaf 53689057392)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 99509896421429)) (leaf 452368769771)) (.fork (leaf 4588017) (leaf 54628696190))) (.fork (.fork (leaf 55531042021381) (leaf 460288582399)) (.fork (leaf 4407759) (leaf 119311441764563))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276549) (leaf 117110136348821)) (leaf 114912858317001)) (.fork (leaf 99516339658901) (leaf 4440549))) (.fork (.fork (leaf 4309357) (leaf 1168690358751333830316596461656)) (.fork (leaf 1267728283084202655529647472768) (leaf 140200686117023)))) (.fork (.fork (.fork (.fork (leaf 4489629) (leaf 56515293)) (leaf 470758843163)) (.fork (leaf 4473335) (leaf 116008879808643))) (.fork (.fork (leaf 56548065) (leaf 66528037642343)) (.fork (leaf 132505178546321) (leaf 1084509830141125496230477217846))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 767577834835439091427274276902)) (leaf 53331750412361)) (.fork (leaf 4473321) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 4489665)) (leaf 55433817)) (.fork (leaf 935920755438411884356153589818) (leaf 475188568873)))) (.fork (.fork (.fork (.fork (leaf 4292991) (leaf 643)) (leaf 55056939)) (.fork (leaf 693292364427837485998026178580) (leaf 62127843418185))) (.fork (.fork (leaf 122) (leaf 4227441)) (.fork (leaf 4538839) (leaf 990405230067978467210733617168))))) (.fork (.fork (.fork (.fork (.fork (leaf 95119232770093) (leaf 55040553)) (leaf 53330676293649)) (.fork (leaf 58384725) (leaf 732911281978507899821858521096))) (.fork (.fork (leaf 110511187370119) (leaf 85221614641283)) (.fork (leaf 100615985488007) (leaf 53332555735117)))) (.fork (.fork (.fork (.fork (leaf 57731273482311) (leaf 119311441666201)) (leaf 57731273269289)) (.fork (leaf 141303956250817) (leaf 1247918824308831417896466317432))) (.fork (.fork (leaf 4424177) (leaf 4358465)) (.fork (leaf 4497955) (leaf 57990033))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 4342041)) (leaf 4325661)) (.fork (leaf 647) (leaf 95110776053773))) (.fork (.fork (leaf 4260137) (leaf 4506089)) (.fork (leaf 37934560485379) (leaf 4555249)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 125909316690019)) (leaf 53332287332425)) (.fork (leaf 29138736029701) (leaf 29140078338053))) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 57731139051561)) (.fork (leaf 127008023044231) (leaf 109411541508227))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 4473303)) (leaf 136905372803301)) (.fork (leaf 131403384741935) (leaf 53328528777233))) (.fork (.fork (leaf 476933612333) (leaf 58384727)) (.fork (leaf 54532587) (leaf 43891023967)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 53332287348761)) (leaf 463241732871)) (.fork (leaf 53959077) (leaf 467671458581))) (.fork (.fork (leaf 4292909) (leaf 18143888236557)) (.fork (leaf 53332690001951) (leaf 4243741))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(endC h 42 true (by decide))⟩,⟨(monoC true 10 6 (by decide)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(incC true 24 49 8 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 87421577420827)) (leaf 35736342749201)) (.fork (leaf 1119166711812874212685653246020) (leaf 56498907))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 106115288703129)) (leaf 54680061)) (.fork (leaf 473577759523) (leaf 48933972287513)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 812149115899509319876720754696)) (leaf 653)) (.fork (leaf 128107132035271) (leaf 822053845287203942044074016780))) (.fork (.fork (leaf 43756789853) (leaf 742796666782183246296282071052)) (.fork (leaf 72019286728707) (leaf 1238016210762704572061983604852))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 649)) (leaf 45631544647683)) (.fork (leaf 136905641205941) (leaf 4522489))) (.fork (.fork (leaf 136905775456473) (leaf 54335955)) (.fork (leaf 4432411) (leaf 29139004497941)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 836910939368709853920291733522)) (leaf 119309428007063)) (.fork (leaf 130303739076653) (leaf 827006209981051255601953849358))) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 43085619283)) (.fork (leaf 457066963705) (leaf 4440477))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 116] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 92, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 136903762043093)) (leaf 846815667870933741150711365654)) (.fork (leaf 673482905652448238364382035976) (leaf 442032743119))) (.fork (.fork (.fork (leaf 470893077275) (leaf 4506065)) (leaf 1178595087991454503742496538716)) (.fork (leaf 58384761) (leaf 96210421899279)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 53762445)) (leaf 841863303177095435342177665044)) (.fork (leaf 53332690018337) (leaf 476665144109))) (.fork (.fork (leaf 4292987) (leaf 141304358969537)) (.fork (leaf 139100905971885) (leaf 51133264076869))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 4342101)) (leaf 4473241)) (.fork (leaf 140204578660475) (leaf 4243757))) (.fork (.fork (leaf 57285435) (leaf 827006209390692394298373619726)) (.fork (leaf 35737953558581) (leaf 4489647)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 1129071441495734758279226654792)) (leaf 31339772813337)) (.fork (leaf 69826572574823) (leaf 4243797))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 58384695)) (.fork (leaf 132507192058031) (leaf 66528037642341))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 16] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 25 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4342039)) (leaf 4260193)) (.fork (leaf 53330676293661) (leaf 131403384971311))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 138003542139035)) (leaf 4325655)) (.fork (leaf 56908557) (leaf 96216999387271)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 58039191)) (leaf 56892171)) (.fork (leaf 136905775308983) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 59930162520133) (leaf 139103053717709)) (.fork (leaf 139103053652125) (leaf 51132727140421))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 4563499)) (leaf 51944013910)) (.fork (leaf 99515801968661) (leaf 62129856700463))) (.fork (.fork (leaf 55450203) (leaf 136904835915977)) (.fork (leaf 4555253) (leaf 4391293)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 437468783299)) (leaf 74225826193411)) (.fork (leaf 110511187435657) (leaf 1134023806189564056888371396682))) (.fork (.fork (leaf 53332690051161) (leaf 136903761928345)) (.fork (leaf 66528440279095) (leaf 45099130993))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 53331750395921)) (leaf 114912455172233)) (.fork (leaf 4342103) (leaf 4243813))) (.fork (.fork (leaf 28039358603267) (leaf 141304224751809)) (.fork (leaf 101716973494325) (leaf 1084492905179650891422031331382)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 4506057)) (leaf 599)) (.fork (leaf 99509359501333) (leaf 4473271))) (.fork (.fork (leaf 134702591025205) (leaf 96217938927759)) (.fork (leaf 58186665) (leaf 124807791796355))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 121510330736797)) (leaf 58383297)) (.fork (leaf 4456839) (leaf 69825364353055))) (.fork (.fork (leaf 673482905652448230117843501064) (leaf 132507191861423)) (.fork (leaf 132507057627309) (leaf 478275953455)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 732911281978543932467369508872)) (leaf 4227357)) (.fork (leaf 96218744217647) (leaf 69825498701903))) (.fork (.fork (leaf 54663675) (leaf 66528306044981)) (.fork (leaf 4440531) (leaf 1138976170440675999679115264076))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 4325753)) (leaf 4309253)) (.fork (leaf 453979579121) (leaf 114912858316945))) (.fork (.fork (.fork (leaf 4506029) (leaf 53975463)) (leaf 58384669)) (.fork (leaf 83022322917507) (leaf 460154348287)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 69823216607263)) (leaf 56628003282983)) (.fork (leaf 45636067449) (leaf 120406925860891))) (.fork (.fork (leaf 139104664330421) (leaf 452771472107)) (.fork (leaf 55401045) (leaf 4473305))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 69826975031351)) (leaf 114912724066449)) (.fork (leaf 1134023806189555049689116655690) (leaf 470624609051))) (.fork (.fork (leaf 4325757) (leaf 96218744414255)) (.fork (leaf 871577492225609516479488393248) (leaf 4309289)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 62129454243913)) (leaf 671)) (.fork (leaf 56630687948871) (leaf 51132995575837))) (.fork (.fork (leaf 96210421899303) (leaf 4424141)) (.fork (leaf 4505993) (leaf 66526963769429))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(endC h 13 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 4424089)) (leaf 62129454227497)) (.fork (leaf 4489679) (leaf 4587993))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 58384767)) (leaf 4391281)) (.fork (leaf 4555201) (leaf 118210990497927)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 53332555702301)) (leaf 4571537)) (.fork (leaf 69827109511271) (leaf 66527500509225))) (.fork (.fork (leaf 49796268086) (leaf 1010224360840251973481186525208)) (.fork (leaf 54303183) (leaf 139105067032699))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 4243781)) (leaf 445254361817)) (.fork (leaf 50601672770) (leaf 51272843340))) (.fork (.fork (leaf 4325659) (leaf 38655893521)) (.fork (leaf 4538783) (leaf 673482904471784551806394269704)))) (.fork (.fork (.fork (.fork (leaf 4506095) (leaf 87421711769627)) (leaf 4456945)) (.fork (leaf 62127843385361) (leaf 128108474425541))) (.fork (.fork (leaf 120407060602907) (leaf 4440517)) (.fork (leaf 54876693) (leaf 55630449))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(monoC true 16 7 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 625)) (leaf 1143928535060736335292688089166)) (.fork (leaf 812149115309177476872504115208) (leaf 55990941))) (.fork (.fork (.fork (leaf 42817151055) (leaf 47832447000599)) (leaf 4506085)) (.fork (leaf 55073325) (leaf 136905775440055)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 118211393151111)) (leaf 990414901474535384244131266576)) (.fork (leaf 4211071) (leaf 4456911))) (.fork (.fork (leaf 58384741) (leaf 121510062301381)) (.fork (leaf 822053845287203943693542785036) (leaf 881482221023039860632889884708))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 990414902064898750246649167888)) (leaf 4210999)) (.fork (leaf 137997233119323) (leaf 4342033))) (.fork (.fork (leaf 1178595087991454503742496931932) (leaf 1183547452611514839356069757022)) (.fork (leaf 52883652708) (leaf 4440541)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 99517815234611)) (leaf 4473301)) (.fork (leaf 4506031) (leaf 4211027))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 47245819920)) (.fork (leaf 99509627953173) (leaf 62127843434573))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 126, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 96211495673871)) (leaf 53332555767885)) (.fork (leaf 457201197817) (leaf 451160662759))) (.fork (.fork (leaf 54696447) (leaf 812149115899509319876720771140)) (.fork (leaf 1223161534459014884902752075886) (leaf 1138976170883411369896697168012)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 4374849)) (leaf 911196409186092209084383756336)) (.fork (leaf 464449839883) (leaf 440556167885))) (.fork (.fork (leaf 4407791) (leaf 693292364427729395758477246472)) (.fork (leaf 4227353) (leaf 53332690001999))))) (.fork (.fork (.fork (.fork (.fork (leaf 114912724033677) (leaf 53332287234073)) (leaf 85214231765019)) (.fork (leaf 4374789) (leaf 53188935))) (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 55024167)) (.fork (leaf 792339658304644129070137081888) (leaf 101717107974297)))) (.fork (.fork (.fork (.fork (leaf 1208304440598833874761887842408) (leaf 7129)) (leaf 139104127393965)) (.fork (leaf 112711552868493) (leaf 4538781))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 80823165411331)) (.fork (leaf 98416693764227) (leaf 119311307448473))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 70] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124, 100, 84, 52] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 127008827564131)) (leaf 4522397)) (.fork (leaf 47834058006599) (leaf 133))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 33538661785629)) (leaf 132505178595473)) (.fork (leaf 583) (leaf 119311039013063)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 106115557138605)) (leaf 111610833232003)) (.fork (leaf 56187573) (leaf 141304224751857))) (.fork (.fork (leaf 53926305) (leaf 125907840344261)) (.fork (leaf 4210967) (leaf 39058595863))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 30239724216359)) (leaf 4260161)) (.fork (leaf 575) (leaf 1138976170883411369896294056012))) (.fork (.fork (leaf 4489723) (leaf 62128917192781)) (.fork (leaf 48933703852101) (leaf 127008962797667)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 141304224768237)) (leaf 136901614280857)) (.fork (leaf 1158785629363652716749034520660) (leaf 472235418401))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 140202699579551)) (.fork (leaf 645) (leaf 4243717))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56628540203047) (leaf 128107668906181)) (leaf 69827243532351)) (.fork (leaf 113811198697607) (leaf 39192829977))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 841863304062557166928214392852)) (leaf 435857973953)) (.fork (leaf 140204713140347) (leaf 945862961526514563876414799934)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 69827109511223)) (leaf 61029942616163)) (.fork (leaf 31339638497305) (leaf 96210421866511))) (.fork (.fork (leaf 4571585) (leaf 698225385127853240133640929290)) (.fork (leaf 5014110) (leaf 26))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 125908377215173)) (leaf 140200686117039)) (.fork (leaf 4522451) (leaf 1119166712108022117865006071876))) (.fork (.fork (leaf 141304224686273) (leaf 472369652513)) (.fork (leaf 68727329169461) (leaf 128107668971721)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 4309321)) (leaf 4260129)) (.fork (leaf 53331750035473) (leaf 124808731320451))) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 1158778375661147563935220793428)) (.fork (leaf 464718308107) (leaf 807196750615330164414538596358))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [104, 108, 116] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 43, 3, 99] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 454113813233)) (leaf 87420906365063)) (.fork (leaf 822053845287203943693542834188) (leaf 140204578693311))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 62129722695761)) (leaf 4211047)) (.fork (leaf 48856629288) (leaf 1143923699357457876775989264462)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 4211031)) (leaf 64328209031237)) (.fork (leaf 4235779) (leaf 5014111))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 53002939)) (.fork (leaf 35736342732817) (leaf 47830836387863))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4522395)) (leaf 454248047345)) (.fork (leaf 48051224604) (leaf 139104127590573))) (.fork (.fork (leaf 42145980485) (leaf 4555191)) (.fork (leaf 1059748007188411278803332268172) (leaf 100615985504407)))) (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 4292941)) (leaf 139105067180253)) (.fork (leaf 68727597867061) (leaf 47782756376))) (.fork (.fork (leaf 31339772813353) (leaf 4473289)) (.fork (leaf 57645927) (leaf 443375084243))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 40] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(incC true 8 16 3 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 53332287348821)) (leaf 1138976170883411369896697167948)) (.fork (leaf 4391295) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 4227393) (leaf 4243739)) (.fork (leaf 138003407855771) (leaf 66524816023605)))) (.fork (.fork (.fork (.fork (leaf 827006209981051255051862458382) (leaf 29139004465157)) (leaf 91819355463811)) (.fork (leaf 4374813) (leaf 4260153))) (.fork (.fork (leaf 138003407790235) (leaf 475322802985)) (.fork (leaf 141304358985975) (leaf 50064736314))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 35736342732825)) (leaf 105015105904687)) (.fork (leaf 4571549) (leaf 767577834835439091427274178582))) (.fork (.fork (leaf 54352341) (leaf 48185458718)) (.fork (leaf 56531679) (leaf 132506789388489)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 4555255)) (leaf 69826438291503)) (.fork (leaf 458543538941) (leaf 53328528793617))) (.fork (.fork (leaf 4276601) (leaf 757673105447744466510940487698)) (.fork (leaf 57731273482279) (leaf 67626072694811))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 27 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 6 (by decide)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 4358445)) (leaf 1208304440598833875861399470184)) (.fork (leaf 623) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 4538837) (leaf 103916265447477)) (leaf 4309293)) (.fork (leaf 4538827) (leaf 679)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 53331750412305)) (leaf 99513654485013)) (.fork (leaf 443643552467) (leaf 901291679798411096616602468428))) (.fork (.fork (leaf 140203773452463) (leaf 5021748)) (.fork (leaf 615) (leaf 708149458509379421723259224078))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 861672762837914890463374573596)) (leaf 1158785629363639204299945443412)) (.fork (leaf 4440475) (leaf 51129237069837))) (.fork (.fork (leaf 56630687899719) (leaf 4325657)) (.fork (leaf 35738356211759) (leaf 95118829920301)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 118207768879239)) (leaf 53331750412365)) (.fork (leaf 631) (leaf 99513654517813))) (.fork (.fork (leaf 66527500754985) (leaf 4555265)) (.fork (leaf 29140078370853) (leaf 57730333745221))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38, 62, 14, 110] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129454243881) (leaf 673482905652448238364382052364)) (leaf 639)) (.fork (leaf 58203051) (leaf 4587979))) (.fork (.fork (leaf 69826438094895) (leaf 1064700371882249584611865968782)) (.fork (leaf 4473315) (leaf 455858856691)))) (.fork (.fork (.fork (.fork (leaf 772530199529286403885239697432) (leaf 4465183)) (leaf 103915996749877)) (.fork (leaf 57613155) (leaf 132506789404873))) (.fork (.fork (leaf 4506083) (leaf 4342113)) (.fork (leaf 53331750395977) (leaf 4358523))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 4440501)) (leaf 931005867666333555936184696888)) (.fork (leaf 1079557465668652625655670014100) (leaf 55417431))) (.fork (.fork (leaf 4456857) (leaf 52228882915351)) (.fork (leaf 1129071441495703231432567619656) (leaf 931005867666333557035696324664)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 4260113)) (leaf 67626341195803)) (.fork (leaf 100617059360903) (leaf 452637237995))) (.fork (.fork (leaf 4374801) (leaf 100615582834823)) (.fork (leaf 58384717) (leaf 66524279136309))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20, 12, 60, 92] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩,⟨(endC h 37 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 53328528744465)) (leaf 58006419)) (.fork (leaf 1010214688548219814063071363096) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 4407779)) (leaf 24740957888517)) (.fork (leaf 64327403610181) (leaf 846815668756404478836625522758)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 66524279119897)) (leaf 4456953)) (.fork (leaf 127007083520135) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 467805692693)) (.fork (leaf 68726792233005) (leaf 451026428647))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 58384737)) (leaf 822024830477183337389646970892)) (.fork (leaf 44) (leaf 58384657))) (.fork (.fork (leaf 53330676293657) (leaf 440690401997)) (.fork (leaf 455456154355) (leaf 141303419314385)))) (.fork (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 89619258433539)) (leaf 455590388467)) (.fork (leaf 76425118900227) (leaf 58384719))) (.fork (.fork (leaf 67626206978075) (leaf 4374825)) (.fork (leaf 52229017165851) (leaf 4489645))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 34, 58] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [116, 128, 104] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1267728283010415679234809266304) (leaf 457335431929)) (leaf 136904835801289)) (.fork (leaf 55528894341157) (leaf 139105066262651))) (.fork (.fork (leaf 132505178579145) (leaf 56351433)) (.fork (leaf 105015105871919) (leaf 4342045)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 54843921)) (leaf 4210991)) (.fork (leaf 4325697) (leaf 4538829))) (.fork (.fork (leaf 57056031) (leaf 4211015)) (.fork (leaf 62129453998121) (leaf 35736342749209))))) (.fork (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 86322064891931)) (leaf 55958169)) (.fork (leaf 66526426865689) (leaf 130306960662733))) (.fork (.fork (leaf 140204578889951) (leaf 172)) (.fork (leaf 114912858284177) (leaf 95118293082253)))) (.fork (.fork (.fork (.fork (leaf 4227425) (leaf 85218258296859)) (leaf 125909315919971)) (.fork (leaf 131405532717255) (leaf 4342021))) (.fork (.fork (leaf 4243837) (leaf 62129856897103)) (.fork (leaf 40669405231) (leaf 61029808201775))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 118] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 119] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 22 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x24825abc49109552d5615c8b538e4207325a8c5d70642003a5a7c8a309c929965318489083226fc0ca4b4d969a1f5c0c38a64969b26fc0ca4a6d8a5a29b25a5c3c1054229345a4c29506a92d1e5a086ac968b08bc14a835507ae13b43f24b43883e15241e04b4191f61842526ca4d02f9293e5278098967f1e045324a638162298a530c7f114c12cf62d8828a96771c3c20a4b3982021f4a59bc4cb03912cd61a6802096670be43be4b318906060a597c8430ab12cb611e86b496570f1c0564b29913a170a593c2a50e692c96217811a96470d840194b2191a217c258fc2cf0eb12c7622c81569637206c2904b19841e19d258bc38f00e52c5625981b4962724443134b11860e1e1a587c8510ad52c3612386cc9617123452b4b098316295a583c84d14ad2c162b28a569607090c52b4b018d8a295a57fc6070a292bf6303820295f7181c3334af994ae0e8c2bf4af794ae023c2bf49ff93fe295a57ac4c714ad2bce00e8a5695e3240c52b4aef8ef6295a576c18114ad2bae1378a5695d3295c3788a5895cf295c0718a5895cb295c2578a5895c7295c0d98a5895c3295c1998a5895bf295c0088a5895bb295c4878a5895b7295c3128a5895b3295c1828a5895af295c3c28a5895ab295c350857e95a721b452b4ad18b12295a567c26d14ad2b3630389089597181c01a4ac986ce2962563c03714b12b1646a8a58958717cc52c4ac185ae296255fca590046097a4bec97d14b12af652c861f04bd2aee44f8a589573171452c4ab7854e296255ac73714b12ace2188a589563047452c4aaf8fde2962556c4e314b12aae0eb8a5895530d8c52c4aa794ae18a452c4aa594ae0c2452c4aa38f122962550ca59091e295a54fca590d9e295a54eca5707b6296254dca59017e295a54cca59115a295a54bca590ba2295a54aca590566295a549ca5911b6295a548ca59047e097a547ca590d7a097a4b7c96f14b12a3652c825314ad2a2e1f48a589513031c52c4a87916e2962542c2bd14b12a0e3a18a589503181c0e04a7f913a170c0684a7d8b8211fc262869504421f440a687790ff60f0c0354a7b8e5e09aa53cc00f14ef0c842314a5194a213441504a7394b225f452d4a758fca17642498a7109da0f5c53a8a51142229a416483e705420c4c26882450246058c5394a75852a0d541504a738b3e29aa538ca110a5a29b2537c52d142629b637e8a6b930e0d6a534ca4d11f626bc4d6822f02fa18445294a6790a215ac12c4a658b92298e0ec8a61926224bc4dd89bd088a22e42cb82d50cf5297e14a835507ad29762bb894d04ad296e109805294af21c452b4a598b1e295e34b83a694ab0f044d586ac94a70f0451786ac94a3224c527c835149b23ec1784a4b8c2e1282524c17f0941291e41c84a0948b15342504a43846a1282520c6a5094128fe1db84a0947b135c2504a3b8056128251cc8c7094128de2f284a0946b07ec2504a338942098c0ce4a3189421eac0ce4a2f89420c9c0ce4a2d89f615fa515c1e90afd28a632b857e944f0dcc2bf4a25809215fa511c8e90afd28860e886e0943f00c43704a1d919a1b8250dc7550dc1286637586e0942f0fe43704a158c6e1b82509c6e101960fc2508c6e1117a0fc2507c6e10e8e0fc2506c4a1036e0352505c4a1066e0352504c4a1002a0352503c4a112260352502c6e10dce0c92501c6e107ea0c92500c6e10f660c924ffc8870afd27f61ab857e93f715fc014825e93f315fc161825e93ef15fc3a7825e93eb15fc330825e93e715fc02e825e93e30c9404b86e093df0f9406a49ed81aa11043d349eb81aa200c3d349e981aa07ac3d349e781aa0dd43d349e581aa012c3d349e381aa23ac3d349e181aa1bb419249df81aa0fec19249dd8c4215fa4edc2fb0afd27663bf857e93af0c9424380d493ab0c942ae80d493a7039419249d18f7a0c924e7c4b70649273600b83249397245419249c98c5a0c924e3c30b064927163c6832493870c94095800093830c940218000937f0c9446f8000937b0c942fd800093770c9416f80009373109c0ce49b780c606724dac19d124a12824d9c19d0c7e12824d8c31d033926be0ce825b094126b60ce88c1094126ae0ce874d094126a61cf825e934f021c12f49a58b52097a4d1c28504bd2686384825e933f01a41f8499d90d20fc24cdc3f707e1266606e83f0932f1ed41f84995894e0fc24c9c49707e126460c983f0931f15d41f8498d84aa0fc24c5c3f1100e1b824c4c3f109fe1b824c3c3f1074a1b824c2c19d024a1e9a4c1c19d0fee1e9a4c0c19d09de1e9a4bfc19d03be1e9a4bec90704bd25ee12f80610afd25e62c1825e92ef097c132857e92eb097c372857e92e7097c06b857e92e3097c31e857e92df0f3c12f496d8ade1e9a4b5c3df0f4d25a606087a692cf22c43d349658baa1e9a4b1c64f0f4d258647087a692bf17f43d3495d85c21e9a4adc7a70d1603524acc7a7010a03524abc7a710fe03524aac5a70f4d254e3d380f701a925463d384c101a9253e3d388ff01a925363d3847b01a9252e3d38443000125263d381330001251e3d388050001251612f82cd0afd250e0aa825e9283206412f493f8a3e097a49ec20d04bd24ee338825e92730e3412f4937867a000249ac019000124ce00084d3064924c60008383064924be000805b064924b600088610649) (ReplayFast.packedGroup 6 0x2ed65da80c506262f7414a8a4d081232042964b8f971e1eda643c31307cd2e663db8b9914c932163018c83811a29ee2628b4588fe310e2e08c7d98fa0e2c6214a7182a631fe63f8a71168a29ea640cb45059131fe5028a7098fb0d7c4e0826a98f727041354c79962e0a3440e4c778a9e08c43a58c7592de211c555850498e72b1413f846e98e32c942664c6f961e003c3fa857904fa00ea636c58b06352d065428977151e2adc54087c7112a04f45c24bcb92ee051402c8a8f170a2a745404b45935e26b45a24c59962e2072531ca6304ad29be589821e98c326245478a9f18c12cfe55e810303e1297659e846f132e1832532c9bf032a27b44f4841914ca2cfc52e4a6b957a0dc437c81f1185b30b41cc4a13938609ac5098115135a26bc3588a6b14de31643568b41179529ae535861a971b03845c64c6b967a2a8454e88f493c32ca43d689e098d3255c0f14c67940e283439d4c3f919630fa632c69315c22212631c8d30a4d31863cd8a9d03522a0423a827a98bf2254331897892bf20242248297076a08643a281f100a625a44af895498bb14242244c5b889214243a24c59986229ba62bc74111d9315634a87d098a725bc0fa4a4f949e0a82536c429153a16ea5b4c9fd0e762da42104a718a5a102418980c503da05c4143801b0aaa1fac39786b104d6186c5388a6b8822124c29f85d906ed2d165a28c31168d284e4e18a1314d609ac18981150d62186c208853f06ee17641f38493059228145364c518d020de2627c4df0415294e4c48a8f11e604f444a87c70c662a04550879a94d3107c4bf8983135a26bc5348a530b6e09740518ac5033d2e7e5cf8542989b2c8447189cb09e92e164b78b84989725bc0e78ab903e931264d180e8988f27fc58d8798969329a45a482a094ab015c54f876e949b28cc518822f149a2d0452a4c45961e045c37b876a973303845cc4c43971e1eda620c4390661296e4be8b1b156a296a61dcb1b157a30ea61fc69d080930f63948585022130ee3df8ab30a0130e640b86e8986f08bc2db4c3593fe04d43cc4c33856a247c50a4bb182ee223253acb1b13fe1e6253dc2c9176a07b40b88287003615543f58a7b0d6229d45d84c31945e297e1e08a5f054130be1bc8c2d8d020afa615c34305b130a65df8768984f05d46044c2588322cfc2bb4c23843e308653b891c983f14241304a058fca13b450283d6976f0fac5db8316983b1ac408a4c1b868602a2502ca331409306656887fb0b55281650289ab0d5a0a845a08c1786aa08bc14a4c159592249a609c41f076615243b98a5498232c8c0f34c0f8d2a03f2606c297000e26c2605c7c5092530264ff8b1b0f31301e5f283d709da1f925fcc46d140e2fe2602c58717dd29ae5098b9314d5300e59589269803243405c4bff8922069a5fec4570dd12fee59c85ed0f812fe65068a090ae604141d682b50b9607745f1882700752fde59d869e97eb14fc385820497772eec3f24bf38f6e1bbc24e4bf181460f0452685b697df2c0c30c8b80975314fc208861b047601ac05289010cd61de43e8882d1752053426d826907ba02cc5f14bed89b60c840594beb94de124a5f4c41f0d5a2f9e3b983b297cb11cc117829506aa0a825eec40917ba14b25edcb450a5a102418985d907ce124c16487c517b61a125f1c43713f6047a5c7c4ad171d2e360cc8b8c94a329442b34b4d84522d325dacbb504a12e4e5c9859e94a711cc5294bd797ae1f725f0c8a9121a0a825efc26b09be19ba5eec2a10fca0d545dd4bdb94620f0415087e50a92192c20f890d11512f663bc83c297af1ab43b986a297ab2ca44f04bd387fe15040ea4bd18642175a5e7c41f14a70ecc2a4877314a52e0656a8b80979b2c8c32a4bc190ce2f024eac32110f92b364ea8acc968b2d141504bcb968a0a825e4c6c70e592f1e1478622978b053403584650476104430d4a05940a0a825e1c46508212f0656a8b0b0eee2e025d6c61b17592efe12488b2977b192c3424bbb87ae13b25b5cb6b10b92ee61a18280976f04ec02a883094b32c5c52c4a57916a23b252cc3910cee29640938a56976b246413c8b9382c62e4c5288244975302943bc8ba90fa12ece30d86b097432e842a14bb18c360ddc5d7c53f08212eb611d806a949f0d5452780a29757214c39e4ba98a7e20b4208814d0c362e9411d826900d52e9e2488600974b232457485e697471b643a44ba180aa1edc09d86ef093a0faa5cfc3eb027601525cec34302c9281651883c114bf1f945268a5f09d927864f08a05141606825cdc0ef10b12e6642e8b978d32033c28188f0972b1bf42494b9382461f925c0c06f11c62e043364b91967210125c7c57b171b22fc0f9860907562d325c5c14d00d620b41e187d10ef12e2659788730ad92e1e5478ab1170b23cc4cd85049707122c558850497031c8415c4b7d93b628345038b7c96ff10e40904b6593b62d925bec5e109d22d640cb4b7b844a2de63db81ab0dde1e7a5bbc9b307092dd649c8b0f05d62dce0b9896704452dc634c87b711e20384281885d019d2d7658d89ff12420cc4457824909aa00245ae4b6f937611125b6c4e50d76095a5b5c0e10f6d2da642986be96cf2af413a837a96c32c6c5b04b658bc2065a5b1c72111492d860ba879896bf0d0c1d64b5d8f3211dc4fe4b5b90a60caa5acc8a50e42)) (q (ReplayFast.packedGroup 6 0xbf2627c1950832122260ec2570dae157c21a4a6184ae1b5c35d8a6098030a84600872c982f305c1504b9385420c0c1574c8786b60b245c98c86972b2e541ad4b9b97360d6a641c2c908a6320c45a804c968b0b242048c8694af295c1644c85990a0aec1644a7b94f608840a64bc3829a2f745e14a4d949a16b41024c0f840a303c5a24c8184d619ac640834918393226135806b191220fc08a4b8f84d61ba46278b8e976709ac5d981149c2f00942bb4e158782028c2a4871c97af2f5c1e04be781461ab45f3871c986f30dc0514bb5976a13f42294e138cb2114a647c66b00d632046474e118cd601ac63e89010785383e33589010149310e62182f70cd52f660358bd918f929463f2872d14a213b25decbbd0fc931fe3f2803d00fd2ff663f8bfc92f31a04287897895031a042058a809c1b1a041c44e0b8d020e62704c6810071381e34088e69c0b1a043a54aa38a120cd45514e038a1203c45404e018a1207da6ffc50911b137f6284806c9bf714241684df98a1208e26fbc509040128d609c87511469285609c84a9142927f609c842113f937d609c85ce9be704e44944df1827223da6f7c1390aad37b621c81af142937ae21c810b13f933a621c887519d137a621c80ea9bcf10e429e4de58872248a6f1c4390f21378621c802c9bbf10e416d4ddd88720f2a6edc43907a13766190832f1429375e190859519d1375619082ec9ba70c8410e4dd186421e2a6e7c0c9108a34624aac0c90eca2552634c0c9056e31a26e6c0c904f62a026e5c0c91175372606485de9b8f03240f749b191121ebc4d84dc5911212d45514dc39112203c4bc4b77911211445bb4dc1911208526dfc889028136f644485dc9b7722241604db9894a0e546744db7894a21026dac3430a1a28d268ac34305b234524f7c3430daa27ba6d9c3430dea33a26d8c343037536be1a181849b5b0d0c06c4dab8686215265dc5b9053632ea672c5b90a2e339265fc5b9061a32fa6d4c5b9043225526d3c5b9112d36962dc83009b4716e44004da18b7216fa6cfc5b9070d36762dc86da9b3716e422d4d998b7212fa6cbc511065226c26cac51100262a8a6c9c5110a6e25526c8c51103fe2dda6c7c5110ffa31a26c6c5110f8e2a026c5c5110dc5362628885f49b0f14440984d858a2221aa6c1c6d7079a10d25b7c6d711462982631c8b90bb6318c5b74d818e42203451a4d7f8e42003450a4aeb8e4221bc5754d7d8e4213544fe4d7b8e42093c4f74d798e421d6a6bbc72107e535d6390818c9ae71c842f54d71846e32ea6b7c09d197535b61dc8cba9ad724ac65d4d698ea62dda6b3c81116ed35960a58b769ac719145bb4d6181b626c26afc1a3136135760fe89789ab711344bc4d59867232fa6abc12d18d1355621e8c689aa71cfc6344d5189e631a26a7c50b18d1353641289549a9705ac4aa4d4988c225526a3c6ff1501351602c8a809a87051c51a4d41858a28d269fc7b9142934f63ef89fc9a770dac68a4d39832227ba69bc85713dd34d603b8ce89a6709cc6744c23837e2162630c77901492d364788b4c98df2ce46374a5398c2294a613cb1315d22b8c6118c26980b2c844c48a2b180930f65898c3c98e72cf46394b73961e2dca624cb39189130665898c18982b2cac60a4b2d965a108a698cb2d0e3d34be59580029a5b2cbc3684d2b964a106a694cb250e2d349e59287d89a4b2c4c44c4d23966a103a690cb0f0935347e587885a9a3b2c3c2bc4d1b961e1e7268ccaa5015d345e59785309a2b25643b04d13961e1daa688cb170fd9343e58b84e09a1b2c4c3944d0b967a11ba684cb2b089d341e57b81bc9a0b2cf436e4d0396560522680cb2b058d33fe58983a099fb2c4c0454cfb965a1f3267ccb2d068933de59680f499eb2cb40e24cf396420dba678cb2103c933be590804499db2c4c2d54ceb964213d2674c9330801339e59e88f499cb262c33449f193e202ea671cb1702b13386597856c99bf2c4c0884cdd96260a7266dcb2b033d3366590808899af2c844414cd59642086a669caa70f05334659283d4999f2ce40744ccd967212ea665cb0f04453326590853a998f2c843484cc596721be2661c9890f353306587882e997f25643c74cbd961e05ca65dc9b50e4d32e659387a0996f2c9405b4cb5964a158a659cb250d8532c656a806e995f2c843284cad967200ea655cb0f032d326655e8c989857256422a8af1075205d4613876118560c52654ca0916661ae259fcb1b167d31a64be8c6894d32cac5344c0995e2302261acb1b18692fee1718bfa94e72c6c5394ba596562e9255fcb1318c92a065478a8096ef2afc5bb4a55967a2952536cb1314d9329e59587a91542128a652cb390f812d864ff8b609947122c6254ca195e2309a64fcb2b12fe260c18c8a8b094532760a6882d0fa1326e21c854499332c6c0294c97962e1cca64ac5e113b6299a63dcb990cde137c63d4c93923a324619086b2991f0d2411d4c8d8faa30ea645c4530fa2196434a4b69964a0412633c167027e1ddc2c38083145625144ff8c6716d22ce450889410fe628d44eb8b23101a1d44390813909d60c3c01d85730da52da62e583430a1a28d2633c945167228ac56a8a07141a319c5b488a50e4213ac309803a96df165c4978b6e97631b643a4837d1761322600d8c81850e29360b88bdd83da) (q (ReplayFast.packedGroup 6 0x3cd27accad9192d3d5e5788ca1184230627aace011a153d4e2e68ac11b213d467058d649e9f329c1038b289e9b222c65f4f4b89ba314a7a4c5bd14a53d1e55b83bf1c653c665768f189e8b25046ad4f43956e38c27a0c0a11c653cfe0538673025e334279ecab90d5638ca79dcda50ca632cc62486f318193ce60408cde9e6f30d479ac167182535565408d549e670dc46674f319b82196a797cab9186d3cb64bf8985042d3cae54d8a991ab53ca654d8103021a317c4db8c0c99671cc43298cb29e4f31a40484d51928638dc71a8a9f153a040c6348d51181a26a46b44f238cb623bc6de8f231b1d3c966de8d529e472a7471b4f21956638b278fc2710ca6029c6594f1d84fe3a5a73ec9a91cf93c6e60b816701063b8278cc225188d3c5e60b85a30a663b8278ac271003d3bbe5d78eef18c13c4e6208d1a9dd33ba45f14f1194ee399a787cd1506293c363dd8e129e1317344d48f089e1709c46684f099582358a783cac11ac53bce4a18ef29e0b2ac4781ce93013638b2780ce2d1076344a77fcc75176d3bf608b8d129df702f44d18d6296b32d646554ef99582342a77bc08302ce0b745f84ef5956638da779ca890d96353a778c43b18053bbe5fa841d17593bb65418ede9927324c6874eeb950a25047654ee98b962d7c6944bed97da2e92773c653199d3b961ec8ac91ac53b6e4628a3314623b6a771ca331462305c770c9ab1695385e5e3894d16d92fc65f88c37135726ac5a34c1d921630746c1894d1c2d3b7e4a18edd9156353a76dce35118a040c71b8b47153e2a745a180bd1a9e25dc6b14ed98faa38d276bcb4716853b5662e87451c6d2d565aa8cf09da7002c7414ed19c322fcc5cf4ecf84e2194c6684cc1822e3302766c3bf19993b2e24c8d449cf7393c4908d1a9423284473d4ec9930e2e52763cd251d8b37e43a24ec39456019c7104c31986214b2760c5b31a353afe4a78951178e298a75ecaa515e22bbc75c8a711d770d3c7174eb997fa2fca75bc9ed1b693ad64fe81b09d6726fc6278c2516de278c43b8a629d6317644c38c87172a28142964eaf85562d1a4d8c5731959389e5ec8c550bb2295c1bb8c7b175e2eb25c5cbc714c52f166278c2513c6298a5eecbdd035a18d45e24c7d98fa002c24c8b8a94fb29f463e4ead97be2e3c4df8ead16d62e5a756cc4f12723ab47358939151e2af41cb8a871c4e196c4778dbd1b1e38d4081810d1b8626dc4d84e27950e0e5c49c8a8f157a344c665883b0e4638d415f8447150225e46c78991136e183c7134ead94c6278c61284030faa045c71a82bf18a2344a755cc1b192d39b670c8e6c9d4b37e466f8aa3063e3a92754cab11c613a9e62a8c0f02262f62752c3471c793a8e6288ea19c621a9c6894e9f98a2344a74ec3fd06953a6e64e8bd89d3316341a54e979566337a74acd130d4e3a4e5588e309d2327747274b6d9c322db2747cbaf18c2383c7468e8319393a365d78c611c1e002c64e4e899c323a22745cc25189e25345314e8994c22dbc4a68bc6990b315c6428c5518c231ea743c7e31c993a1647285ed19893a0e4a08a8b1a893a060498d1e982711cc6094e7f96d62e5a73dcbbd1cf539f646284731b962d0c61b8ac11ad139ee4c38b9a9cf31cac67d4e779b820da273acbbd1ce72f3c5f04c3f91ca30fa738c9bf1c3225444a78e6c9caf26144bf8e571c1d39be4bf8981099139b65b78a6113c62f1a735c9511cd6253c4f18a63137e313a735c9bf184939a64e08bde9ccf2b3c6764e65938226fc6bf4e63929e298c4a889c1137e2ecc5e3851d1741396e4a88b6f178e27045cf8bb31cb539864d789ad1cbf30dc5f88a2f168d395672a8bc698c726f46314e5d9c2e2982509ca131cb714745f94e59882e115468d8a7914dd395e0b089771041395670c89e316d92f3e4d789ad08e62f3a4a9c95112a6318c5a789bf178d2e064c48b21170130ee2948b0f187630bc3b54bef964226245f74bc19312288c5e04e53957a2c6c1a78500987f2ce44d28c3e96fb2c3c5138b7c9ca32a4c284864d0bed334e09c835319a5341e4ab84a504ee341a661ca930b7201042fb4a91952214443198cc293e31c8436489f09c9f255c39087c31a0d3936548819b1985392e2b489f09c93255c37d8d069c8f255c0768d069c8b255c2038d0698cb2c4c33c845518c931ce55d8c72970725bc5c14e43967605ea720c96f0cb92d9e58d8b669c7f2c7c3f34e3d963a037a5e6c985179930464c28c109c7725fc598884e9c732cc45038522928f2c444a387b09c6f2af458d80529c6b2af458d837a9c6725bc4794e3192de1412717cabd163607c2716cabd1636140259bcb37067538ae5998a090ab538a65998a0907912d965878b6495f72cc4503821096472cc4503815a9407280c5918a0d0da5252e5018b23141a092a594cb291296230a566c9450e420d445664a7f929629fa500cb1d14022bea57fcb1d14022bfa57ecb1d14022bf2713c97b0d0205b43474e2592f6144429c868e9c4725ec414868e9963262409c8815196138864c484390a3632c270fc989064208246584e1d93121c843368cb09c3726240a88cb094e31edc0d58a710b1618ea5c6c7b7171a06aa636c7b714e231b25d1c31717460df42354b4d862e2d340678502978f06545e38576984b30940ca4bb19762065270cc195051e) (ReplayFast.packedGroup 6 0x3e347138fb9156e27743898a851eda295c7248ab7150a277452b884718ea31dc24a8711101230f46cd8b2f0e060d0452c8a7b19062cec7da89210b4a121468f8cf90c1638a2724cb8d044a2bb478c80090c6224745ad8c411f6a324468f8a7b1eb22c9c305870306322b646078c3d1c920eec2a786a9166236747038d8b1e9e33527dccc2516d62e5a7dbcf6b18f63e347b68e7f13ba1c4c68d81b116b63c645c68a85125e24c463a88091b5227743898d1b03622d6c78c8b8d18ea36ec41e8ab71eda295c4908fb514f6352c61e8fb708962adc4ee87131a36003c5e889211eda25a44b28fb915c22bb47278b8d108e31d4404813d1b76366c6ce8d8b107a338c61e8a971f653ee64b2896908962adc4ee87131a3606c45ad800f17a218e47b68c35188e08945c6884718ea202409e8dbb1b3636746c5883d19c630f454b8fb31cf62b9c5ae8a2d1b693ede3818e269f8f318c7e38fb7171e24e45428f6b18f612e477e865b11de013c6dd8d8d1bf22a147dd8b8d15da0bbc11289dd1eda3c64318891d062a32447dc89c71f1a3d646878ab715b230f46928e4f10ca0e4c64180951b693ee67c68b1d1eda2adc6a58e33187a34945c68b350f9e2cbc4328f191c4e320c004872b1f713f1e6128b6b172d3f1666f8d2510ca251a7e1cdbb107a337a7dec6471f7a076a74fcc751c62251c3538e9f0a253efe3f08fbe9f832adc71987cf18793efe68187ad1a113ef62368a029f772ab424a8d249f732efc6794fb7927230ec6128b6b172d30ee08b87d5187538a65218e289f6b277456988731c9d352e55b8c75092a36ec41e8d249f672cbc52b8b3110e629ec3ba8c8316521cac6978b1d19e13ab6225872b1956375c0074ec5956632347628c3c9d8f2acc7638e2c9f033e047d78f811f4e3ab44df8bdf1ed63ecc5788c7b13763db473f8f9114ae2b3c4ee8c630cf21c4c7cb8e7b1a363e345c68b31072621cc31c8921001e06c44238aab14f636ac5af8daf16c629dc5ad8bab1bea2a2c5378ced188e30d458888cf13a22cbc58c870119522cb471383191a953ece5ef8f6b171e39fc7c889dd18c619e43898d1b1f1a003c53b8e7f15623ecc5778b8d069e31d462e87451c5d3ece5588acf14de17bc5c6834f18ea31743a28e2e9f573eac68d4fb1956231d462d8e529f5f26fc7bf4fad93b63ea47d5cc4115e200246234fa98896299a789cf1300112cb622585d31a4e1fe45138cad104e280c3f94da79b4e2afa53fca2b0b0e32c26d3c9d119dd352e63a8809027a366c6c58ce3152e300a7d3cbdf137e3e3e7c78b6e9d5b3e0475689bf1efd3ab67c089bf17be3ab47b5892f18f63db473f8931159e24e47c68fa71cfe3e3449c8acf1eda295c5788d4b16d62e5c612896b12d225946d3893913ba2b3c727887314f62a2c7c388ef0ee22dca6d3c16f0c62311c1128b8d18ea211c5558809027a36ec6cd8d9d1b4e196c6718b73152a3e1c6c68a7b14fe0d1c2a88b2d190605a44678cfe9a9724e473f89dd125e24c47b68d4b1c9e18c46238225171a31d44048dbb1b52196c77e4fa79c4e05747cb8b8d18ea20246dd8da90cb61bdc77e4dfd932226dc158860f1c7a37f47114fa5938e33fa7d1c93b0ee2332a7bfc94d17be3dfa7d0c48b005e39027cfc9dd072628b44fe8e489f3b3e746f48ddf0a5e33a414f8b369f3b044c1138ce89f3717bc7ac4f9995163e1a7cbcaf1044a17bc6238f95984229ba6a5c93910e629ec54583191f0e2a044778efd1a9527c654989f09f27044c1138db29cff39fc7bb4f8596e23dda7c8cb4f1f1f39fc6274f7f96e230927c6cb6b16993e065ef8f811f1a2dac5cb8f7f17be3ab47c78ead17be3dac7c88c7b02ea32847b68a5712762bc418a86311aee2d4c48e8a77192230ac543845514861dc47c2865b11de36ec6c68c75163a0c645c68a7b1eb22b4456d8cff1d6e05a42c98f889f0b2a1c49d8a57197a1cc43538c0f0552320c26e8f849f232f7c5b58b4c9f1f3db47138ca1123a324453b817515e22dac63d8a5708aa05746158abf14de2ccc5a68b2f14fa2b647ac8b8d18ea36ec2d78f8a9f1b278c7bb8f69172d3e2e33e82b106953e265ea8d089f0f0c646c64f859c8204f46dd8d8d008e0c6453d8ad1029e33fc5978cd89ecf1cc47b34e959d2a20ec04d8d131d5231740274f839552394a7acc2ef192d3a5649c8ab11c5a0afc7028c511d2938e63fd870701f2280c3f98be3145a38e27bdca8b1ef53e065ef8f6f1f022dac5cb8f7f17be2dac7b589db0b6631ec7b68a57150e24fc33c8f711a362d340d88b5b19422e3c7ac8f831eb219e45b58b4d127e2a1c7b68a571f0a0afc7028a8118ea0c645c68a7b15de2b4472c4f859562084c7164f8394fa3e0c6de82130562354a7c1cab11c5d3e064f18f771ed22e5a7bfcb6f137e313a7bec29f1b653d662d986791a3618e460d845516320d3c5c68aef05de3d6472c4f7b8632363409e8b849ef326fc7364f7794c626fc6274f75980231fa7b9cab1176d3dc633c8c6514f2346a7b7cbdf18c62d3c5b58b97137e313a631c93118c53db65b88e6a9ed717641bb8baf1886383c62a8c7b14ae39ac5cb8bdf16d53da65ef8b6a9ecf0a4465e4f658d4e32f2741c00b1d053d8e5fa8f618e6232f27afc9a907b20e6a7aec2b11a9d3d6e4b781451ab6072c7184f358106)))) (q (q (ReplayFast.packedGroup 6 0x308c5bc8b7b05de2bb478c8009123a0c546208c911a36347c4e385e10c1631fc7ac8d0f17ea2b6c59d8d3118aa315c6118c7f164e379c5d78bb30a3a2fcc7358bb7150a025414983b11b6a348c6f68a2d1c423b0c58e8c9d168229a464f8c0110c637047664d319c26081c698857d04662f3c6dd8f47180133ee0af8c389f9317641bb8baf17662a147c08c6118aa38a47e48c39156633ec43d8e97107a36f471b4cfb8bb20ddc5d78bb31f02318462a8e291f9230e45598f010a3a2a147b58bad19f627a44f68a071412282c5068a6317e62e7c5d48ec5178d33ee52b8e6b17e62e5c5db8cfb0a4a1c4c4ed8fb11d8e2de4588886505de3ab47094cfb9d2e33ec41e49539456019c32349e58a4a276c3f48eac97cf11cc4d789ad17ce28bc70a4c839afa28ac6bf4e9f9e06295c4a88bf3173e3952781c9e917422db267dcdbb17093f267b58f010bb20ddc5d78bb30a3a3e046308fc91cd62fcc67d8377175e2ecc28e8bf31cd62a145db8ab71e0631541bb8baf176614745f98e6b08961c4c4ed85251956003c5db8ab703622d6c5e889210c722e5c5428b2f1d3e2bb45bc8c751b7620f46928b1110ca3df47098d7f0e56286a74fcbaf16c2398c7da80f319393c0e66f883d1b762e1267dcbad10f63f045db4fc99ed63c042ec8377175e2ecc28e8f8118c2315452b89e913da29945318bf3173e2f1c7e48377175e2ecc28e8bf314ca28345058a09140e2a146308c55165e2ea41a087031c26327467d8d4b176d3f265db8a85156e30f441e8dbb17093f065428ab719be20f46dd8b849437161c6784cf79f7629b45bc8b110526343a67dca65172e282c5048b7916f60bbc5768cfb19ee18c453a4cf79416281c5a98d7f00ce2e9267dc7e9077a0ec467d8d0f1bde0e725d4cb2f0e26276c6308c5506ee2ebc5d68525089632ac5d486391242003c3ba8bb916c62f4470984e90e5628ac67b8cef14363992780c5d906ee2ebc5d9851d1e022fcc7c08c6118aa253c52b8a65129a2e7c4f68bc7169e318c7248bb69e0317641bb8baf176614745428a8f125a3e046308c551c523c042ec8377175e2ecc28e8f8118c231547e08a5712a239ac5f98b97173e2edc55b8fc915da2de463a813d1b76196c41e8e5518c6207c4a88e5518c62a141bb8cdf1e0636145428e9f13c62db46318939190636327e4c377175e2ecc28e8bf31cd62edc1bb8baf176614745f98b9f1f9227944f18b6d103e318a4f2c377175e2ecc28e8bf3173e398c4f2881f12a53c0661c8abd15663c044f489ed14c62fcc5cf8b6d178e318c49c8c3a9e03295c4a889ad17e62e7c72a8c630a5224e47808cdf1a4a21947298ccb1a2620ec23c86a70e463c843988137057e111c3a28d9f1b42383454089791e06251c71f89911c4a3a9448b859119c9394e302865b1b3e36f472989469e0320f42a78dbd18a23c027e6c7711996071c7e5cdc701213c3e18c8c9f1d47373402f4e559caa2d3a74fcd85150a2ebc73189e512a624e46418d8c9f933f2455b8a8506ee3a7c4f18b6d18c624e4751887b19bd3a7e55b8a85175e398c4f28953127221ec7518cde9f93318455b8e6b172e2a141bb8baf1f9205d45bd8e6318ea279409e8dbb12a6361441e893919be320c6c64fc9956e25447e489e316da318c49c83a91d4624e455b8a85125a31541bb8d2519be2c444328e131d3e36ec32d8d130e622fd41548f0e9f932adc4a88377175e398c4f2895312723a8c49c8ab7150a24b46928cdf10ca3a7c09e8d8519063632781c93919960d1c6c649d5956e05145c24f0f9e1e29d2751c83d0a9e36ec7514c8381e6261c71e4fc1950a318462a8377175e27a44f68a09141629945318b9717e62e7c5db8bc716da2adc6318f4f127212e432d88ef009e352c6dd8d8d1bf22de45bd8fc1187a34945768bad165e21945888c831c26275473c4e299eda295c5b88a6499f337e474b4c83923a311a767c5b51d9d3d3e49c81170972344a7dcc9391df93f1e2158cc49f033e047e389bf1f713ebe43b8a8310f63a5a763cab31d8e349404d883d1b7638c27dccbdf16d62e5c6278b4f1f72318c7d789bb07522a0c4a78f6b169a2adc7a78bdf16d62e5c6278b4f1f72318c7d78c7b00f22dac5a68ab7075224fc541894f1ed6320c0ba8f6b13b60ea452b835d05de2bb478c80090c62247418a8c411bce32446d78d151a36347c7ac8d0f0a4a17843058adb1492389c7158d8107620a4c5168d7f1a4638747618b1d14f636343818cf899072e3463a813d1b76363441e8b1d1a4a337c48d8b2f190638a443d8e269e9f2e3c43b8fb1171a0d741778f4f1c4e21ec74b883d1b7636f47814fb3821a317a7a7c9db089614946558639124236ac7be8f9316c6280c6aa8a2b1afd355649f87f309d22c745988d549efb23e47be4e2993b6112c292872b1a3e2d465a88cf099f31aa466f4fb997be2dac5a68e498b3224fc5478a8312fa2adc7248c75027a36ec6c28d8f1b1a196c41e8d131f46337c39187a31f72317a724cab70b3224fc4968a83129a3edc68986a71c6220246dd8d9f107a3f127dcc9911c793ede541894d0c0a013c6cf8df91f893f1e5ef89bf1f8e278c5318c4f1ed22e5a7e3cf811cfe3e447e38f6b1cfe3db463d8fb71f1a3ee45598c8d057e38145c24fb9984a2dac5cb4fb7971e3edc29289cb138e) (q (ReplayFast.packedGroup 6 0x2e7c498892f0bb20ddc6db815d1d5a2aac63a8be710120b9c49c8931125e256c5b9867d1b5136de7138d551b6e3d9c5fa8b0d18ea04f433e8c451b253b1e61c8e3918c624e45f98a651d2a2eda762c21304ea2e2a766c5d906ee2c9c305844b17ea389c32983bf194938e6201839717153dce58e8d44965b1bdc33e8d9298ef15cc5b44e47944e0f8c6564f0d9622233c65f83fd1c253ba603d8dea961b089c5328b97141a28245bc8ead1e32272c0048c9b1a5136de4f689e9164e2dcc7c34f63964e11b47b14ead94ca2e5c5bc8b7b1e323e5c48e8ad919223e6a6a1c939126224bc4ad8a0d1412281c63085d906ee2ebc6a1893912b635546898ead0d4e04f426e8e409a872eb46a18db7155631d47508be710123ee46898da9161a1cc45438bf51b1a044c58e8ee89b6f29945cb8b7905de17bc5bd89390bb20ddc0ae8d43183e344c0ae82ef0bde24e45068a0718aa0ddc4778dc701222f9c54e8d8d163a2f8c12085cb1b6e2e9c7c98f9b17ea2b644478cfd165e237478689049aab196c6dd8e23891613747204c1f941a2824586873117ea044c6dc81791a512f9e32d8dbb1709350e49c892f12b6315462b8c230bb20ddc593813f08da332c5fa86050cb6368c6e08c7f18223cec6004cbd8dee3e1e33e8b8a9f9326fc2ec8377175e3f245348bb313d227b47c34cd999be21946924f878a3a2e847444ba995e22de45bd8f19123a29dc6488cff15b23e6a756c939126224bc77e8fa31b253a8609e88ef1d4129a67c08c6118aa17641bb8baf176614746988fc91c523dac52b8377175e2ecc28e8bf3173e39c47358b9718c231545348377175e2ecc28e8bf3173e39c47358c6118aa315c61189391d5a2ea449c8377175e2ecc28e8bf3173e39c45978f87187211741bb8baf1766147449c8b2f1f0e30e45f98e6b1d2a2eda5d4cba91e1e32740b481291c261dc45db8c7f19b2320c32f8145197a1a9c26e8e40975324e44bf898106ee2ebc5d9851d1f0e30e422e8fcc9d5b0ddc5d78bb30a3a2fcc5cf8e7118c22eb47568ba902ba0ddc5d78bb3165e350c22e8c3897532ea45f98b9f1ce205746a187fb0ba63274173897f1302315462b8c2317ce217c2644be798fe2a2c4bf898313022e4c5f38ac519b6362c20984c89753117461c4ead9d5a2cbc3fd85d3193a2ea45458939135a25fc4c18a8f153e2a6466d88630b02307c6288a811996344c0d6860f0e46388c6e14ba992722ebc5d9851d17e6315462b8c23175231fc54589391cd625fc4c18b9317ce2b1466d88630b0236ec6288d130d4e3552756cbaf176614745f9815d127239ac5d78ead15e2308473189dd1cce3c440b782e50726391c6c04ead98723a545db4a6998c6276c33c871314d20ddc5d78bb30a3a2fcc389867913b639ac5cb8c551d5a112c65586391242003c5b18d7914ee31dc5968c391ee6316c71c4a699a362eb431c800f176e306c53b8c77165e29a44ed8d1b03622d6c4908e6b172e2ebc7d58ca116f6398c63a8fb5027a32746c58c9e94d330e47b98c5b16f22bbc2f78a6f15b22b3c7cd82e91d7d2d061a78e2e9bcf2b4464e4e3996f22bbc53b8dab137617bc1778f9314de375c5678e3898b70d3c63a8c5b1c5d2cb646e86790e26276c2258cab036237d45d58b5b001e29dc4908b630c7236bc5af8dab188226ec5788fad194230d43808e6319522b3c7228a6f072627445964c778cf239ac5cb851d18ae308c1bb8baf18ca398c7338abf15e22bd45778b11119e30e45bc8e1318fe0d3c63a8847028a20246418d9b0d822962641cbe71725336679e86ab1b76011c0a78cd89e1f2a2c7874cfb965e31541bb82f5097a384c64e88cf1a5f2b4467e4f8797e62e7c735897f1306350c4e38bb71f0e2bc45688cff02de0b947da8b5b19423afa7c3cc9d06322a2c7c38a81153e16046974f879f3204f45c24d43975e2bc46108e6313ba399c78882e514ee0e4c5ad8c351a8535567188bb69c8f2d6c61a4c2188aa32846108abe9e232b3c7888e4697532ecc28e8bf31cd6197c0a28d130d4e38c45db4f01976614727e4cfc900f217647b58f8118c231547808fc9129e295c5d48377175e2ecc28e8bf314ca28345038d551c4e3e1c55b8bb69f0f29945068a07127e276c5428c5518ae337c0fc883d0a9e1aa46dd8a811f0e2c7431a8c9d19f62e6c5158b0b03b602cc70f8b351c662eda756c51d1cd62fcc5db4d31969e3a7c4a7894d17e6295c5cf89ed178d33ee5188a3318262f845de4d558e2624fc4ed8a8508961494655863912422d8c6aa8be314562c747328d8d1efa1aa45888a6c975328345058a09140e21ec5d44fc99ed63c042ec8377175e2ecc7c08c6118aa38a47e48cfb06ee2ebc5d9851d13d227b45318bf3173e039c5e34cfb94ae33ec3898377175e2ecc28e8bf3173e39ac5428c6118aa2edc55b8d3106ee2ebc5d9851d17e639ac4ed8bb7156e27fc3898b97150a112c2928d1f0c7224840d88b5b1e322de463a8dbb107a027c6868b1112363df47098ead0a960cfc6238adf190534c65d6809f1a6231dc63a8d0d027a36ec588891b1b1616bc7098c9f193a25fc4c089db1bce3ed475f8175168225fc4c08b2709912d0668f86391a2a0aa477784c89bcf276c4908d1f164e1322698c377175e2ecc28e8bf31cd6276c5db8713172e260c4c08c5518ae) (ReplayFast.packedGroup 6 0x309433e85d906ee2ebc5d9851d17e62e5c7c08bb70bb20ddc5d78bad02ba318462a8e29129e295c28e8943183e17641bb894f18c2315452b8a0b140e250c4198ccb0cb623bc6dd8dd518ea37bc5bc4c1f98722ac47d88b790bde0bbc6a08ccb1a262c9c60f4f499efe3f1a4afcf81129a31542ec8377175e2ecc28e8d3118c62fcc5cf89571d1230947218bb69f6f04f45c24e43950e2a3c4a1897d0b322adc7218ab7125a196c7db8dbb18e9390e68986a70e4638c46eccdd91b6f363409e4fc79f8e318462a85d906ee2ebc5d9851d1a62318c6db85d906ee2ebc731895118c22ecc28e8bf3173e2f1c7218b6f1cd639d44d789ad130a25fc7c0895f1e922eda4afc95118c231542ec8377175e2ecc28e8bf3173e2f1c7318e4316de39ac7148f8112be2edc1bb8baf175a05745678c6118aa315c7358b971cea2f3c4d789ad130a25fc28e89411ec22fd45d4811302ba2b3c7358b9718aa0ddc5788f97044e2de44238c75101204f46cd8dd5193a30643b482e516b6311c58c833f19d22c444678a590312384a5d4cc3917522c345678c6118aa315c6118b1d065a3a345cd87fb161631fc5c98bd700ea28a468187e1021e38846fa87770c320db2586cd43193a1fec7ba83691b7631d47548b79162a2c326dbcfc718c231542ec8377175e2ecc28e8a5713d2298c5f98b9f178e36dc6308c550bb20ddc5d78bb30a3a34c46318f81128231146308c550bb20ddc5d78bb30a3a34c46318a5717e629945cb8a0b140e3e047148bb711de375432d8dbb009e14744a08c2f18ea30e45bc8def0932380c5c24db798c2315452b89e914c614745f98b9f178e3a246308c550a3a34c46318a5717e629947a7865b1b763e3c5db4f0f9e1e32727a4c499045a2b3c62a8c571282308c7a48b9b18fe122c26e8b931c822f5c09e8dbb160e36247cc80471042327466b89dd00ce0e4c5978ee99a0e10946814b0d95de17bc6144f7598461a0c41089a5134e2c9c5cd8bc11ee93d9e4a08d8d027a2e0a5d4c9411ec22fd4089815d159e27747b18d43193a1fec134887319e2341c1f04d439baa04f45c1495f98c231542ec8377175e2ecc28e8bad17e639ac7148bb71a13196c6dd815d0a3a39ac5cb8c7516f22bf45c18c3895fb2b3c7cb4e438bb20ddc5d78bb30a3a2fcc7358e43103e3e044a0883319952f5663a8fc49c87196c6dd8f8f176d380e54e8e029bdf17bc5788c61193a2b445d78bad02ba1fec67e816f05ca2d4c6f78d0115b62dec7cd4f8f956e2e127e3cfc71f1e2f7c63d8c631f02390c5e98f809c8737845c78d771f19350632d8dbd19313d2624c8941134e3d226eac94100162a2c6c64d77985e30945b58b96985305747c9882b14dd3d860838f609bc33e347b68a57128237847538e27093230a449e8c2516d62e5a6f0ce7f15e22b3c7b68a57128230b45c685ef05de3e5c1128f1902ba0024318891d17fe389c6f08d7716a629dc6488dd5045a33fc7cd8d0f19962b6c4778d411f3229ec094816900ea390c5ea8a0f15f930a632d88ef1b76363454e8b849d4f39fc5788acf1eda2504498892f164205747cb8b8d1556211c63a88091b76366c6d4865b0e2225945b98ce3164e041c54a8ea71a8e2c740058a7b14fa30646148cf095fb2bf46844c2d926224bc63a88091b7636a432d8fb8985f2ac43ea84031c5a30bc7dc4fc797be3e427c7cbdf1f1e3bfc6318fc7172e2f7c5b54fc797be30945108f8c9d9b340c684853517a92df65ef8b6a9bb3332c68983110d4e357462e8e3094433d3c32d8dbb156e2e1277fcbdf1f2138ae71388dd06fe38aa7b5cacf1f2e31d45c6493d927a08b45b94a699352356a4f0caef13c13f265788c34939b19e45678e451c9e31040b78d21139a29ba4f0c5ef14dd36b64908b530c7236b468489e11a053e064df8f8118c231547e48e290bb20ddc5d78a6914ca2e5c5d9851d17e63dac5528af115de2edc61c8c5b16f1344660987a508e223946524ec795563b1a659cb27027e11b45e48cb317e9294e0a28b869d8f211c6294f6b94d23e046308c550bb20ddc5d78bb30a3a2fcc5328b971f9238a47b58ec714a60514688867917e6299477f8eac9a2330e45db87130cf2276c63a8e9316f22c542f78d1b0c7224840078c1b1b6629dc5378ae715ca2b647cd8d1108ee28846be8a2b1bb1294e62a851d17e62e7c4f689e91c52294c62a8c57146228cc60986790e262df46118c7f18022f845de89db17e629944ad8a0d1412281c2ec83771f56346c7568701176e18e44908c7516be2d8c6e4852b1d9a13a45b4897b14562fd45cd86531f8d294e61c8ec50cf21c4c5328bb7157a315462b8a311466304c5be8c2318fe30045f08bbd13b624c4497895b141a281c5588a531562256c71b8c2d1d99294e655892116c62f8c2748b1d12f628ac5cd842b14a6257c7194ec794d23e046308c5513d227b42ec8377175e2ecc28e8d3117e62e7c7148c631d8e27fc5348a65172e256c5198a31141a28247c08c6118aa3f247b585d906ee2ebc5d9851d1a622fcc6318bb71272350c609865f028a31d45bc8b7b0bde0bbc7568f19175205744e589c5001224747138c9b19223d9c79e8f9b1a1e2fd45f88ad715b61c6c5868c71028637b43098a2b1dd2387a6a1ca691f0217641bb8baf176614747e48f6b1a8631844ad893917e6))) (q (ReplayFast.packedGroup 6 0x25040a2865f0bb20ddc4f48acf14ae39ac5f98b97176e31d47b08b7912be2fd24e6ce6314ae29945cb8bf3176e31d47b08e8f16f22fd4568895e9e872eb41168499127a395c6a28a57150e27a45318bf3173e2f1a4afcaef0bde0bbc6144fc79bc217641bb8baf17aa3f1c2ec8377175e37847148bdf1f022f544f48bb30a3a2fcc5cf8e891dd62eb45328b971416281c4af894117a63d0c5db4fc794ae39ac72d8f9d8bb20ddc5d78bb30a3a2fcc4ea8bb69ed72e5c5f98f13176e31d45bc4ee7934a3b9a699c4f1160a34027a1c7130a4a2a1428e8bf3173e23140a281f906ee2adc63a8f431a8a3a3c5bc8b15163a34cc7b587130a4a2dec78c8f13001218c44fa8c4116a630bc5d283ed165e3e745888d0c9ed730e443b8c8d171534ce6928cdf19b22c445978e13174a1cac5a98d3292bf38a45ef8c610bb20ddc5d78bb30a3a34c432f8c6312be3dac2ec8377175e2ecc4f48a571cd6396c28e8bf31f8e2eda7b5ca6317e62e7c7448f4f178d3f1e0a28f8e9bc3378462a8c611f8e3e9c7bf8bdf1cfe3db45ea8f811ed62e3c4e68f8c9c4f364c27349cd828a2e0a7b5cf6b139a389a6f0cc5518c23dfc77f8c6317be3f1c7d38f8117aa05146f08b8f17063e326f0cc5518c231ec5e98de09f8f31546308eff17aa3f1c6318f7f17be3db47c08bd51dd6389c7a48ba89f8f31546308bdf0cbe3d3c6128b6b172d3c865588e3697ab2f5479085d906ee2ebc5d98f811f8e3dfc4a7851d17e62e7c4a68c25172e2dac5438957128222ac6d08c6118aa295c5188a0d14122fcc33c85d906ee2bc47568bb715e21c4c5e98c85184631fc5c98c1318c219e44a08473175e352c5d68ce5185e18e400781b116be29dc5ad8c19188e32747468b190e022da45fa84cf1cee38246008bd705ba1bcc70a87cb1fa9368661c8ec51b1e111c6a84d4b928212646db4bd59e4217641bb8baf176614744ab894d184a2fcc5cf8e8900f217641bb8baf1f022ecc28e8bf3150e25344a088ab1aae2edc6fbcc5d1bf237dc4968ab717a933be2e98c05157e34fc4e8855319dd3c867e38f2118c231542ec8377175e2ecc6a58c5718463e046d089ad135e398c63f8b9317ae2b3c4ec8e6b172e14745f9867918c225041bb8bd30e26346c73d8bb7001e01d453b8c9d1d1a27845458db716f136867908c6118aa295c4f48a630bb20ddc5d78bb30a3a2fcc5cf8bc71c5236847908c6118aa295c2ec8377175e2ecc28e8bf314ca2edc7e38f2118c2315452b89e914c617641bb8baf176614745f98b9f178e352c7c08af118c2315452b8a31141a282433c89410bb23ab4388884715562a5442387110e262f4c5788c6118aa315c6118c7f1726304c33c894108e60ddc6728c2f0c72003c0d88b5f14ee2d6c60c8c47193a3a3419f870108762da45fa84cf04e23c544b28e7718020b747048bd71c2a04bc4538a591bf635ba78ac0a70e223c5407f8cbf1e1a06947524a959c4e12641d78c751b6e20246dd8a951b36011c62c84dd198d368661c8ec50faa315452b8a651b422eda63bca0d141231da7eac473087638242648bd71c2a03fc09788a719752bfe57f8e1c998f26746634e0993523d7c5648e091ac939de4d28653073639dc6674db79b6e31d2672cc5518ae308c63f8b2707da0dfc6008bf5134a194c7e8802f1d8d3f466e4852b199d352e7908c6118aa17641bb8baf176614747e38d4b1e42318462a85d906ee2ebc62b8c231f8e26b44d78e631cb631fc5c98bd70bb20ddc5d78bb318c231547148f810a3a3f4461c85d906ee2ebc5d9851d17e639ac5db815f19c9352e52b89e914c62fcc5cf8bc71d1217641bb8baf176614742ec8c6118aa295c5328bf3172e282c5048bb701ce352a7e9c525176e3edc5d64fd1950a39ac5cb8bf318c225045d78bd3176e3f442928bad09320ebc7e94fb789322a144a08ab71b1a3eda7e9ce571b9a19227e8c71313b23c4c5bc8c75027a375464e8ad300ea39ea712c9a91b8536e6467872b1b7133965598def1de9352e542871318c231541bb8baf156e3f046a58bad16f214941778fcf1a4a336466f8b111c2633943958e249f9f2adc41e8dbb1709339659788fd1c261fa473c4ea59c261cac6d94e259b721a227e0c87b1f812c365598e309e433f1c7908b0c9c7f26942a3802f199925e64d28547199d3c562678f149b432ac471682bf1c0a2e12790cbdf1cfe31ec7b68a571f02276433c87131a363c847c64f6b8932276433c89410e263eac68d8b19001e29dc7c68af1159e29bc58889e1171a3dac404813d1b3636344238aab152a338a6cfcdbd1a9127364ec867915e227345788acf13b219e422587131a3639ec490800f1af229dc60c8a3b1645273661789cd147624840078d7914ee30645e98b229e432b3c31c8921001e393c53b89e1171a31d409e8dd514f601d46da4cbf814e09c465f4e538e2632aa586cfa7161a2f7c7a44c2f8e2634727a4c0e71e912c365ef8f6d1f023f1c5d48e271f1a2a144a084991b1a04f47c74ba997be39fc5d48c1f1f192ea65c78ba9057e38147c78f8c975332345b88c249bdf0afc7028b84983f3d2429289d9150a352c7898b8c9e9330945b58b969e271c4c7898f189f8f3f1c7a48c6118aa17641bb8baf176614746988c6312be2a1c7c08943183e08b424c8d8d11de19f46654c1f929a) (q (ReplayFast.packedGroup 6 0x3e0462a8b7d17b231845ef893d0932250432d88ef1b76363454e8b84927b24f46128b6b172d2df662a8c6117be3e3462a8c611efe2f7c73f8b7d1f4e2b3c0ae8f6d1f0235dc5c78ea71f2e30b45c64b7d97be3e345be8b9714423092574cae914dd3dbe0b38bc89f8f3e045e98fc70bb20ddc5d78bb30a3a3dbc6308c551a6238ac63189ed14ae2fcc5cf8e6b129e38a44ac8f791f023f1c2ec8377175e2ecc28e8f6f18c231544f68a5717e639ac4ea85d906ee2ebc5d98fc71ede318462a8e290a3a34c47158c6313da295c7358bf31f0227ac5db49d5975a3edc5db4f799ef2275433c8bd30a3a2fcc735897f130631845d78ea318722edc6a18f67193a24dc3fd8c650ed231046178b271cae0da46dd8b829ecf19e422a8bd3075239ac5cb8ab11ece3a343fd8c651ee21da441589f51882377c6f48f7d185e0fb41bf8b3718b62de417482ef0a5d27565d6849913aa2a745db8da1075e395a4eac49912822ebc6e68649075e395a7cac17518122bc47ca49eb92b22adc7e789eb1bde38b24f5c377175e14745f98e6b1fa630e47e78ab7150a2f4c1d48c6113d6275404f8d0d162239d459384cf185e2fd431c81131b562d7c7c987c9129634aa73ac97f13023e3c6dd85af0991275655b8b21150a2f4c4d789ad130a25fc62a8c57184625044ac8df713aa337c46b8bcf1cea2cbc079808118fe32746418b931eea2bcc5828bd7163a0cb45b08b9b0c6228a430c8e1c9c5b2adc542892d02be316c66c8d251c5a251c04d8b0d102538ae7e38e2b1edd2e1e5838e1c939b20cc529c45d19953a8e650891d14ee2bc422a894102ba3d5c6108a6f193a2cbc546800b1d4538ae2ec8377175e2ecc28e89ed18c2315452b8bf3173e39ac7148f811c563e042ec8377175e2ecc28e89ed18c2315452b8bf31cd62edc5e98baf14a62f4c5f98b9f129e25fc4c18c61128225644e68959185127367bc815d18423d5c4e64a53975a08b424c8e5706d236ec7114e2b98722edc5e9894f12b22ebc5588e2b1ef22c5c6308d43193a2f4c62a8c5702ba1fec731893714a62c844c2897f12822f3c73a8f75170e317446b4f61820e1cc47b08cb51b4a181258bcbad045a126472b8da186d236ec5c24e8f9066117472b8ccb1b8e1922731cabd1cc611747544e638cb636ec5c34e2b957a2a142948ea91bee013a4e6cb2f193a3a345458ea39d46329a614ca851282207c4198df7009e332a792cf251c592b7e56f8ae71cb12c366dd8b0c9edf3dbc7e38bdf18522dac5cb8c4f169a2f7c7c089cd150e3db40ba8d4716de115433c8af1194230ac6108009123a0c546208a77192236bc6178a6f15b23e6c5c68d4b1c5527365c78ab115fb2a1c4a082131156354c6de8e369a8f2a1c4a08d4714fb01e44558d569a8f2adc62e8b8498533f1c5ef89e31eee2dac5cb4dd996e2313a7b7cfc71ede2f7c7c08dd912fa2a1c5b58e43181e2e3c1cb8d411d522d326eccfc717be278c7bb8b6b172d3aa64a08d130e461a9c5478ab11bb23aa26a0cd4115622d32607c45516d62a1c7148c551f0225045788ca102ea2d3448e8a771922375409e88ef18ea3d845c68c0f05de3e6c56c8c291a8e2f626eac9411baa363453d849915a229f467f4e4397be2dac5cb8c4f1f022dbc7218b4c9a8f250424c8d471b76388a5eac4bd18053d0e089822708da34a26f0cbf1156a38da7e3cfc71bc217641bb8baf176614747a18e2917be3e044a08bd5028a2bf47e38de10bb20ddc5d78bb30a3a3d0c7148bdf18c22f5438989cd1cc6295c5038a0b146229945f98b9f176e3a3c6d08e8f1bc217641bb8baf1cc63d0c5d9851d1f8e38a45ef8c611f022f5458b8a5714ca2e5c3898bd30cf238a428e896512d23ab4545800b128209742f18aab108e338c52c8a971b4e2cbc21d8c029b4f05147638b350cf2369c59d8a571462282c33c86df07de17641bb8b2706fe3d7c5fa8ce516862d1c4258f3f1c262c7c4678cf512be2afa672c5d906ee3392756cb7904ea2bbc7568c38962f2e844be8961162e0ddc5d78bb30a3a2fcc5cf8ec4962f30e45788f81001609745458a57141228c450586791c522f7c63085d906ee2ebc5d9851d0bc605147568b171556211c7638b3517522a3c4a08a57146217641bb8b19021a0a346238d5b168e00244d48c41168633946174ba997522ee459788dd1806384c54b8c5900ca338a5dcc7130cf22afc3b482e5105631046f88df31bea2ee47be8c2f1cf230cc5fb83ed1e09368664e8da115a219e46994da19d8a30e257ecbad15fa398c52b8a6517e62edc7658a9d17092bf633c8e290a3a05144f48a571cd62fcc5cb8bb718ea2de457e8b8318712ea612e85e31622233c6718e13152e20dc601495f974e1a22747cde10bb20ddc5d78e6314ae29945cb8f4317663f1c7c08bd30cf238a45ef8e8f17a934ce5788c190ed205bc1728c4116a637d46178d3307da1fe26d3cd1d001e29dc5e88da69e0b1fe45818d049d1f147446281451d1e31d45688b791f2e3c1461c49cd8cf214740a289e913b22b3c52b8d1b1cd6003c5f98b9714ee2edc4f08c7516f12e865318ba1178d3d0e2ec8377175e2ecc28e8de11a62318c7148bdf1f0225045ea83ef0cbe2f4c7a18f810bb20ddc5d78bb30a3a37846988c631f8e38a45ef8bd517a631844a081450cbe17641bb8baf139a) (ReplayFast.packedGroup 6 0x2f7c5bc8b7b18c22eb457682ef18aa3e6431a8c9d172a2b4c4398b0b177a2f845368b2f1a0610945ff8a7494db30f45368abb0f2e30dc709882319ee340c5a983c492db2edc7bb4f8d98723e327dcced11a0e2ebc5d9851d184a2fcc5db4ed19a0e318c5d78bb30a3a2fcc4a68fc71da231847dc8c5512722a147a788ef1b1a2c7432f8c070a5a013c6fc8d850c0a36946d18be508e612e4590892f181627a45a289871c7a2e546088bbd17c203cc61e8a6d15761e5c4b68c371c2632cc30c8b030e5617e453f80c319d53ee65db8f769d3f387c0594c958c0a369432f8be508da32cc1388bf49da32f7c7c64d07975e341c5d78ed1192a318474f8fb89da32dbc5d98dd90a3a30e47688d8318c62e847e386f71811341e6838933169e2ebc77f8bb3175a14747148ba09a0f2dbc7d38bad176614747688d8318c63c046308fc7129a29844ee89391c46051409e8dbb180e3e6432d852d193a2dcc5698873164e341c120898712a62e52714ca85156e38a46dd883d10f630f2714cab7170924ce4978c631262392455b89331709302660581171272344c32f865b17ca36ec7d08bbd17c22f240b38083182525be4b7898f132239040e58c5e9f3b196c6dd8b849dd32dac5d98c389e033c045d04e9f969e2adc5d78fc7150a2ecc28e8e9f028a36ec6038ba1107a14b44a68c3d17e62cbc5cf8b6d13ba261c5ca858701e63274569887316163ba274fcab717092e865e38bf3173d3ef62c38fbc9f7324bc6318e4912623e3c499c8091b76196c7a78da8992b2f7c64a89331f2230946318fb90cb636ec7c749339f22309425c8c62992b2dac5cb4fc7937e3f1a537c943150e3b2a572cae514dd3ad65168af913b63ad464a4ee593523b927d4c9db1f513aee5548eba9f0328dc6094a578e0a304a5becab51c6d3d362c68f4c9f8f17641bb8baf1f8e28cc5be8a57176614745f98e6b176e3e047e3893314662df452b85d906ee2ebc5d9851d17e62e7c5d0894f1d3e3e746318c09156238a45ef8c61145e350c64e8da112a2057c7d84da19ce23f4c5d684991b422f4c1d78e569fa72b4433c8455082e278c3fd8c650ed205bc172882b18822d4c6bc8d211efa285457d88671616340a690c9db08963482604cb7d1f8e17641bb8baf1466295c5d9851d17e639ac5db8b7d1f8e17641bb8baf1466295c4a78bb30a3a3a7c7ce8c631c5230e45d0876d17e62e7c5ef8c611f0225044bf898318122df47e385d906ee2ebc5198a57129e2ecc28e8e9f1f3a318c7148c3917421db45f9841717be39ac62b8f811fa63f3c7db8bad17a6390c55b8a851622349404f8d0c9c87390c5938d1d0c72290c68a4e439282390c61181451f1d308e6118c7f179e30044d28f2d06d236ec7c74c099ce2115433c8af11812247453b8c6514de3a8c5978ad11e1e2eb27cecfc714662df452b85d906ee2ebc5d9851d17e638a45ef8f811cd63e7473185d906ee3e047e38b7d1c5228cc52b8baf17662f7c28e8bf3173e2e8463089411cd626144bf898313022edc7b0895118513d867388c2b1d46171c4508bad1c262fd41038f609cc730e45db8941175e398c49b8e8e9f3b2f4c7c04f69849a32b43bb86af1afd2d065548b4097432df42ec8377175e3f1c5198a57176614744a8894f17423da47148f9d1cb62b3c33c89d90a3a2fcc7358b970e26346c5db800f036229dc5ad89e11f922de461c8aab18b53ec65598a851f9e3ec46928cd9128e204c6dd8b849f3b3f1c5198b7d14ae315c71485d906ee2ebc5d9851d17e639ac7ce8bcf1f022f7c5db8baf1cd614745f98fd313b225447168c2318fe3dac6e480830a5638fc6004e2d98722acc7e78def1c593da67e38a3316fa295c73585d906ee2ebc5d9851d17e63e047148bdf129e3a7c4a88ba118c63da472d8e03176e2f4c5d78ab1162e250468489cc9c072b3c5198a570a3a38a42ec837718722bc45f98e6b08ce311c48e8a77176e2f4c4a08e6b172e2ebc7018af118c2057460c8f97193a3a345bc8a8b1b6d380e5d6822d0932395c46b8e031b413da62ec8377175e3f1c5198b7d14ae253c5d9851d1d3e318c7e38a3316fa295c73585d906ee2ebc5d9851d17e63e045db89511851390e028841707da347431c8a431a292df662a8c611f8e3bfc5be8e4318c62f7c7c08f6916e23154630867908aa2f7c3b68af11f92247453b8c9114de2a3456c8a211baa3e6c09e8c7517192dc65c78a2116e22ac457e4f6998aa31845ef8f691bb12dc64f18b711eed3da67c08c5516fa31847b48bdf1a8e28827b4cc6113c63ddc7b48b969c8731546308bdf1f02390c5c78abd1d4e2a1c1cb8b6b1a823aa45104ea798aa31845be89e31eee3da45cb4e4396fa31546308e4317be303c7534e4398aa31845be89e31c863ddc7b48b9694432dac5a64ea793c63ddc7b48b969bb337645b74b7d98aa31845ef8f8d1f8e31546308eff16fa318c3898f7f17be39fc4ec8ea7144231546308eff16fa318c7538f7f17be39fc7c08ab71a622a144ec8c1f1e262f646a58b8c9a632e3c6f78c8d184a2dac5cb4a219f4e2b3c68d800f036229dc5ad89e11f922e345c78aab18b53a9e6308f81128219e42928fa717b22a1455b84991b1a04f45c24c939e322bb46494d778ba62fba49eca7713c13d264ec86791cf5307e7a48c1e96fb31546308bdf1f1a))))) (q (q (q (ReplayFast.packedGroup 6 0x315c5338bcb17c229946ba8c810a3a2fcc76e8b3d1e422eda76ecc5714ce35d4640851d17e62f845e0814514ca28cc5188bf119462eda790c51d17e62e7c5e088c5140a270c5cc89ed13d23bdc61c8ec51e4135d65e58fc7140a14b44c38b951446299c5068a0713b61784274824116ae271257fcd7315fd299e5338d751dba2fbc5e14edd98ae250459e8bcb140a2f845e088c5138629945cb89ed13d22ecc28e8bf3173e3bdc7748ec51db22f1c71b8a63153a3b72533cc571aea2f0412e8a3314622f845f8898d17862ecc28e8bf314ca2edc5e0814519452636545800b131933f67758bac97df3a0c5e0498d958a1f2c7784bcb979635d44c68bc31d062f025e5cc57140a3f1c7718bc91796261c2968b9517de28ac4ed8a0d140e13a41208b571389263662b8a051f8e3b8c5e4898d1796261c2968b9517de28ac4ed8c7b141a281c5d9851d17e630145d688cb19fa315c63d898d17963f1c502852d130e2e547718bc917de30145d6869d18ae3b8c5e489a5176614745f98a6514ce00bc5db4a6797821e946664cfd89d21c4c1208b57195619e467e4c058a4a30125f7cc5717c231ec5198a310896182c5f78bad119634425f7cbc10f4a29945268c85005e232c644851d17e62eda5e5c98717953b9662b8a3114662f845e087a5176632045e185471dca3ccc76b4bcb98ae3b8c5e48bc10f4a23945e5802f12f2320428e8bf3176e29925e5cc571dc62f244728bc10f4a329462b8ee3179223945e087a5198a315c5938ee3179235d45e08c7b14ca25dc4bd89a51902383c28e8bc317e62f2c6ba8bc315163f1c502852d172a26345e0852517de2c746a24bcb991e0c645e58bb6931b315c7718bc91aea2f845e0832318f628cc5188bf1131a315c4ed8a33146228147e38be117e23b8c5e48d7517821e942968a0d140e299c4ed8bc118f628345038e87163a0cb45ee844b16b1299e5ca85ed1456299c6b1824116ae27126b1c4e9134a358c4d285ed17821e941718cc49ac72d1c5a18ac11ac606e4666498d8bda26344d289a31c1e2d0c5e18b4705561f2c52a4f9986e233126f0cbc10f4a28cc51885471e122fec76b498d8bda2f043d288e51989299e2f68bc10f4a2c9c4728ca496b314943898b5917c5271668f89c514cd33f65e08145140a270c53289ed13d22e7c5db8e89156e38ca7ddceeb1d1135d64c38c571aea28147e38be11dc614b45198a31172a3eec67e898d1792378462b8d751f8e28142968b951f7633f45e0814517c23b8c4c68bc91dee328c5058b0b140e3e643f08d0115a225b26f0cde117e211f46f84c779766322420e8a4c9bc3315c5f08bc1064628cc5188b3d1bc2322464083590b423c245a18b47055629526f0ca0513862e644f689e90a3a30e46f08bf3173e3b124b6cc6d140a270c4f689e9174625b4744498d98f626342a38471191d3e6662b89e9140a270c7dd8c411f8e14b45ca8cfd0e262fdc4f68f9918ae3f1c502852d172a3eec67e8713193635d45f08ee31782034c5d98c8919020ebc24c898d17923bdc63b83590b423b6c5264f998a3a2fcc5cf8e891aea2f845e081451dee328c4b64edb8a3233225fbc6791a3933f65058a0700ce28ac5f68bb09f77315c7e38a050a5a2e545858ee317821e945068a0b140e2c9c7dd89db00ce28ac2f08ba517921f846ed8ec303b62cd44d28ccc9f77315c5938d7517c23b8c5e08323028a28cc518898d17921d7c6f88ef719463eec5f9851d191232042d083591e122954757ceaf16853eee5db8a64971701e45c54df198ae35d45f08df11f7639a26f8cfc7140a14b45ca8b0b131628cc5188a0b140e2b446808425021e2e9c6f88df31bea19e40f08af51a0a33f446785ef17ed25b65e08a65176e2fcc4b6851c9cd3284c5e088c5140a270c4f689e91d122e7c75c8e691db63b6472e4e69942627b44f482131cd13eee5e088c51732301c61c896d99123bac6404c0782be3bd2734c2751cb926364728bc10f4a31ec6528ccf119626946474de1978223145198a311bc12ec65068a0713b61cea6bacc571f8e2f847718bc10f4a31ec5198a311aea2c9c225837f07da2f245d889a1199a3ccc667898d168e194c5a18a4d1ac617347074bb1946228145e087a50a5a282c5038b9511ca2c2c4338bb1194a2e944bd8b351cd135d65e085251f8e28142968b5510ce261c5ca4e699c421f827b6cb4f140a270c4f689e91c2d2f0662b8a331462304c5f04e8793422b0c7434b5598ae0c8c3d28b21140a270c63d8c61146628c45058a07174a2d543f08113053e1cac5df8ded189a2f0459a86191dc62f845f88bc9190a2fd45da8615016a2952642c5b50bfe3292773c7db1dcd2d565058a0716aa2e9262acb4f1dd22e5c6274bb198ae28cc4728be118261e946674bbd968a2eec2964c0b93b627647078a119efe2f7c73f4c5798ae28447e38bbd1815284e38a8b9f142631b45d84c5798ae31546308c851cd23db25f5cbbb1387270c5f58fc693cf28ac4ee89e71aea2d8c603864692a728ac43989dd13ce35d45b18953180f076c2b88a029f733ee46838baf176614746128bf3176d3e366d486049f733ee46838baf17663e3463184b91e9e013c6fc893911de2ebc5d9851d17e6197c6038473129a25b429689e9168a2a147dd8d8d163a14b45d78bb30a3a3f1c6058a21169a) (q (ReplayFast.packedGroup 6 0x2fcc28e8bb3175e0ddc4ad8e9f174635d47b68c631d62186449c8fbb1782282c5038c4d0572030c5a98a7f174a2e646404bed99122fb45ba8d45178e2a1c5314b999d062f0a5aacc6d1d5e2c945d18f6d14ca2edc5f9851d1aea318c5aa8c6d18ae2e647e38a3314622f847578bf114ca2c945db8bf30a3a2ecc5d7837717962e8c7b68d7518c624e474f8fbb1c72299c5e0869b04562d4c5e88a8d1ee63132533ca67141a282408982271a51299e4478a4c96ab32243b88e38973331b47578b2517463db45328bb71aea318c5938e3998ae28145f089391782197c4e189ed13d2332c71c8ef71d713abe6368a05164a2e8c6ba8f6d18c63abc59389391782197c4e189ed13d2332c5b98bc70cfa298a783c9a31e0d3abe6368fc7140a14b44c38b9514ca2c945db8bf30a3a3abc6448b9917463db46ba8c6312722ecc74f8bc103f2270c4f689e91a8a2c745aa89391782197c50289c313da27a45338ecb14c52d565e18b5502ba3a2455d881f1e712e666368b25174628145328bb717e614745d98e9f1782270c4f689e9150a2a2c7448bc302ba219c5aa4eaf98da315c5928ba31eda35d4631893917c22f045f68d45153a0d642d08eae97db2c945328bb717e614745d98e9f141a282c5038b1d09320c646408bc317da2f8a592cc5717c228cc5188b2518ae3a7c5028fc71dc62f040a289c30a5a29945cb8b9913da27a46808b1d1c9a2e545818b851f1e2aac558848b1c822cd401784dd17920b745118eb917fa30e470d8b9f16f232245d38e890bde057455f4b25964a2fc2726c98f13223932680cc571aea28147e38ee3178205144e1852d130e2e546808941127224fc6318f031c463e845c1851d19122f245fe8c67190134066808bc1153a3512680cbc1028a2e12546ca0b140e2a345458d0117853eee5e08a050a5a2c145818bc3172a2a2c0d68d449d3f315c5f08a3314623a7c5f88fbb153a32f455b8bf909ba35d45e0865f140a270c63d89ed13d22e2c5098d751782197c4f689e91766322427885d317863074631893914ce311472e4b8b8a3a2fcc5cf8f6d17163a246318bad025224e45e18a671d96298a5fccbc1028a122c7204cbd98ae31b45198a3117c23a7c5f88a65176e2e8c5f9851d140a2ecc5e089c313da27a465e8e8917f22f047698f8697f32f0c2788c891dd63e1a765cc45178d32f65d98bc102522f0c7418f869f773eec6368bc1028a2e145d14fbb98ae28cc5188a0517c23a7c5f88bc1138629944f689e91f762f040a28b849f772edc5f9851d17663e1c7418bc309e204a47dd8c889d3f31b46ba8bc104ba28144e189ed13d23a7c5f9851d176632f454e8ab915762e8c7448f6d18c624e47c3898d17861fec7658c88997b315c6368a05165e3a7c5f9851d17662ebc6ba8be1178207e44e189ed13d232f45e08145194532f65d18f6d18c632f45508ac517863abc1ac8c890ff614d47448bb5103e336265ecb2f17820c8c52e4b2595722f040a28b849f0f28146408f6d1aea318c5d98ee3138627b44f48f8719122c9465e89391782197c6654b2598ae183c4478bc9149a089c5928a2717f1299e33e8f5c9f0f24e45e0865f140a270c4f689e90ee231147c38cca9d5f2f041918a3314623aba74fcbc1028a29945db8ab9170935d662b8be1178205145328a33146235d474f8bf119462eda757ca5d14aa2b047574e9f98ae3b8c74f8bc9167a35d45cf8a6717c229946f08bb7171632247904b8b965e2f040fc8a05138627b44f485d31d122a1455b8cdf187a2e2a6f0cd7514ca2edc5e081451c4524d65428d449c9b2a3c0a28e331c822a7c54c81cb1c9a24d46ad4e9f94ca35d45db8bc1028a3e826bacc5714ce2f847718a3314622fcc28e8d7517923a7c64089a51bc2232c6448bb117e213c47724de19aea2fcc28e8e9f1bc12ec662b8ee30bda2f226f0cc571dc62f2464089a517821e944728cc49d3f315c7718d7517922f043d28e9f1bc2315c5028bf30a3a2ec46448fc70a5a261c5ca8a2b1d0e276c7718d7517922ecc5068a09140e1a7438c84e9149a09042e5809316ae2d7c65589cb1a5137864728ca49c3f0aac52a4bb198ae3f1c502852d130e2e545158e8714ce2f845198a310b0e2ec40598e1f1bc22fc270fc43f1606387a74fcc571f8e28142968987172a28ac7438ee31aea2f245f9851d17c228cc5188b350bda232c5f88c891606161c74f4e8798ae3b8c6ba8bc917e614745d98bc10f4a182c2258a4d1912232c6424de198ae276c7718d7517922fcc28e8bc1141a281c6f08e870c6a0cb45ac8c889bc3315c5188a33140a3f1c5f08bb317821e942968a0d1412281c5ca8de10bda28ac2748c851a22172c5268c8916be3d0a6bacbf30a3a2ecc5338b2f1782034c6ba8b2707da141c2f08c89149a320424c851919a935d65f9851d141a281c6ba8c5717e614745d98baf06ee2f844ad8a33146231bc62b8941151e2fcc28e8bb314ce2cbc5f08bc104ba231459e8ef71d72301c5348a9f153a39a40948bc300163bc2637cbf11d62315c5198be114622f047848b43168e2ecc12e898d1786299c597832314462c2c1558a55166a0d6464488670a4a387c6374d759902276c51384e904822d5c4e24e9f9d3e2ec25e5c95b179529a655e8bc1118a28cc5188b3f1c5e2d1c0868a6916852f2e23e8eb094cf) (ReplayFast.packedGroup 6 0x3b547d98377175e383c5ef8a211dc72ac47194e9f9d3e270476a895917ca3ecc1bb8baf176614745f98beb1dc62edc5a68c4f178a2dac5ef8c611c1e084c49f8b4f16422f945f0847319f23ecc1bb8be5164e04fc2258bc918c625cc7988f6299f333e45a78be108e63bd4791893f0c1e332a77acc630a4a276c7d4892116c63bd4543893f17c211cc15f844717da2a046c78b43163a2cc451686469deb38dc77a8ab516de30dc2e98f7099f32f244968c371d92262467c492d97c21c143438c129e4724fc7914e9f938225645f28fb306ee2ebc5d9851d17e62fac5bf8bb7169a313c5e28b6b169e24fc5ef8c611c1e3a7c2258c63072e3c8c7b14e9f964225645f28be108e63a7c7e38a87127e2cd44968be517762acc43b8f1d172a263c6c684470d5219947c18fc49d3f2dbc0ae8ec9131228ac2c38d77186e084c67c4f238cb636f47914cf9956a2a1c49f8e37057e111c3a28e0d1502363c7008e3d0c821e8c52e4f1d964226242c38f1d164a0ae477a8c4d0e8a2cbc67c4f1d97c211cc61b8ef5057e1d147068a811bf23c7471e49879f8e2f940178bc9027e289c5dd8be108e6261c0e78b95186e161c6bb4b7f9daa2e0a69cc9c1137a26ec5f28fb306ee2ebc5d9851d17c22fac5088e8b1a6e34e47078b9716fe3ba474f89e912ba00bc5e48a2709ba2eb409f8cad1d9209347c08a7e9d3f27045f28fb306ee2ebc5f58bb30a3a2cd44f4895d9daa2ac47194a0b934601f44728cc49c8f17847234a0797ca2f842398a07141630dc4ae8bc906e226846624a079f8e2f945dd8be108e62e5427b8a071f660ddc5d78be512ba186474f8bc8940f387c61b4a0b81022b0c6854e1f8102387a7ddcab71c653f0e55b8fc31c653a7e5d6847119492fc65f2802f1ad22f22757cbe5005e059c5e44a3197c2168c2998c12964b28ac5818b249467366c5578e73004e0f4c6738a97158231e46064eb193422b0c6628eb119cd2f8e5018be29d63380403e4ddb9bc6376c0ed86470ae2280a794c9c103622eac490844b17ca2f845f58a271ed23b246098b0714fd24ee1cb893b1f463c8e4778605157a39cc71b8e351e523c8a4adc2bf18a23e8a5f6c2bf1c16268c4728cc494cb09d476c4ef997c211cc609824d195a257461b8ab51c6e3be470087449df32f842398c13168609346568b3512ba30dc2d08ef892e723946524d3d944e1fd45f28cad0c263b2456a8d3c94af1a1c52b4d6996722f840418f6e96fb2f945f5867d0dee2f126b2c4551f2925a63918dfd1ab53b7e54382131dbd3ece5f28e731ae9321e2928c2e96932d244c38c8696cf318c4df8e1692c72f245288b49168934ae3178179129634aa764cec91f8d26de4da8c1317c13b5676a8c5d0e8a040c71a89b71daa040c62e874504ea38d24dbc21316a93e965678fa51ccd3b560a28e731012303476a89b718ba1d1409e8abd12c631743a287d516cd258e5aa896112c638d471b8a9b1f653b560a28be51ce620246068c5d0e8a381476a8b550faa25a46b2814516fa2f843828be89acb2f244d18d649dab05147398809181a317470282131daa2a7c54e8d6512ee355a4aecfc717ca2eec23e8987172925a654f8e2e96fb05147398809181a2f8462e874508e6372409e8abd186e3aec55a8ac116fa330c717896916aa25744b08d9512e635a25aac1451ce624bc40489311b51384e5478a851b293b265dd8ec893af28bc5f48be09daf311463149ad935a3c245f28d74935f26b44d78ed693e32cbc3e58c4d04d22f0a729c5251ca53b363f082671d9925264c0897f099139865278e611ae92a0e54f8b849cb319e472c4a6b96362ce45354c93844a324a6fec7710f2637f256fc67915bd3a5649c8e9494fb250c5418a7c9c972a4c7254e5192923942661c9491985277e4ef89f09297275c4a54a0393ae280a594c98316512946528852c97772eec2964a7b9c2629ea79dc88f1e753e7e57c8f9e9cf7276473d4c05889630127a4cacf1e9137de5428df69f372bbc7cd4f71882e3dc278fc5b51e3d3b3e0538ece951317b470f4f5d95123d727d6c2d31f593d2e2458f4a94c72adc5c24e8b937e3a2a5e3c67d1a9d385e70b8b4e9d232b3c1c98e9094bf2d1452f852c93d327a47bb8bf3176d27a64a68bf3176e30924f6c9a31d093f1e4e08fc693872ad459f4acd959a35f2502cce1157d3b064ed8ec0974705d44ed85b31f55315e55a8e2e962b2bbc6488a770eae33fc56c8b15192d3b8660b87050d0e3b825dec48b1c812c5658a8e409aeb35d45de4c95992a315a643cd75190d2f265e48c569ce739cc62b4d379aea34da4f7cd7513dd31b66368ba2946b35d451a4db59aea36d26c0cd751b0134e66ba8d389af735d46bd4b459aea2d125f0cbe118ad2f066ba84689dc72ac47194f6f98ae2f947b78c129edb315c5f08ef717923c5c5274f4195723d026bac9c11ae92c962c38e1c9d872c2c7614f0b814e3c2a6bacc6d1aea2c945d18f6d18c63b8c59389391782197c50289c313da27a46658b73178e19f45314ee398da315c5028ee316aa2f245928ba31eda35d4631893914ca2edc5f9851d1782197c4e189ed13d22fb46368a65164a2edc5f9851d17662ebc1bb8ba31eda35d463189391782256c7588a33163a219c6a28a8b178528ce6368c57146628c47e38be11d5e2fc45328b25176e))) (q (ReplayFast.packedGroup 6 0x117476c8dbd022e1f541fe86151ab23e445888b351bae34f250dcc8b11ba286c0ae8db894370f8450d8ec89d2b270422e8e9517ca278c7d98377175e2ecc28e8bf317d62edc6124f4998c61c4c292844b1ca6248400781b116ae29dc5e88bab1e92003c5e8863916be3ecc1bb8baf1c1e112c292871317ca3184498892f1ce62acc0af8c07026e0afc3a28dbd1b4636946d48e0b1c0230443ea8f1f138206c45d589211f660ddc5d78e0f08962f945f08beb144e3ca47b48b35140e2fa278fcbc91e3e2fd40898cef18c23ecc1bb892f1b4630446d28f1f17ea2f847398b35140e2fa460687951346349c6628b330e7211e45298d5899df32bc2c38ec89e933d245b78b31072621cc6098b43193a2b246778c37156a1f2c7aa8bc9144e3da27aac9a30bda3d546b34a538f2e322a768c4eb13613c064e089571f1a2f947d98377175e383c63089e312622fac4978e73175a3c0413a8ed9057e382c5f28be108e63b447e08a531792168477c4a53857e382c5f28be108e63e4461b8fc114ae2f22780cf011b262554223805f180e2f5465589390ee2294a655cb4f18c61c4c7a44ed197ca2f8423988cb06b22f2477cca57186d3f0623889729f231d1470081371ce62ad452a8d0b15820aac6064f49969e2dbc7a48c6297ab3ecc1bb8be108e62cc41c9887316863274564831915162f527c6c931125e39cc32d8f8d1b7a299261dca211f660ddc5d78c3b175a2f945f58f911f82318c4f18b6b172e309449c8d5518893f067d98377175e1c4c61d8bad17ca2fac4f18b6b172e30947e08c611f660ddc5d78e0f0e263be461d8bad17c211cc598839310e62d0c64e8319097a30544318a211b7613745de4fc19e9237640738fc1144130ee4e08be51f660ddc5d78e0f13ba31845f08beb08e630ec51585871da21c4c292844b195618e4490800f036236ac5b1895313ce2f445d587f3193a2cc41c98a0318262d0c0898f69159232bc5e48b3511ca268c7a88cc49da32f945f589e316d62e5c6128f9118c624e476b8be517d63e446318b6b172e278c7d98377175e383c7688dd902ba30ec2c38a2b184a31845f0892f08e6181432d8da31b76304464a8d77186e328c5104c3b97ca3b2269ecbe5164e183c69e8bc89da327045f28beb1f22318c49c8b6b172e30947d983771ce62c4c61d8ed09df33ecc1bb8be517d62a145458dd9193a21cc7a4496f9272196c4778be71b76363454c896e9a7327045f28beb1f660ddc5d78bb31a72256477c8e9f1a713be65c78ee9187231546308e0f172e2f144be893f150e3be45c68a3318c639244c3895917ca2fac5cb8bc5169a35547118fa30279261e5d68b4d13123b22724cef917ca2e345198c6312b22fac5cb8bc51bb239245a6498982ba2a3c7d9837717c211cc4c48a2b0b0e122c4c38e41101204f462e8cc31b0a36340278e3d1ec635dc61b8ac515723652519c35d05de3ecc1bb8baf1c1e2f945f589db1d563764519895917ca2fac5cb8bc51e762d32519cbad0a4a112c7d48639124236ac7c98b631d92280c51585870fe531366528dc1008d3aae5778eaa9df325645f28beb172e2f14543893f1f660ddc5d78e0f18c22f842398ef9175a31345a684dd1aaa3b1c6db8809027a381418c880b193a2b447d18c6313b6396457a8a33186d31365f28beb1bb225645f28beb172e2f1479d8b4c9f4724c44978e73165a3e8a595c92116c6191a79dc0791f813be64ac8be517d62e5c5e28ef91bb23cec5958b4d18ea2024702880b17d92cae5a68587145626245908a87127e2f8463a8e49027a36dc6318d851c7a149422589db1f522cac31c8921001e36ac5af8b63170e2c945e88dd10fe6304c6578a0305fe089c6268113195e349c0ae87391a593cee5f28ec89f5314947d44ef982ba3ecc1bb8be5125e39cc7648b4d130e3b1c4048c5d1c0a368c03e880b18223be409f844b08da2f246318f3b17e93be62c38a2b02ba2f842398d77146630da5f6cb3517c211cc30c8a33186d3c764338e1c970f28b42c38b8696ff04fc513824d195933e65478931125e39cc2ce88791b5224fc62f4a5794ae2f8274fc9c11d3e33e45bf895917ca2fac78e8bc5150e24fc6278bed166a3ecc1bb8baf1c1e2eb44658bc91df20e5c4ad893a9df3318c77c8b6f1d662acc71b82bf0e8a2a046fc87cf1d2d2dfe5ef8b7f144133e64e08be51f660ddc5d78bb30a3a2fcc5f58cf9169e313c7718bb699f3270474f8cf912b22f947d98377175e2ecc28e8bf317d63ad45ef8c61175a3b8c5db8b4d189e2f144c78aa515662aa45b78b791d56318c1cb895b1275263e4ac8be517d62f14627898f1dea318c4ed8f711f8a2704543893f07523ecc1bb8baf176614745f0847313b619e468d8639001e306c53b8f3116f20d3c75d8f25026e1d1461b8e0114653f16631839712b638da4c7cb6f1d6638dc3a28df91f5d3ad676a8a21156238ca77cc5e113b6289c1d4867915be34740d88bab195a084c77c86131d693c764e08fb306ee2ebc5d9851d17e62e5c5db8b6b09ba2eb45ef4bed93822f947d98377175e2ecc28e8bf317d62d3c77f8c4f175a13745db4eab85de0ba422a89db0cf23aac7604f2393b63dc277ac39712b624ea792cfb306ee04a464e821305623c92798c2e913c22b647cd4ee39daa3b8a755ce590c722b647554cf99382) (q (ReplayFast.packedGroup 6 0x2f945f08b431a7238345f88e3318ba282c6b48bc8985b27046838e0d1a722f947d98377175e2ecc28e8bf3173e2f845f58473185a2d3c77f8e17189e383c5cb8f6f0c623a446098b4317e225bc7198d391c1a2fc45f28c5d1416020c5e44c2d9a0e3834498892f1ce6318c49c8c2d1dae3f1c7d98377175e383c63089391c1a2f945dd8d551f3a2eb454c8a9d1556262276bced71d4234e47068be108e62ae45188c369d433bbc6c98b551d4238c41738f6492df27047068d391f660ddc5d78bb30a3a2f842398ab9155630dc5bc82ef0bde04246494eef92722a3c4be8a870cfa344c6658ea10e4636347778d8e931326244b78b94985b270449c8e0d1a722f945f58fb306ee2ebc5f08e7308e62f7c5088f7f16d62b3c5cb8c2516fa3bf46168d551f3a2e3455c82ef0bde3e5c78c8c93186e057431881091c223a446094d079382383469c8b1b1f660ddc5d78be517d639cc68389c1151e2f945f58fb306ee2ebc5d9851d17e62e7c70c89e31f4e27044ac89e31c1a24c45f28fb306ee2ebc5d9851d17e62e7c5f5892f1ce637745428d3912b238345f08473127e01e46fb8d57017a2d0c7d68e0d150a34e40408eaf1f853eb65188c369bbb2db46a68c63103e37da7d3ca611b0625f449f8a8718c619f46df813d18ba363c6c6804f1a26332c3918eee9a0f341c7078bdf1dfe3e9c5b58c63156e2e5c49c8be71dae3092777cdfd18bd36fe7068be108e627a46518c3693d328c469c4e0d938211cc5f28be11a7238345798c371f660ddc5d789e91e6a2f244ac8beb176614745f98bb7178a24fc5788c4f16de01e46df4e0d938227a44f18fb306ee2ebc5d9851d17e638347778079176e3dda777c9c117ca3bbc5f58fb306ee2ebc5d9851d17e62dbc5db8c4e9c1b2704706891d192200246ee8c4116b618c47d68be51dde34e44f48175075225647d98377175e2ecc28e8bf317c22fac5db8b4d189e2f145b58b4f16de2f7c6308bbf138e33644e489c7150e34e45f08473161e314456589d313823ecc1bb8baf176614745f28be108e62aec5568c3716f2343c0848c131d9218645c349d399be02045188c3699b3318c79a89db1f52271469d8bc9175a2c9c3058b3310f6232c5fa8653194a382c1448904977f27045f28b6b17be2a1c5df8c411f660ddc5d78bb30a3a2f842398ec118c6314466c89d305de3b245bc8aad19be2cbc43d8081175a2c4461b4cd993822dac5ef8d3907523ecc5f0847319b22aec5188c36962318642c38cf299b331841bb8baf19be3364692887b19162c445d6872b1a693146543893f12fa2a3c41e854f0d5231445408d8f1996344c6fe87231b85383669c89e902ea311a6dfcabb01022a142f68cdf107a153c6e08dbf1c1a2a047e08c731a162b0c71e4fad93823ecc1bb8baf1c1e2f7c5104eef938227a47d98377175e2ecc28e8bf3176e2d345b58bdf17ca2fac4ac8bc5127e3ecc1bb8baf1c1e318469c8ca1123a29dc6158b3308aa3bbc4ac8be517d62f14543893f189e2d3c69c8ca1123a29dc6158b3302ea3ecc1bb8fad02ba30646318c21193a2df459782b11e4e3e2a777cbad1dde25645f28beb178a24fc6278b4f1a7230ac59982f51f9a19e47e5877118c53bbe64582a91dde33ec7e58b2f097a379c67f4cfb9a72328448e8a771f6633ec7e6c95917ca2fac5e2893f189e2d3c69c8c2b16663ecc1bb8ba31aca318c5688b7d193a0ac47e64fcb97ca2fac6278b4f0cf2318c5be8ccb1f9624124f4c9c11a722f947d98377175e2ecc28e8bf317c22fac2398a2117be318470789e9176e2d344ee8c4f184a2d3c7d289c11f660ddc5d78e0f13ba318469c8b1b176614745f28be117d639cc2398b13150a3ee407387131e6e1c4c7d98377175e383c4ee8c6117ca00243188c411f6a346c4e28c9d0a4a2c9c2f0860b01e62eb45e48bf511960c643298c4d19ad3cde78c8f3716f22b845528af3092a1c4461b808119ba0eec3548df91b3a32fc6c5870d17ea182c68f89211f6a393c64e8b31158a336c74e8b289e6f27040738a851a723ecc1bb8baf176614745f28be108e63cdc6238c35179228c458c8b7b17d230dc55684950b1a0dc44538081170633727d2cb6f15e22b3c7b78631123a3ed47488e4f14ee32746098b4316623e945648f550ba62eb45ea886316ee268c0418bc89eab27047d98377175e383c7b78d3915e2247453b8fa5165e277456786311c9e2cc42398be11d222d0c6098c611f6a32746e88bb30a3a30dc7aa8aaf16f20bbc2f789e11926057404a8b889eab2b2469c8be51eaa35a45e44f6f93823f1c5678d3915e23ecc1bb8baf176614745f28bbb17c211cc78c8fc9188e2de45188f6f18262fa423b8c370bda0dc44538f9f155e3ac456a8b94970732ec1dd4d39938234e45c78bdf14423b545c149df93be2baa69cc9c11a723ecc1bb8baf176630ec61c8be517d63c0462789c11daa3ecc1bb8baf176614745f98b83176d3e3633c8c629d2b18647644f4997ca1ddc7644f0193823c045f28be11f660ddc5d78e0f13ba31844ab8beb08e62d3c7a489571d2a3e34498892f1ce63d3c6cf8c069d2b117449c89571f1a277457b8fb306ee2f945f0847316de3a546608b270c1e223c5e48bf5144e24b461b8a1b0a963b2456a87771afa3b4250dcfb306ee223c5fa8113044e2f94593815d1436) (ReplayFast.packedGroup 6 0x2cbc6a88643093e372c7104e9598a6333c70582891b8214ac2398be1158230dc5648aa7154226cc79889311f660ddc5d7892f1b263a5449789311ce6364c68389430932373274acd531d2a2eb45a68bdf16d5314e2458c5292d718744b584c898fb36244a082169aa72bcc5f28bbb172a2f846098d891b0e3ecc1bb8d07125e255c4a18d5300f231f45e68b5306ee2cbc26487bb14f617e44118e9a96a735443218005093e2ffc5a98d7914622f945f08c131f660ddc5d78bb317d6341c7618afb07362c746818ad1186a2a42518cc9d18c22f7c5104c7d97ca2eec5ca8d8917d63ecc1bb8baf1766341c10b845f14562c7471086431aa231f46ec8a31187129ee53d8c8b09e22f626a8ca3f1a093cc65f28d071e620afc6a88a5718b935467058bc911ca25e2798cf31126224bc7398a651aa2364a6e5cb2500ce3a6a62ecbe11e6224c4683892f1ce611cc61b8c5d1b96363c6c987d51cfa17346cb858d1a9139f65f08473186e24c462e87d51b963cc473e858d1a9313dc1558d709cfb2f846838e7313ae39f46cb4d8f9e62341c4a188ab04262a1c6c74c5d88e62f8461b8ab51e62341c4978e7318ba270c71b87d51b2e364c4d48ac112c23642798cd0710f22f947988bc911ca25e2798ca571e6224c42238d07125e39cc62e87d512aa35245478941157a341c7398103021a38946b04c5d97c211cc62b8c369e63111c6a8cd071ce622ac1098d50983718e40078c1b14ee3cc2703c6790e26276468d49b7936e16847034a9198723762703c3591a0e12644eb82ab14aa202c1d78e0719ad2b0e561832d152129ae68389a513ae0dc42398be114d630dc662859d125e39cc62e89d708e62f845358c371a0e22ac4a1894d12fa26941b88cc500fa38042ce8879150e33e46c782ab15120a8c0868cba98bb24c46d4888b0b1a0aac65d4a6b93ae341c4d28a6b18ba3ecc1bb8baf14623ba45a64b919a0e2f945f5861d120a22ac2c68bc49f8f24bc73980e71f8d2bce7d98377175e2bcc7748b4c9f8f01e46d44e9597ca3a52535c10314d531de4e08c76942327045084c5593823152774c9c11dd13bfe4e08efe990327046404bb393822eca69fc9c11a7d35fe4e08d7e9bdb27046f64a15938228525cacb951f8d32264e08c8897bf27045ef4b8f93822e3a63ecd071f660ddc2e9812918f931764eb83711a0e269462e85471721317603e8c5d1c65341e6838c5d13d2383469c8be5005e35a45e44d0797ca383469c8d07005e35a45e44d0793d2270403e8be51f660ddc5d78beb1a0e3cec60587131a7224c44978e73101237247bf8be51e6a27047e38fb306ee2ebc707880900fa2f945f58d071e76302c4de89bb17762f847398473141625cc7e08b43181a2c9c5d68a2d06e2394c6628639124226846d589ef16c62e541c98fbc9e6b2f246b48d389eff2f7c7bf8da91e6a2f245058973181a2c9c1b8888b0b1a347c6b881b116b63c642b08b8c93d338345f0847313d23cbc7194f359ad234e279dc9c11f8e341c7068d391f660ddc5d78be517762f8473984731e762f7c6308e0f1e6a2f240178d571e8204f462e8e051416365c03e880b16860dc47e08973198a2eb459385b5090226842928fa917ea2e54490800f02262a242c38b8717a233c421f8c369e8338345f28d3917c23cd45e4847313d23d0461b4d579382355c4e08be517d6310c7dd8b6f189e2e5c4f18fb306ee2ebc5d9851d17e62e7c70c8a61150e24fc7068d3917c2341c79d8bdf1c1e3cd45e4802f13b611cc59880bd168628b45aa887900fa31747638b791e3200246ed8b1d1b192d564e08be51a722f846838fb306ee2ebc79d8bdf1c1e3cd45e484731886278c5f58bb30a3a2fcc5cf8e191f76298405e8b43145a31841588c9d1662383401789db1f8225cc5d68b271f5209a45954d5797ca2fac6218fbb16de313c5cb89e31f660ddc5d78bb30a3a2fcc5cf8e1914c22a1c49f8e0d1a722f846838f3b17be383c79a8bc9005e276c6ab8c6918ba14ac7638fc116f22eb42928f129f7738345f28d3917c23cd45e4802f12b22a1455b8fbb027a31747028b5500fa153c49f807912e6337c0558d8e9e77310c4ac8e0d17ca2fac7398b6b1bb22e5c5428bc512fa24fc79d80791bee355c15880bd1abe36dc5c6835d1a722f947068beb188637644ac8b6b172e2f144be893f1e7601e46fb8a851aae0ac473980bd1abe36dc5c68f19123a32441778aed156e05d45478c97152636ec5f08473010228c461b4dbb99be20f46dd8a831b8936de55b8a85151e31d46db828d027a38146e48d850a9e38f46928cdf132626440e98e131aba164414c8d709887270469c81751a0e1c4c7068be51f660ddc5d7867908aa32845d18d651842309c7d58009123a383c6218ad915a227ec4a28c4119222f7c64e8f9b17ee2e345558f7b1c221a343b38e211d91341e7068d3917c211cc6838ab9146230da683c9c11f8e341c69c8c2d19423ecc1bb8baf17ca2fac5f38eff1c1e2fc477789d7169e313c5cb8a2d176614745f98b9f13c62db4543893f123a29dc6488bff08aa2eec6df8809027a31747028d8d00fa202c58e8e1b1ad234e270dcbc906e23f046628bad134205745ca8c271e62386c5f68b789b7f2e147064eef9c1a34e45f2802f1ad22f225f3cc2d12b238346318be71dde2d546df4bf188e6)))) (q (q (ReplayFast.packedGroup 6 0x3bfc6318bdf12722dac5cb8e51137e311433e8bc492fb39446cb8a87127e3514547897d0cfa353c66589691a25397e5278bba982b3f1c60a8c03158a397a5c0c9bf129e254472a4ce7996229546738b2f154e2e025e3cd97127222ac5438bc6986f2b1c22e8c3693bb27745698d6899fb365c67e8e0e9a5f2fac52687ff19a133ce6798c16987f39cc61f4cf397c22d1a7c2c97d1f0932c61918d969ce71e946cb4d8b90be365a7e3c25d1b2d2fae36f8d969e930fbc6cb4ac381a6365a563c8c51b2d28960a28d96936f07e46cb4e518cbe365a551ce511545389e22589db1ca526e609b80ff003e26e471a4be594a22eec65287a517c925266d78b5f1a562da444d8ca8970b2ac45c24dfd92fa197c6658d131a9e1c8c6fe8d5a9dfb3bf46314e6795e2399c55f84551d152b3608985731a5537b64df8c410752278c6708f7d1bda388434680f9190e36cc5664b1b9b2e217c1d48ca100123104615891d14ee31945fb8b27165e2c3c498892f166625645898b1b120a25247a98e2706c93d4e4828961099136ce179854b1b65275e4eb839a9687365c4628c17149e270c5a349d789f21a0a5f0ca2f169526be4d78be09cbf397c5f04eed80f23bb261bcab51c6d3e3672a8f8d1cd935a64398e449dfb24e437b8efc98632b3c33c8cec991b365c4628c8c97b72d145ed8c3117f62d1a7d9cd97028a38c2798cd97028a2ae47184ef79b2e05145f08ca31ded341e54280bd00f224fc6a74a639b2e05145314e619cc22f8269bc9bb137a34da530cad315a22982653cb1d00ce2f0c2068ca69d9311c465249ab97c226bc6ba8a5f1356305a5a4cb491d91295e30c8b491d913e0e6cb88c51f052e666cb8c391dd22e646404d9797ca365c5e48a571a0e2f946cb8bc91e623ecc1bb8baf1ad23ba45a64d079a0e04f42398be1194630da683cd0708e62f8461b89d7168626a47a949d797ca3ecc1bb8baf13ae073c6cb8bc91e622d340b38ee893af2f944eb89b71b2e2f245128f311f660ddc5d78bb31776341c56389a7172a2b0c7748c39171e2e5c6308bad1e922fac7e38d8a97d73ecc1bb8baf1e622b0c5d98c39027a328c5104ac397ca365c6b48bc8958f2b1c5f28d971ad22f22563cac717ca275c4db8d97179228947988fb306ee2ebc5d98bbb1a0e3ba461c8b8f172e31845d68f491f8e2b0c5ca8d8b9b162f944eb8fb306ee2fac683898d193a2c247398dd902ba1fec4338cb105ca030c67989d11a5d39ce4988d07125e39cc7004fc797ca275c7d98377175e3cc47748b9717d62ecc61c89311a0e24bc7398fc7154a275c7d98377175e3cc45d98c391dd22bbc5c68b4d114e211c76388091c0a366c4058c79152e339a7e3cdd91c03387c04083811c023f1c3868a7d1722364c3ae8e98958f04f46518be51b2e2f247988fb306ee2ebc6b48ee91699365e6cb89d706e22b1c43c89791a0d365e56388791a0e2f842398b430a8e23946244ac79a0e151c4d2893117c224bc7398473158e17344558b431b2e364c7998371111616342958e0b1fa235b41448dc7119629ac5b389b71e6215847d08dce9b8f341c2a38ac71ce617346cb892f126222ac6c98371134a3ccc2c68e0b111635b4144847317c22d0c6e380e7120a2be449789311ce6341c4558d9301ce151c2e68d97134a3ccc2ce8d9915362a642f48c5f0e463d3257cc99714d5371e6838547125e24c47398ac71156364c4d285cd1b2e3ccc2958dc71b322be4498892f1ce62cb46604af992b211cc5f08b4315f210ec5988f311f660ddc5d78b7d18c22eb464e8b091cfd2df668385471ce62f942e68d97125e24c44558d93134a3ccc6cc852b1b8e25645988beb17be28445b58b97189e2df46554b6781ce21ec4824e7f97ca2fac7d98377175e2ecc28e8bf3173e386473f8b6718c62b4c6c18c5515e21fec0ae8c191e2205bc4fb8f9713bd39fe7d98377175e2ecc5f28beb1cfe14944de89bb17ca2fac7d98377175e2ecc28e8bf3173e386473d8a611af62bc40b78c189cff3ba461c8b971cfe313c6554e7b8a4a2b4c3898e7a96fb2df46604d999282341a563cd070a8e26947398ac71b2e3ccc2958931125e36646c9894318d2341c49789311ce636646c9897d0a8e26945638d971e6633e449789311ce636646c98d071286151c4d28ac71b2e3ccc2ce83711b12361c6d28bcd133a1bcc0868cba979b2f345e982169b4b24bc4988e731b32364c03c8d070a8e26945638d971e66382c2ce8da506e23f44295847317c22d0c6c38f3112ce2f343798cd109b235b41558561132e29ac7d08dce92cf341c4d285471b1224bc4988e731b32364c4a18bd3042d31a65438c689b33341c2a389a51ce62b1c6cb8f331c160a242ce8da51b320dc46c48d87125e222c2c6801f1ada259c4cf899d19a2070c5e68bd312e2085a563cac71a0e151c4d28d9111ca333c2958aa11bfe341c4a084991b9937fe6838547134a36444728ccf1c160a2403e8dff0b3a2b245608d87125e31f44b58da512623c2c13882cb003e3f1c68b4c7d979a2f4c63e4ac79a0e26946c88a9f158e39cc2a388e51fa23a546838547134a364456388e5199e382c144859d1b4a37045f28bbb172a11cc5f08ac1186e2b245538aa11366304c6c38f3112623ecc1bb892f1ce62cd401788cb13322bcc6a98d931d9e2f3463e8a2b12d6) (q (ReplayFast.packedGroup 6 0x33cc27b8ec893f711c44fd49af8b4614cc4d749fb8b4227ea4cecf171cc133261ac85a11992267452a4cc19cd635d46608e611e36258c2388d96998339ac78b8d749ca3394466089631b531a1c38289aa92eb29945e24cc18c1e24e4660897d178a39444728ca5189225e4667802f132e25d46d4898112fe26a422e8d8b0a66168c4d74da9927233044be8bc51ca224c44978b451b52297c4dc8939198224c44be892f12aa12c45a28cf31b2635347288b3d1c762a2c6b886411a8935c65458939151e332c40f845d023235c41468aa30d6e34624dcccf30a66362c22e89b89b173ae45db4e519cc239447308ca31b162c9c3b882e71066223c61b89d71272329c49c8c45144a289c61b8ca31f0a2ecc52681130ae6089c4d887f503ba2f445af89f11a4e2ccc66b897f1aea25f45e28bb71e363ae2653cc89188a3e124ebcc81144233f461c4d8b927233044be8bc51cc2328c61b8cfd1d722eda728c9630c1e365e47285ed19493c765458ac519b52c2e5858f1c944b1ddc5a44cfd9e36059c04189af1ae93e1628e8bf312fa2f146518bb699831bdc6604dfd950e35145478ee9072e37f255ecabd18723e1275dceb91d7629c25c7ccfd171d2e165128b849bfb37f46cb4efd9ca23bf27a9cd8b1ea5383e5c78d9715a2217c707885f11561322707ce0f17860ac42644f499e92275a4b5cd8b12d53f1e7e38ca69a0f341c6cb4f8d937e3e32776ceed1b2d3b267398ec89f3339cc7cc4bdb9ce62f6a75dcac71d752c565128b149917322c6304f079e0e365a70fccb11c3d2f164df8bc4977b28945de49c3958e270a532cac714c93b7e76f8d96926b24d46cb498d9f8e26324bcce7312f129be5378d96980f2b1c6034a8999622a22642ce73190927b673989ec9d8f28947634ee79ce63b9a5a0cac716813b164df8ec49ebb3d746cb4e23944a388a79eca251e793ebe4db8fae9cab26fc72a4fa1944a3e827a3ca251e8d3d7e7a48f5e9e9728947a54f5b9eb6365a775ceeb1b2d3cce7398f329d7b2b1c75e4beb97d63b3a77dcefb1b2d33067288cc09e133c246cb4ef39de6365a75fc9bf1d7d3a4e5128e9298eb289463a4d459a8a365a741ce831b2d353e6a78d96993b32746304b3f958e2cfa64ccac719312b967078b8e991f323c5c74c25937e30926bfc9bf1afd35ae6b58d96994728946514bf597ea31825d6cbad171d313e4df8c4e9c3326fc70c4e6d937e39b2742ce731d093a5e4db8e96987b26dc61e4e6f9b1639ba64fcfc7193d356e6ad8d969d1b3a345c74c459ca231125b9ce5116e529766588a5c98d732c46354a5b958e296a624ce731891312e5128c4a97f739cc5fd4a73958e29ca71bcac71c6d38d65638e349c6728947194d0b9962342a52accb114a9300e7e38c0299bf26dc66f49fb9b16132266bcd8b0695336e7e38cda95872b0c66b4cd197d63342667ce73199d33367398ccc9353362c00f4ccb9ca2332a7d9cf49073533265618cc8994b39cc6524cc59ce6331265bcbeb196d314e512802f18a52cde59b8a2b16912cde640851d166e3ecc7354b379902147459b89bf17e62d3c4d48c4e966f3d144d58b370c1e318c5c787131c1e27ec59384710b6a323c5268e530f2a044c5ab8d2a966f39cc7a28a5f11ca31227d9cbf3135326a45db4f4594522d224d4ca251f41315e5638ab518ae043459f8abd135228945d9851d17e633cc5a28ca3176e39aa4d4cd9713522a3c7a24bdf9872288250ac9bf0aa6186450a4c6198c22e3e5c78bdf166e3eca574cae315d12b7656e8ae499e733cc5dd4fb397be28845128e3313363eca49ec6791c0e2b3c49e800e966f2ac45104e2f958e38ba5c7cbdf171e2cdc77b8a20966f28945c78bdf14422cdc5ef8d131dfe28844b4891d192200246f48ddf16b605d44e2871305de0d745768d0f1a76292464b89f5019a14bc50f8ce8992f26fc1778d1306ba2bb40ba8bdf1dfe28844b4891d1922325c56c8e5914c6376259bcc7517193eae33c8faa9b6336c47be8f93166d27fe4ff85d30c5611546508f571842309c0048631062a23743b38dec943f287c4248b369a2728944df89c51a2627fc77f871317be28444ec8a21128a0024318891d062a2ffc6208de3193637946488e071a36252c6ec84331392271c4e58ab718ea38cc5c68b3515da08946878c9715ae2b6c56c8e4f1b5e29245238c71197136be4df8de3129636bc6f28c9b1b6a28f403a8deb19722bfc3098c711a7e0ec46544945944a288478c8c751719271651289bf1dfe1c4c5ef89c51422276468f8a2103622d6c78c8c75171927166cb8a25137e1c4c0ba8a2112d20024318891d1882377c6488bf7138a30bc6ec89f513f625144e489c7156e31d429789351c662e3458e8b3515da343c64b8a1d15b638846bf4969944a25a2689ca251dfe1c4c5ef89db1a2628944df8eff13b61c4c5ef8e31144a28844b489bf144200246208ec10cf2298c6ec4e319422288471880090c6224745ff8c411922381c68d8dd91392271c55b8c751c662e3459a8aed044a343c64b8adb15b2393c33f83930b36360471088911a7d38c65128bdf14423c6463a8b8c9a27347c51081b118ea2d6c78c8b8c92d33c6463a8b8c9dff2f7c51089bf1ca228946cb8eff18c625a449c8ccb1a261a9c3918e311e6239047498f2b171e245c7b64969937e) (ReplayFast.packedGroup 6 0x2bd45b78c8d14c62f7a57acacf15ea174c6764bdb989e2d3c7288c62996f255c5e28e6b175e0ddc5a28c4f169e32dc4ab8bc51cd62ebc1bb8b4511ca27b46798bdb11160aac544842d1ad532de5288a23196e26cc4d5824d195a0ab45ab8e531ca2318a65bcb4519e6222c27b82ab0b1a35aa729c9d91ca52c7e6438957178a39ac78d8baf06ee2d1430c87771cbe294447289ed19e62f6c44582ab151210b46b54e83990e39ac78d8baf06ee2d147418bc3163e2cd430c87771cbe29444f68cb6963f2ebc1bb8957178a2c7c6278b4f19a2219c29289d9195e0f845ab8e5299a339446314cb7934a3e667cc8cf2963f2ebc58f81130e5629345da80a70ffe01c465b84f919a1321e7358f1b175e0ddc5a28c4f169e3a2c6438c411a3a39446314d1d8a4a105c68e8b2706fe0fb45268a510bfe312467986f317ca26644cb8d2f107635aa643ce8b1e362ebc1bb8c4f169e1da464389211ca2318c29284171ea63472643c7691eee24fc7358f1b175e0ddc5a28c4f169e39446318f53190e06c46838c4f169e3c6c5d783771eee394463187690a4a3a2c7a98c87036218e420b8e6b168a115455f8add15d21fec2e98e5f1946296c5a68a211732276c4c68a7e9a0f2dbc03c8d071eba33cc52f8bc31e8a2c2c59a8a151c3e397a7a9cb271eee3a2c7358f1b175e0ddc5a2844b06fe0fb45268a510ffe31246798f330de626947a98be519022cbc0178c651442326461c4c1b9ca2318a646cc4f16de32646468c249e372ecc28e8f1b18362af45978dfd150e313c74b8f1b1bfa306c5d98eab18ea2e3461c8e9315623eba74bca6316dd2a1e5a68ee913c63ddc5438c4f04263a5c7c18b6f1d562de27d7c09b1c5d37f66278b4f18c63c6c4f1897d1eed2af678d89e31eee24fc6278b4f157a2eb46fe8c1b1e362af45d68bb3189e3c8c5b78faf1872298c5104dfd98c637f47118b4c957b306c78d89e31eee24fc5d98abd189e2d8c2258a7916de3ea478d8c1b16c6149420b89e31eee313c690800f14ee31947768b6e9f533ea449a8c4f16de25647598ab31c6d24d661c8a2117a224d253cc525082e319453c8d2096c73c6c4f18f77189e2d3c4be8c629f5f313c5b789e31f5e3dda5e8c9db0a4a2c740078bd112422d8c31c8dab156e38cc7ad8b3512f632bc3f981131405306e78d89e31eee2b9460d8a6f1759306e5728f1b1836278c7bb8c4f1dda2dba64ccc4f16de25645598eb31931306e0ae8ae51e36278c5d98abd189e2d3c60d8ae51e36278c5e38f769837318c60d89e31dbe3dda60dcc391442306c73589e31eee24fc5478b4506ee0dfc1f68bf51ee239ac4f18f77127e2a3c5a2837706fe2fd41f68b2702ba11541d489f51dce2f2457783ed1792305c6518a4e95df3b1c5c68aef05d20bbc68285d3160a319458a876905ca20ac3b18ce91be614bc1418d511b613dc67b885d31dce341260dcc2f183631d45c64d059792328c5274c17966a0fb45e48c1706fe2fd45938af50ba631941728df3160a34146a88b3b168e04bc3798d6b133220ec6684b05960a2c0464e8e8d1ebe2d2a547c15d151e3bf46178b2707da29444d28f331ab633cc14c8c489dfb003c53b8c651946174c72f4f1b9e3630946278b4f1df93c6e7458f1b159e2c4c57b89bd189e2c3c4ec86790e26381c655893d0c72248400781b118822cc47258dab16be35cc5b18a771ba2374c4dc8f1b1d16381c0078a77124235e45898b0f189e32ac5e9894d15ea30c40948a3b164525365e98f1b1d16381c0d88b13161e313c6558b3116ae18e4389867913b22bdc612894d17663c246678377172a2ecc7458f1b127a14746518b4d1dd22d045bc4b959cbe2e544a089a7065a3ecc7a48b27075e2fd45668bac972b2e5456a8a2313fa184c5078dab12962d7c389850716d2290c4a44a0f97ea029c26782710ffe334458f82cb141e36ca4dccae5072621cc4dc89551b6a3df46918db5136a26e45af8dab173a1c4c33c8e6b0896362c1bb8c9d151626344e889cf119e322c66989d115aa161c50b8b510986277a669ccd3182a2d8c261882715d627cc4fc852f0fe6292c5814c1596a22c7441b8c149a47348c51385e1148628043f98a031a4e226c4e88a049efb3a2c70386390cf21c4c490800f14ee25540d88f7d16423a2c57b89d91c0e18e449081b116262c3c6278cab072626e44398bab001e374453b8b310cf22b3c7358db5136a37d47238ec906ee327418c8a8b097a30526facdf5175635fc5158e651456233c6708ced15c638742cd8cad13f539965748e1d0b3632b44fd4f7d975a112c7be8bd113a232bc2c3898b1cc93df67be8ae914fe35fa500ca1914012c0e6938a02931b3df455f8d7f110236cc4c649559d162bdc4ec8e07124206c449e8acf15ea25544f989df1606262c73249559d162bdc4c6898b1cc93b265a28ec912c526e63098db5031e35fc4c6cad5145627f2667ce6112ea30e46518a209e1339ac78489a50a8e333c4ca8ccc9e1329445a283771792293c784898d00ea3272507c8cf1915348e6918a0f166a03ea6c5cb451cc2297c5128f0714a13c265e48a4f1e122d2a78dcc25189e2dbc78d8b4d191a3ba278dcc4f14c62dba5a8c52508962d4471349fb86da28bc01f498199fa26045a28ec912c526064b1898112fe26bc4fd8e609d93232c2388ccd1346))) (q (ReplayFast.packedGroup 6 0x29724e1cc4f19fa35d477089ad138639845a08bb317862de473087cb158a2ad452e4b799d722de455c8bb696f31f2c5628a5c96832e5c5b5851d187230dc5328c071682296c72a8e6d16f224c44978c63137626f449e8eab1781270e5cb8e6116d62b946408bc318722b143e58ab514b926b66ba8ee11cc226b45a28cf319fa313c4e18ca31d722eda59fca65180e2cfc0818ab11c6a31b41098e6c95872b0c4b1898111961a744d28ccc958736a44c084991cc20d642d083af158526064c08e231d723d2c6368bc5188a26047118eb91e9631b470c8bf30a3a32045d98b49145e2c1c7e38b39169d3f1e4b18da91cc22d0c6ba8983129e25fc5c08fc71ca216846318c9f180e276c38985e11786347c2c98a611b5931166228b81129e38645f9851d19022ecc4c08eb9164239445a08b4f18c629c46d489db0bc239842d08c9f1cde301c5e18c771ce229847408ebd1cb224f469b4c4594be31144b18da91cc216845608a5c988b232c472897c9a6f310469b4bc59302388c75c8ab51cc236a45a7497d93463312711cc4f1c462eda7a5cab11e953c6e0818cf2969f258c46588e508e2329252ac3d314a92e5e5cb8c4f989e2d3c78d8c6312fa2f1449c8c449e373c6c7bb8b1b15e2381c7bb4b1b96363a2a578cf771e362bc431c892103622d6c7e48c4716de3a2c56789d91c9e28ec6da4b6f82ea3c6a7bbcf771e363db46278b6f157602045284f779eee255c5e28c4f169e397c63189390c1e2dca7bbcc4f169e397c631897d1eed397e72f8377175e313c5878b6f1e463ddc5c78eed15c92e3e5c785251e463ddc49f8f1b1d16313c5878b6f0e26397c1bb8d21036231045ad8b6115c22b8c64e893f150a09a47668b3100f2353a64ecc9d00f23d725c7cf231eee24fc7458c4f161e2dbc5428f1b1cbe0ddc5d78bb30a3a2eb45c78f4713b635145a68b1d063232747898eeb06ee2ebc5d9851d138e2722789cf1316f22ab44e4c87b14a1271e4e389c913b63c6c0ba8713154a2ab45b08b79123a0c546498c911a2a3d645248ad91d6e164c5848a2d1f122c245168ddb1f7d3e266ed82670fc23e22791cc4f161e2dbc72f8377175e3c8c29289c9138e2eb47a38b4d187a0ddc5d78bb30a3a276478d8aa5155a2de45bd8f19192618c448e8a3f192236047ac8a3b15b2393a61ec957178a2a1443d8c3c9e47276478d8f23124206c46208b5b1c8a27647918b5713b23c8c3898b270c722d7c0d88e5f06ee2ebc51d8a35148629042da8bf51a4e11c40898bac96af2cc45ab8c410362255c5e28c4f161e2dbc3898e5f06ee2ebc51d8a351482039c4b589a910f603cc1388bad193a2fd408989dd06fe34aa722ce4515c22b9c61a8d8114722d72587c7131e362c3c6278b13174627647038cab1f56248451d8a451b012e8e33c8e5f06ee2ebc78d8e8b1eee2e8c6508d6515ca002456889a5188232747468c2f1de5397e78d8c4f1cbe2dbc62486790e263a446158f1b1cd635d46278e5f189226745878cab166228ec7838a5e98573a2c7bb8ca1185630846b2800916662cbc6208bf7164e383a624cc4f169e318c49c8c490c1e332a72fca85189239ac5a28d751e363c5c72f8abb0102337a624cc4913da3c6c6608f99191e313c5a78b6f1ca22cdc63189410e26057478d8009123a2ffc6208a771c0e346c5fb8e671d1627dc4ff494199423f2474589ab147632aa7cccc4f169e3e646278e9118922dba7ccce5118c531260738c489d23276c3898f1b0cf23eac7918ba308ce24847458e91135527b64d28e6b168a35d478d899d0bda27b47cc4c2f985e2c9c4a08fb31e4625844ec8f769e3739ac78d8baf06ee2d146648c8d189e2dbc6438d75144230e4644887b1d92294455d8ee11cbd28865108c4f1992298c5b74a51950a337c61e8c4980f22f12791c7131a35332678d8baf06ee39ac5a28cc91cbe3c8c6ba8c491dc22942624c54711ca31244d285471e65332678d8f23175e0ddc73589ad168a33cc6438cc91912328c4e18bde99933c8c7358f1b175e0ddc5a2849919923c6c5d783771cd62d146ba8c25187e3c8a612cee114a1332672f83af19913c8e6278b4f1e46318c78d8baf1ca20dda791cf23190230947358f1b175e0ddc6438f23191e3b246408b451aea278c7bb8ee11cbe296c61c8f3d144130966128e8b14ca24f461c8a2118ea2e32791cf2312ae321c78d8adf19122ebc1bb8c4f169e39444ba8c63187224f45108c7517193c8e6438f1b15be32247358baf06ee2d146ba8c4f169e3a2c7bb893f1ca2318c7918eab1516296c61c8ca314412a2e72f8ee1025229445e18f5d042630e45108b8d005e3b1a56fcbaf15be2c4c7358baf06ee2d146ba8c4f1d9239446558ee1166221cc72f8bc3081a2b14545831918052b7e74583a908aa39ac1bb8b451aea313c5a78ec91ca2289c63186791e46276c56f85e116ca2cbc77086391242003c0d88e5f14ee2eac56e8d7d08ee184c6d98d15195a1c9459a8bdb976a02d452a4c879e362ebc1bb8c87169131266248cf29657112c4ed8b2b1c4d321e6278b4f1e3639ac5d78377168a321c4ab8bc517b62fac6318939164e2dca5f5cb2706fe0fb45268a5117d61ffc4cc8be497b7321c78d8baf06ee2f6c7298c871e362ebc1bb8b1f1cd62d147418cb71cbe2f6c2928c4f1242003c5928a771902) (q (ReplayFast.packedGroup 5 0x14745f98c4e975f2ebc7748b9697672ebc5d94c4f976e313a5decbbd12fe00bc7b6497f989e2ebc5d9851d17e62eda5decbbd175e313c5d9851d17e62eda5d7cbaf06ee25fc6278b491e2e3ae45db8da91f42258a5a4cb4919fa258a5a4cb49189e2ac459a802f18da2b0c5db8bf30a3a32245928b451cda29945398c071caa174c7288c0518c52c967368b251242389a558cc4f1cda2b0c5588bb718da2fcc28e8c8914ae25f45a28b49164a2484713ce27183525f64728c4f15862ac45db8bf30a3a3224736897d198a3294679897b164e2d242c38b3f02ba35da558cab118a529ce5398213153e38d477d8f1a98372e0460d4e6d989e39b46668c810a3a2fcc5db4e6d99fa3e844b14c0794ca301c7364ccd99fa33344b14f1792fe3c5c4d78d74999b33344ca897892ff313c4bf8bb30a3a2fcc5e18e6092ff313c4bf8e6119462b147428b45134a32045618c8919fa258c2f6897712f6268c52f8cf3169228ec54482e305562fec4c18ca30b0e02ac240842d18d6353c6b5888b18da39545958c62958b14745f98bb69d0b33f474289629787328c5db49a599fa258c4d28e8492ff398467e89630bda25fc5e18baf158a29c45618bf30a3a322467e89630bda25fc5e18baf190a260c6cb8ca3169229342a38867190231b45c082ef0226089c6318b5113ca2cbc5ed4a7194e23aec52a8ec7010218545da8c6d15862fcc28e8c89129e38645c08e7114c239446318679119e3af460c876918823e547038ebe958b313c7308ca3176d33364d285471999260e3078d9692ff25fc4c18ac50f96336c54e8d0a99fb33f45b5898312fe36a47308bad19fa3b8475c8c071d762b0c5f9851d191230dc5b5895116912eb65d68b4914462f0c56287cb19b62a7452e4a23972e313c5118a2517663ba428e8c3715ca2fcc09f8587173e2e046318525176e2ad40e78c4b133e339a572cc5715c92eb64bf898315862eb45e187cb1e3925465128951129e288c585816f194631b470c8e711f1a29844f04ee1989e328c5db4b6b972e33f45618b6b1aea3b844d689c314822d0c61c8c8913562e5c5618cfd16d635d477089ad138629045a18c39191232045138a2516fe13ac5858b48935726ac51b8a3b16921ddc5148c810b0e2e1c09f8a7f09d626c435f830f17c52d0e6278e611aea2b0c55a8c37168629946038a5b145e38bc71b8e551cda026c6318f31176e2fcc75d851d127a322476289bf13823f4a520c9c3135a35d47708cfd15862e7c5f98eb90a3a2d0c6448c811482289409f8a27195a13ac5858b48938735d47708e6119fa270c5cf8bf31d72147455a8b4317662f845e18ac10f96) (ReplayFast.packedGroup 1 0x1766328c5de4bb3976614745f98c4e977b2ef45c28b96977b2ef45d74b979766))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x20004040100000000040181010000008100040482000000040401800400000120 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x20004040100000000040181010000008100040482000000040401800400000120 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
    exact eq.mpr (j16.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun a => (j17.mp) (eq.mp a))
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
  have b48 : plus l z d 48 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 48 = true ↔ _s 47 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 47 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j19.mpr trivial)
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
  have b64 : plus l z d 64 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 64 = true ↔ _s 63 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 63 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j20.mp) (eq.mp a))
  have b67 : plus l z d 67 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 67 = true ↔ _s 2 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j15.mpr trivial)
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
  have b112 : plus l z d 112 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 112 = true ↔ _s 47 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 47 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j18.mp) (eq.mp a))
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
  have b128 : plus l z d 128 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 128 = true ↔ _s 63 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 63 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j14.mpr trivial)
  exact peel_all [5,8,34,47,48,58,66,97,103,106,114,128,135,160,168,175,176,186,224,234,242,257] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b4,b17,b23,b24,b29,b33,b48,b51,b53,b57,b64,b67,b80,b84,b87,b88,b93,b112,b117,b121,b128]) rfl
