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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 119311307448473)) (leaf 35736342749201)) (.fork (leaf 4473317) (leaf 4227345))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 56515293)) (leaf 4301323)) (.fork (leaf 112711552868493) (leaf 119311039013063)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 5021876)) (leaf 53332287299617)) (.fork (leaf 131403384741935) (leaf 53328528777233))) (.fork (.fork (leaf 106115288719541) (leaf 4538835)) (.fork (leaf 792339658304644129070137081888) (leaf 441898509007))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 135804116164807)) (leaf 46843117578)) (.fork (leaf 136905641205941) (leaf 4522489))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 4473257)) (leaf 4506063)) (.fork (leaf 138003407855771) (leaf 56695539)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 18144022454287)) (leaf 136901614280857)) (.fork (leaf 464449839883) (leaf 139104933028021))) (.fork (.fork (leaf 136905372803241) (leaf 4424141)) (.fork (leaf 141304358985975) (leaf 35736342749209))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 42334217674757)) (leaf 4555181)) (.fork (leaf 673482905652448238364382035976) (leaf 442032743119))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 473711993635)) (leaf 435857973953)) (.fork (leaf 64327403610181) (leaf 693292364427837482149534138376)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 4211031)) (leaf 841863303177095435342177665044)) (.fork (leaf 127007083520135) (leaf 476665144109))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 141304358969537)) (.fork (leaf 35736342732817) (leaf 58384753))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 56875785)) (leaf 4358509)) (.fork (leaf 58384725) (leaf 95119232573485))) (.fork (.fork (leaf 4325659) (leaf 69826975162423)) (.fork (leaf 100615985488007) (leaf 1025081454921766890906921844766)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 633)) (leaf 4260129)) (.fork (leaf 69826572574823) (leaf 50467438656))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 4440517)) (.fork (leaf 52229017165851) (leaf 4489645))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 34, 58] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 4 (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 4440571)) (leaf 4260193)) (.fork (leaf 822053845287203943693542834188) (leaf 131403384971311))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 85218258296859)) (leaf 56630151028807)) (.fork (leaf 83022322917507) (leaf 1143923699357457876775989264462)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 1010224360840251973481320742936)) (leaf 56892171)) (.fork (leaf 443643552467) (leaf 56335047))) (.fork (.fork (leaf 59930162520133) (leaf 65424633258007)) (.fork (leaf 4309317) (leaf 140203773255855))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 85221748859011)) (leaf 87421443301511)) (.fork (leaf 4440475) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 767577832769376733023948816406) (leaf 136904835915977)) (.fork (leaf 101716973658265) (leaf 4391293)))) (.fork (.fork (.fork (.fork (leaf 53332555800661) (leaf 54843921)) (leaf 34637770743823)) (.fork (leaf 56630687948871) (leaf 54893079))) (.fork (.fork (leaf 135805190037703) (leaf 4358465)) (.fork (leaf 4506061) (leaf 136904835670185))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 128107668906181)) (leaf 439079592649)) (.fork (leaf 4276505) (leaf 4243813))) (.fork (.fork (.fork (leaf 4563499) (leaf 47832447000599)) (leaf 119311441764553)) (.fork (leaf 4587985) (leaf 66524816023605)))) (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 140202699514015)) (leaf 18144022437905)) (.fork (leaf 57613155) (leaf 4473271))) (.fork (.fork (leaf 138003407790235) (leaf 62128917192783)) (.fork (leaf 124801482793059) (leaf 65427989127267))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 4342101)) (leaf 4407799)) (.fork (leaf 99516339658901) (leaf 55417431))) (.fork (.fork (leaf 62127843418129) (leaf 132507191861423)) (.fork (leaf 4243763) (leaf 478275953455)))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 119311441666201)) (leaf 1129071441495734758279361364040)) (.fork (leaf 100617059360903) (leaf 911196409186092210184164016176))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 757673105447744466510940487698)) (.fork (leaf 58384717) (leaf 66524279136309))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩,⟨(endC h 37 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 14844950634499)) (leaf 4309253)) (.fork (leaf 1178595087991454503741959667804) (leaf 114912858316945))) (.fork (.fork (.fork (leaf 4538837) (leaf 4555255)) (leaf 4309293)) (.fork (leaf 99517816021045) (leaf 679)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 57219891)) (leaf 134705544077493)) (.fork (leaf 56187573) (leaf 141304224751857))) (.fork (.fork (leaf 139104664330421) (leaf 117110136316053)) (.fork (leaf 72019286728707) (leaf 78624276406403))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 44535522664463)) (leaf 4522491)) (.fork (leaf 575) (leaf 64328208916533))) (.fork (.fork (leaf 4588005) (leaf 96218744414255)) (.fork (leaf 105015105871919) (leaf 54712833)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 29139004465157)) (leaf 53331750412365)) (.fork (leaf 4588027) (leaf 99513654517813))) (.fork (.fork (leaf 4489613) (leaf 136903761928345)) (.fork (leaf 4407703) (leaf 4243717))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(monoC true 25 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56628540203047) (leaf 53328528744465)) (leaf 1084509830362490931464203714614)) (.fork (leaf 44535388905489) (leaf 4587993))) (.fork (.fork (.fork (leaf 56679153) (leaf 109410601984131)) (leaf 57269049)) (.fork (leaf 130) (leaf 455858856691)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 118211393151111)) (leaf 4571537)) (.fork (leaf 122609976598687) (leaf 4260121))) (.fork (.fork (leaf 55531042021381) (leaf 460288582399)) (.fork (leaf 68726792233005) (leaf 119311441764563))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276549) (leaf 4325715)) (leaf 2431034422976244434814670925645829369170640906)) (.fork (leaf 95115071037453) (leaf 886434585716887172541300916262))) (.fork (.fork (leaf 673482905652448230117843501064) (leaf 38655893521)) (.fork (leaf 713101822022495500225963294736) (leaf 140200686117023)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 4489631)) (leaf 67626341195803)) (.fork (leaf 105015642808479) (leaf 134702322327605))) (.fork (.fork (leaf 130307497500845) (leaf 110512261177481)) (.fork (leaf 46732801122309) (leaf 807196750615330164414538596358))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 22 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide)) (by decide +kernel))⟩,(carry (leavePort h 12 (sub (by decide)) [14, 15, 9, 5, 29, 45, 78, 79, 73, 69, 93, 109] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 32, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 43, 3, 99] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 114912724066501)) (leaf 1143928535060736335292688089166)) (.fork (leaf 4227437) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 470893077275) (leaf 871577492225609516479219892256)) (leaf 24740957888517)) (.fork (leaf 4424129) (leaf 4465183)))) (.fork (.fork (.fork (.fork (leaf 4292991) (leaf 443777786579)) (leaf 55056939)) (.fork (leaf 4235779) (leaf 4456911))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 18143888220177)) (.fork (leaf 615) (leaf 990405230067978467210733617168))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 577)) (leaf 110512261111943)) (.fork (leaf 48051224604) (leaf 463107498759))) (.fork (.fork (leaf 57285435) (leaf 1183547452611514839356069757022)) (.fork (leaf 473846227747) (leaf 4440541)))) (.fork (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 141304224768237)) (leaf 1084509830362490931463398277174)) (.fork (leaf 68727597867061) (leaf 226))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 103915459813421)) (.fork (leaf 4407731) (leaf 443375084243))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 2 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(monoC true 25 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522399) (leaf 53331750395921)) (leaf 4325661)) (.fork (leaf 55528894341157) (leaf 451160662759))) (.fork (.fork (.fork (leaf 136905775456473) (leaf 4456849)) (leaf 56351433)) (.fork (leaf 4473315) (leaf 57596769)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 57629541)) (leaf 4210991)) (.fork (leaf 4432411) (leaf 29140078338053))) (.fork (.fork (leaf 57056031) (leaf 4211015)) (.fork (leaf 4407759) (leaf 53332690001999))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 65427854876743)) (leaf 85214231765019)) (.fork (leaf 53330676293663) (leaf 41743278143))) (.fork (.fork (leaf 140204578889951) (leaf 55024167)) (.fork (leaf 132507057627309) (leaf 55974555)))) (.fork (.fork (.fork (.fork (leaf 4227425) (leaf 62129856897071)) (leaf 125909315919971)) (.fork (leaf 85214097530891) (leaf 4342021))) (.fork (.fork (leaf 130303739125805) (leaf 62129856897103)) (.fork (leaf 98416693764227) (leaf 4489713))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(monoC true 27 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 61029808201775)) (leaf 4522397)) (.fork (leaf 42334217707533) (leaf 133))) (.fork (.fork (.fork (leaf 475054334761) (leaf 54499815)) (leaf 58384669)) (.fork (leaf 4211023) (leaf 460154348287)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 35736342732825)) (leaf 111610833232003)) (.fork (leaf 4407767) (leaf 822053845287203942044074016780))) (.fork (.fork (leaf 4407775) (leaf 125907840344261)) (.fork (leaf 114912858284177) (leaf 39058595863))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 136904835915945)) (leaf 114912724066449)) (.fork (leaf 4473267) (leaf 58384765))) (.fork (.fork (leaf 51809779796) (leaf 96218610196615)) (.fork (leaf 1223161534459014884902752075886) (leaf 4292929)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 120406926254107)) (leaf 671)) (.fork (leaf 4325697) (leaf 4440499))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 4555265)) (.fork (leaf 4227353) (leaf 4440477))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 29 59 8 (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(endC h 13 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 767577834835439091427274276902)) (leaf 69827243532351)) (.fork (leaf 113811198697607) (leaf 39192829977))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 585)) (leaf 4391281)) (.fork (leaf 4424105) (leaf 53689057392)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 4260223)) (leaf 61029942616163)) (.fork (leaf 53332690018337) (leaf 96210421866511))) (.fork (.fork (leaf 4571585) (leaf 62129722466349)) (.fork (leaf 822053845287203943693542785036) (leaf 841863304062557166928214507588))))) (.fork (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 990414902064898750246649167888)) (leaf 461765157637)) (.fork (leaf 4276565) (leaf 4227453))) (.fork (.fork (leaf 4456857) (leaf 136905641074869)) (.fork (leaf 635) (leaf 4522393)))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 66528305913909)) (leaf 4456945)) (.fork (leaf 4538777) (leaf 116008879808643))) (.fork (.fork (leaf 69826438291535) (leaf 100615582834823)) (.fork (leaf 1015176725534081272640691126410) (leaf 66528037642341))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4292989)) (leaf 87420906365063)) (.fork (leaf 4210971) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 42817151055) (leaf 458677773053)) (leaf 4522389)) (.fork (leaf 4538827) (leaf 475188568873)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 4366867)) (leaf 42336097181701)) (.fork (leaf 136905775308983) (leaf 113810124955783))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 4473223)) (.fork (leaf 24740152582149) (leaf 1109252612881106658073752371264))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 139104664461493)) (leaf 629)) (.fork (leaf 99515801968661) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 53330676293657) (leaf 53332555735073)) (.fork (leaf 665) (leaf 42280214599)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 836910939368709853920291733522)) (leaf 118211393167559)) (.fork (leaf 631) (leaf 1247918824308831417896466317432))) (.fork (.fork (leaf 42682916941) (leaf 141303956185305)) (.fork (leaf 827006209981051255601953816590) (leaf 45099130993))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 461630923525)) (leaf 4530727)) (.fork (leaf 457201197817) (leaf 1193447346517305449837751713954))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 4276581)) (leaf 4243821)) (.fork (leaf 4555201) (leaf 1138976170883411369896697168012)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 4440525)) (leaf 4227333)) (.fork (leaf 4522497) (leaf 4260153))) (.fork (.fork (leaf 4407791) (leaf 4235779)) (.fork (leaf 96217938911367) (leaf 4588003))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 48934106112023)) (leaf 105015105904687)) (.fork (leaf 53332689936415) (leaf 4555189))) (.fork (.fork (leaf 100616656707719) (leaf 48185458718)) (.fork (leaf 1129071441495703231432567619656) (leaf 135804653068487)))) (.fork (.fork (.fork (.fork (leaf 119310502125765) (leaf 51129505521691)) (leaf 139104127393965)) (.fork (leaf 96218744217647) (leaf 4538781))) (.fork (.fork (leaf 4276601) (leaf 80823165411331)) (.fork (leaf 4440531) (leaf 1138976170440675999679115264076))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 27 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 123] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 4325753)) (leaf 66526426865737)) (.fork (leaf 53330676293661) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 7129)) (leaf 1119161876109595754168954421316)) (.fork (leaf 101716972740661) (leaf 96216999387271)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 86322064891931)) (leaf 99513654485013)) (.fork (leaf 45636067449) (leaf 901291679798411096616602468428))) (.fork (.fork (leaf 4440523) (leaf 69825498701855)) (.fork (leaf 4210967) (leaf 4506059))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 649)) (leaf 4358525)) (.fork (leaf 1134023806189555049689116655690) (leaf 470624609051))) (.fork (.fork (leaf 42334217805837) (leaf 4325657)) (.fork (leaf 48933703852101) (leaf 141303956283609)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 4374849)) (leaf 74225826193411)) (.fork (leaf 4391271) (leaf 59930430972003))) (.fork (.fork (leaf 4440533) (leaf 56711925)) (.fork (leaf 645) (leaf 1163730740281207899548793618518))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 136903762043093)) (leaf 639)) (.fork (leaf 58203051) (leaf 4587979))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 112705378295877)) (leaf 851768033450220264447797690392)) (.fork (leaf 841863304062539150880236142612) (leaf 1084492905179650891422031331382)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 643)) (leaf 4391261)) (.fork (leaf 69827109511271) (leaf 132506789404873))) (.fork (.fork (leaf 4538769) (leaf 681)) (.fork (leaf 1010224360840251973481320841240) (leaf 688339999733990172990103502854))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 58384737)) (leaf 931005867666333555936184696888)) (.fork (leaf 117111747322053) (leaf 4440549))) (.fork (.fork (leaf 54352341) (leaf 52228882915351)) (.fork (leaf 4342093) (leaf 53331750363153)))) (.fork (.fork (.fork (.fork (leaf 4489629) (leaf 4276569)) (leaf 136903762026697)) (.fork (leaf 62127843385361) (leaf 4407687))) (.fork (.fork (leaf 56548065) (leaf 4243789)) (.fork (leaf 132505178546321) (leaf 55630449))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 4538773)) (leaf 136905775440087)) (.fork (leaf 1010214688548219814063071363096) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 980510172086854270676569718796)) (leaf 767577834835439091427274276886)) (.fork (leaf 55073325) (leaf 122610110881991)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 58039191)) (leaf 1049843277800734667185996464168)) (.fork (leaf 4211071) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 122) (leaf 467805692693)) (.fork (leaf 139103053652125) (leaf 1148880900271092483464258715728))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 4407755)) (leaf 822024830477183337389646970892)) (.fork (leaf 137997233119323) (leaf 4260217))) (.fork (.fork (leaf 141304224686273) (leaf 440690401997)) (.fork (leaf 66527500755017) (leaf 53332555735117)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 62129454243913)) (leaf 31339772813337)) (.fork (leaf 141303956250817) (leaf 95115071168557))) (.fork (.fork (leaf 67626206978075) (leaf 1158778375661147563935220793428)) (.fork (leaf 99509627953173) (leaf 62127843434573))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 120, 40] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1267728283010415679234809266304) (leaf 53332287348821)) (leaf 120407194820635)) (.fork (leaf 69826975162455) (leaf 139105066262651))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 841863304062557166928214392852)) (leaf 113811198828687)) (.fork (leaf 101716973494325) (leaf 4342045)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 4588033)) (leaf 132506789159081)) (.fork (leaf 4456905) (leaf 66528440148023))) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 43085619283)) (.fork (leaf 99517413531813) (leaf 4374837))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 117110136348821)) (leaf 55958169)) (.fork (leaf 57105189) (leaf 84122371432583))) (.fork (.fork (leaf 4374809) (leaf 4325717)) (.fork (leaf 56531679) (leaf 43891023967)))) (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 132507057823917)) (leaf 54680061)) (.fork (leaf 458543538941) (leaf 48933972287513))) (.fork (.fork (leaf 4243837) (leaf 4571545)) (.fork (leaf 40669405231) (leaf 1267728283084220674327277469824))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 43] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 22 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4243741)) (leaf 911196408632676376074215096368)) (.fork (leaf 453979579121) (leaf 140200551833775))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 4260113)) (leaf 141303956300009)) (.fork (leaf 53959077) (leaf 62129722662957)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 121510330736797)) (leaf 653)) (.fork (leaf 66526426865689) (leaf 4334095))) (.fork (.fork (leaf 43756789853) (leaf 18144022437911)) (.fork (leaf 54532587) (leaf 122609439695047))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 4342041)) (leaf 4260161)) (.fork (leaf 57662313) (leaf 4456873))) (.fork (.fork (.fork (leaf 4276583) (leaf 58384767)) (leaf 62128917192781)) (.fork (leaf 4342047) (leaf 29139004497941)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 4506057)) (leaf 871577492225609516479488393296)) (.fork (leaf 29138736029701) (leaf 472235418401))) (.fork (.fork (leaf 136901614280873) (leaf 68725987057741)) (.fork (leaf 4325759) (leaf 911196409186092210183895384112))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 2 (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 625)) (leaf 4587989)) (.fork (leaf 106115691372719) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 4292893) (leaf 4243805)) (leaf 35736342700049)) (.fork (leaf 4497955) (leaf 118210990497927)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 135804250415303)) (leaf 4596271)) (.fork (leaf 53823291506) (leaf 141304358985967))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 698225385127853240133640929290)) (.fork (leaf 4309361) (leaf 26))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 46734412161093)) (leaf 4473241)) (.fork (leaf 44) (leaf 4243757))) (.fork (.fork (leaf 4309357) (leaf 827006209390692394298373619726)) (.fork (leaf 455456154355) (leaf 4374811)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 437468783299)) (leaf 1138976170883411369896696709196)) (.fork (leaf 4260169) (leaf 128108474425541))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 66528037642343)) (.fork (leaf 4587977) (leaf 4522453))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 4358445)) (leaf 45501833335)) (.fork (leaf 105014032031895) (leaf 66526963769431))) (.fork (.fork (.fork (leaf 53332690051105) (leaf 136904835899561)) (leaf 4506085)) (.fork (leaf 4210975) (leaf 62127843434569)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 106115557138605)) (leaf 30238650343447)) (.fork (leaf 44535523123217) (leaf 5014111))) (.fork (.fork (leaf 48453926946) (leaf 139103053717709)) (.fork (leaf 55401045) (leaf 47830836387863))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 827006209981051255601953849414)) (leaf 454248047345)) (.fork (leaf 464852542219) (leaf 62129856700463))) (.fork (.fork (leaf 110511187370119) (leaf 55827081)) (.fork (leaf 871577492225609516479488393248) (leaf 135805324288227)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 137997098901595)) (leaf 4473301)) (.fork (leaf 95117218521101) (leaf 4211027))) (.fork (.fork (leaf 53332690051161) (leaf 132505178579089)) (.fork (leaf 66528440279095) (leaf 56154801))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 4292973)) (leaf 1138976170883411369896697167948)) (.fork (leaf 132506789404841) (leaf 55530236715013))) (.fork (.fork (.fork (leaf 54696447) (leaf 4489665)) (leaf 4243739)) (.fork (leaf 4243835) (leaf 140202699579599)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 53762445)) (leaf 911196409186092209084383756336)) (.fork (leaf 53332555767837) (leaf 43354087511))) (.fork (.fork (leaf 112706183635021) (leaf 475322802985)) (.fork (leaf 5014110) (leaf 50064736314))))) (.fork (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 68727732084829)) (leaf 58383297)) (.fork (leaf 1079557465668652625655670014100) (leaf 24740957921293))) (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 56859399)) (.fork (leaf 51129237069845) (leaf 140204578824415)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 89619258433539)) (leaf 69826438291503)) (.fork (leaf 58399683) (leaf 112706183602245))) (.fork (.fork (leaf 54663675) (leaf 136903762043081)) (.fork (leaf 98) (leaf 438945358537))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(monoC true 23 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 127008827564131)) (leaf 105015105675311)) (.fork (leaf 92918464454791) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 127005338427527)) (leaf 4268551)) (.fork (leaf 583) (leaf 34638307647519)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 53332287234073)) (leaf 473443525411)) (.fork (leaf 4325729) (leaf 120406925860891))) (.fork (.fork (leaf 99513654485029) (leaf 452771472107)) (.fork (leaf 940910596906454227163330347068) (leaf 708149458509379421723259224078))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 4571575)) (leaf 1158785629363639204299945443412)) (.fork (leaf 4530727) (leaf 4391245))) (.fork (.fork (leaf 55450203) (leaf 141304358985919)) (.fork (leaf 4432411) (leaf 137997233135739)))) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 47380054034)) (leaf 473980461859)) (.fork (leaf 1158785629363652716749034520660) (leaf 1134023806189564056888371396682))) (.fork (.fork (leaf 44535523156041) (leaf 4473289)) (.fork (leaf 457066963705) (leaf 66526963769429))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(incC true 28 56 7 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 822053844696854088489839919116)) (leaf 53332690018385)) (.fork (leaf 100617059377319) (leaf 91818415939715))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 62129722695761)) (leaf 1064700371882249584611865968782)) (.fork (leaf 4555177) (leaf 43433863553039)))) (.fork (.fork (.fork (.fork (leaf 772530199529286403885239697432) (leaf 66528037642313)) (leaf 452368769771)) (.fork (leaf 128106594902153) (leaf 54628696190))) (.fork (.fork (leaf 4506083) (leaf 4342113)) (.fork (leaf 812149115899509316028228730888) (leaf 4358523))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 1049843277800703140339202981928)) (leaf 114912858317001)) (.fork (leaf 4522451) (leaf 51272843340))) (.fork (.fork (leaf 106115691307167) (leaf 1168690358751333830316596461656)) (.fork (leaf 68727329169461) (leaf 931005867666333557035696324664)))) (.fork (.fork (.fork (.fork (leaf 59929625468997) (leaf 4571567)) (leaf 4358451)) (.fork (leaf 132505178595533) (leaf 69825498701903))) (.fork (.fork (leaf 120407060602907) (leaf 66528306044981)) (.fork (leaf 54876693) (leaf 118209782145159))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 40] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20, 12, 60, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 54] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 4555237)) (leaf 53331750412361)) (.fork (leaf 812149115309177476872504115208) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 33538661785629)) (leaf 41877512257)) (.fork (leaf 46734143692805) (leaf 96210421899279)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 53331750412305)) (leaf 4456953)) (.fork (leaf 96214716899371) (leaf 62127843418185))) (.fork (.fork (leaf 58384741) (leaf 4227441)) (.fork (leaf 767577834835439090877182820374) (leaf 451026428647))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 4563499)) (leaf 53330676293649)) (.fork (leaf 990414902064898750246514917392) (leaf 4342033))) (.fork (.fork (leaf 4407727) (leaf 85221614641283)) (.fork (leaf 1059748007188411278803332268172) (leaf 92919001391241)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 1158785629363652716749034913876)) (leaf 53332690051153)) (.fork (leaf 4407711) (leaf 4243797))) (.fork (.fork (leaf 921101138278652443468940214356) (leaf 141304224768245)) (.fork (leaf 68725718556749) (leaf 1143928535577249675704961974350))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 58219437)) (leaf 136904835801289)) (.fork (leaf 4587981) (leaf 95110776053773))) (.fork (.fork (.fork (leaf 4489723) (leaf 140204577906811)) (leaf 5218911)) (.fork (leaf 4506001) (leaf 68725987057749)))) (.fork (.fork (.fork (.fork (leaf 1168690358751333830315790762072) (leaf 53332555702301)) (leaf 85218258313243)) (.fork (leaf 4374813) (leaf 4538829))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 55777923)) (.fork (leaf 53331750395977) (leaf 40266702889))))) (.fork (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 4243781)) (leaf 136905372803301)) (.fork (leaf 4571549) (leaf 767577834835439091427274178582))) (.fork (.fork (leaf 96214717030447) (leaf 172)) (.fork (leaf 86322065793051) (leaf 101717107974297)))) (.fork (.fork (.fork (.fork (leaf 673) (leaf 4309321)) (leaf 792339655980340863884071403552)) (.fork (leaf 132506789388457) (leaf 131404458745903))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 4276553)) (.fork (leaf 53332690001951) (leaf 67626072694811))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100, 124, 76, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 4211019)) (leaf 57088803)) (.fork (leaf 623) (leaf 54483429))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 931005867666333557036501762104)) (leaf 4407803)) (.fork (leaf 473577759523) (leaf 4292961)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 4260209)) (leaf 53942691)) (.fork (leaf 68727060930605) (leaf 57252663))) (.fork (.fork (leaf 53926305) (leaf 130307497681093)) (.fork (leaf 4227449) (leaf 762606125262424593148619816980))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 457335431929)) (leaf 58384685)) (.fork (leaf 68725718556701) (leaf 1138976170883411369896294056012))) (.fork (.fork (leaf 56630687899719) (leaf 476799378221)) (.fork (leaf 57039645) (leaf 127008962797667)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 464584073995)) (leaf 1143928535577245169356555534414)) (.fork (leaf 58384693) (leaf 38521659407))) (.fork (.fork (leaf 44964896879) (leaf 99513654485043)) (.fork (leaf 54494462076) (leaf 57072417))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(monoC true 24 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 92919001325703)) (leaf 693292364427837485998026178568)) (.fork (leaf 4489679) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 4243787) (leaf 138003542139035)) (leaf 822053845287149898848545570828)) (.fork (leaf 58384761) (leaf 1005271996146404661023355322390)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 693292363247137775041065943048)) (leaf 4555235)) (.fork (leaf 641) (leaf 4358527))) (.fork (.fork (leaf 49796268086) (leaf 1010224360840251973481186525208)) (.fork (leaf 66526426767385) (leaf 139105067032699))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 55040553)) (leaf 140200686117039)) (.fork (leaf 140204578660475) (leaf 4260119))) (.fork (.fork (leaf 56367819) (leaf 472369652513)) (.fork (leaf 35737953558581) (leaf 673482904471784551806394269704)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 4292941)) (leaf 470758843163)) (.fork (leaf 53331750035473) (leaf 452637237995))) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 42414448713)) (.fork (leaf 464718308107) (leaf 53286355050))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 91, 107, 11] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 8 (by decide)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 4342039)) (leaf 443509318355)) (.fork (leaf 128107132035269) (leaf 55990941))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 106115288703129)) (leaf 55433817)) (.fork (leaf 56908557) (leaf 846815668756404478836625522758)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 69823216607263)) (leaf 990414901474535384244131266576)) (.fork (leaf 58022805) (leaf 54319569))) (.fork (.fork (leaf 450892194535) (leaf 53002939)) (.fork (leaf 4522421) (leaf 881482221023039860632889884708))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 861672762837914890463374573596)) (leaf 4210999)) (.fork (leaf 64328477483107) (leaf 139104127590573))) (.fork (.fork (leaf 822053845287203943693542834244) (leaf 43488321625)) (.fork (leaf 35738356211759) (leaf 4260151)))) (.fork (.fork (.fork (.fork (leaf 57731273482311) (leaf 58384705)) (leaf 455590388467)) (.fork (leaf 437334549187) (leaf 58384719))) (.fork (.fork (leaf 53565813) (leaf 58384695)) (.fork (leaf 57645927) (leaf 35738356146207))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 116] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(monoC true 23 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38, 62, 14, 110] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(endC h 38 true (by decide))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(endC h 26 true (by decide))⟩,⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 673482905652448238364382052364)) (leaf 53332555767885)) (.fork (leaf 647) (leaf 4424081))) (.fork (.fork (.fork (leaf 4358521) (leaf 4407779)) (leaf 812149115899509319876720771140)) (.fork (leaf 55530505150469) (leaf 4555249)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 69827109511223)) (leaf 53332287332425)) (.fork (leaf 99509359501333) (leaf 440556167885))) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 693292364427729395758477246472)) (.fork (leaf 54303183) (leaf 85222151577731))))) (.fork (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 125908377215173)) (leaf 96214716899343)) (.fork (leaf 4456839) (leaf 69825364353055))) (.fork (.fork (leaf 476933612333) (leaf 990414902064898750246649135120)) (.fork (leaf 69826572574767) (leaf 132506789388489)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 1129071441495734758279226654792)) (leaf 463241732871)) (.fork (leaf 53332287348809) (leaf 467671458581))) (.fork (.fork (leaf 58384665) (leaf 18143888236557)) (.fork (leaf 124808194449539) (leaf 4243829))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩,⟨⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 141303956299993)) (leaf 56171187)) (.fork (leaf 4358513) (leaf 478410187567))) (.fork (.fork (.fork (leaf 455724622579) (leaf 53332287348761)) (leaf 4211047)) (.fork (leaf 4522457) (leaf 54155709)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 812149115899509319876720754696)) (leaf 4596271)) (.fork (leaf 69823216672815) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 4538779) (leaf 5021748)) (.fork (leaf 1119166712108040132263515553860) (leaf 51132727140421))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 4374841)) (leaf 51944013910)) (.fork (leaf 140203907735727) (leaf 4276531))) (.fork (.fork (leaf 42145980485) (leaf 44535120453701)) (.fork (leaf 458812007165) (leaf 95118829920301)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 125909316690019)) (leaf 4440493)) (.fork (leaf 52212482138) (leaf 47782756376))) (.fork (.fork (leaf 69827243728991) (leaf 47245819920)) (.fork (leaf 53778831) (leaf 114912455614661))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 27 0 5 (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129454243881) (leaf 4292891)) (leaf 35737953542169)) (.fork (leaf 4391295) (leaf 4456897))) (.fork (.fork (.fork (leaf 4227393) (leaf 56924943)) (leaf 141304224751809)) (.fork (leaf 140204713140347) (leaf 42951385169)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 66524279119897)) (leaf 91819355463811)) (.fork (leaf 4588017) (leaf 55810695))) (.fork (.fork (leaf 134702591025205) (leaf 96217938927759)) (.fork (leaf 139100905971885) (leaf 124807791796355))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 72018481422339)) (leaf 62128917192777)) (.fork (leaf 50601672770) (leaf 4440469))) (.fork (.fork (leaf 4587983) (leaf 114912858317003)) (.fork (leaf 1267728283084202655529647472768) (leaf 127004935774343)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 99517815234611)) (leaf 4227357)) (.fork (leaf 4473335) (leaf 53328528793617))) (.fork (.fork (leaf 4374801) (leaf 470356140827)) (.fork (leaf 48934106603603) (leaf 1084509830141125496230477217846))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(incC true 26 52 6 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 454113813233)) (leaf 58006419)) (.fork (leaf 461496689413) (leaf 112711552966797))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 53975463)) (leaf 110510650499207)) (.fork (leaf 935920755438411884356153589818) (leaf 945862961526514563876414799934)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 4268551)) (leaf 250)) (.fork (leaf 693292364427837485998026178580) (leaf 125906229502117))) (.fork (.fork (leaf 4571561) (leaf 66526963769417)) (.fork (leaf 4571527) (leaf 1049828770395719859609753681960))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 4522395)) (leaf 4342043)) (.fork (leaf 1049843277800734667185862017064) (leaf 58384657))) (.fork (.fork (leaf 119311441764505) (leaf 122609573945543)) (.fork (leaf 52883652708) (leaf 141303419314385)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 118207768879239)) (leaf 53582199)) (.fork (leaf 76425118900227) (leaf 124808731320451))) (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 48932092846103)) (.fork (leaf 4497955) (leaf 57990033))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(incC true 15 31 6 (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [116, 128, 104] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 28, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 96211495673871)) (leaf 45631544647683)) (.fork (leaf 827006209980988204657079271438) (leaf 64327672045637))) (.fork (.fork (.fork (leaf 4325757) (leaf 4555257)) (leaf 54335955)) (.fork (leaf 4276533) (leaf 4309323)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 99509896421429)) (leaf 56138415)) (.fork (leaf 120406926319643) (leaf 827006209981051255601953849358))) (.fork (.fork (leaf 57729796874309) (leaf 53746059)) (.fork (leaf 58186665) (leaf 109411541508227))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 4440501)) (leaf 101717107974313)) (.fork (leaf 4374789) (leaf 53188935))) (.fork (.fork (leaf 128108608430249) (leaf 742796666782183246296282071052)) (.fork (leaf 4309265) (leaf 95118293082253)))) (.fork (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 87421711769627)) (leaf 132505178595473)) (.fork (leaf 655) (leaf 141304358969585))) (.fork (.fork (leaf 51407077454) (leaf 56498907)) (.fork (leaf 965653078595662189055595044870) (leaf 4374835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [46, 34, 58] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 52] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(monoC true 30 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11d450a4b6990b60cd25b3c8b50e3224e25b2c48f09512d8e15e8b618e3207325afc32300212d764a0832312652d6e45984de94e729c42438417139a064a5accb590fb2061c5394b59939a064a53dc52914f52d5e1e382a314b62d5614b835896a72d343554b51845a0a5c1ac83d709ce1f9a5a7c41f0a8e0f1a5a6c90d0c1d296e52d817694bb297404b4b4b8f0229ca538c0ad14e129be3f98a6e969316b41464b478e12104a5a2c0fb0fa92d0e26281c696830d540114b3f85fe1df259ec48303052cee4268556967308dc3594b37879a02a259ac8ad0b792cce153872e966310b408a4b2f86ca00c2596c8e10bcd2cae16a8754965311540a74b279046146a592c2070cf12c8e1cc80709643038c3dd4b1f924a189258ec30b0f092c6e42c8568963309243634b178912299258ac18914c92c4e42a8a64962315945324b0f84822992586c6c114c92c2e302850c961318141c74b0794ca0ebc2bd4b0594ca02342bd4a17942e2992581c4c114c92c060e18a6495ff0d445324afd922e299257dc61914c92be63bd8a6495ef11fc5324af583022992579c27314c92bc653286e914cd2bbe53280df14cd2bb653281af14cd2bae532833d14cd2ba6532801314cd2b9e532862314cd2b96532830914cd2b8e532869f0af52b8653283bd0af52b7e302806c95bb21f45324adb8b12299256cc27114c92b5e302891c95ab19245334ad386d6299a568c03314cd2b3e4728a66959b17ac5334acb85b2299a564ca67004a098a4c5c98b14cd2b1e533861d04c52b164578a6695871cc45334ac1885e299a55fc7f114cd2af626e8a6695770d9c5334ab994ca189c5334ab794ca0c345334ab58f0e299a559ca67091a2992558ca6703162992557ca670d922992556ca6507ba299a555ca6701722992554ca67117e2992553ca670b8e2992552ca67056e2992551ca6711de2992550ca670472098a54fca670d72098a54eca6704aa299254dc3e914cd2a660608a66952f23245334a958586299a549c74314cd2a4630281ba951f22b42de80ca951b299453385ad07ba123414686bd0c152a2e2dd847d097e1a4410f87d3028a1de440083cb00cd2a26394826e950f0044542c32308c5297e52f84cb05452a06533898b14d12a0e3f385cd092229fc27383d71506297c5148a77059e0f9c15183170996090c08c815915012a0e14b835905452a062ce8a7894ff28a42948a7a94fb14a45158a7b8dee29e64ca835e94ef296c48689b9136e08b40bb860f14c129d642c856904b529ce2df8a7183ae29be4a489471392272c22088cb0b2e0b5c33f4a6d852e0d641eb4a6b8aea258412c4a69841a0142532c88114c9299e2c78a658d260eca531c3c7136a1aaa530c3c714861aaa52fc89d14bb20ec52dc90d05e529663b9849e94af05e424f4a558a96127a529c6a3093d29461e0849e949f00b424f4a4d91b2127a525c5db093d29260fd849e948f127c133819c948b127c3d3819c9487127c197819c948313d42bd4a3f83d215ea51ec6570af528ee1bc857a9473011c2bd4a3791fa15ea51ac1d10db128ce3a986d89463161c36c4a2f8dc61b62516c6350db128ae36c80c507e528a636c88cf07e5289e36c874707e5289624f81b1019d288e24f8341019d288624f8017019d287e24f8927019d287636c86df0651286e36c83f70651286636c87af0651285e449857a942b0d6c2bd4a138af600ac1314a118af617641314a0f8af61d3c1314a0d8af607e41314a0b8af619841314a098652025436c4a078426033a502c3e5019d280e06788c50f45280606782bf0f4527fe067843d0f4527f606781eb0f4527ee067837b0f4527e606780490f4527de06788ff0f4527d606786e5065127ce06783f9065127c606780db065127be06787b7065127b630f857a93d70c042bd49e98efe15ea4f3c329090a033a4f2c32910a2033a4f1c3290ab6033a4f0c0e50651277e3df832893bb12bc19449db80320ca24ecc9290651275e315832893ab0c4419449d38f120ca24e8c329024200024e7c329008600024e6c32911e600024e5c3290bea00024e4c32905be00024e3c425033927160e7819c938701840ce49c190e606724dfc19d1276127a4dec19d0c7a127a4ddc31f033926e60ce825d093d26de0ce88d3093d26d60ce874b093d26ce1d482629363021413149af8b4a098a4d6c28704c526ae3818262935301941f949a790f20fca4d2c0d707e5268e3d883f2934312941f9499f83220fca4cec25707e5266e36683f293330fcc40586d8932f0fcc27c86d8932b0fcc1d886d89327067408d87a2932306743fd87a2931f067427487a2931b06740ee87a29317246c131498984c6017c2bd49878afe098a4c2c26304d215ea4c1c2630dba15ea4c0c2630c7615ea4bfc263019215ea4bec56d0f4525ee1f087a292f323043d1497786e61e8a4bac8f50f4525ce2fb87a292e31e8c34580ce92df1e8c04180ce92db1e8c44680ce92d7168c3d149698f4612ec06749678f46006c06749658f46244406749638f460be406749618f4611e4067495f8f4610fc000495d8f4604ac000495b8f462024000495984c60b4c2bd4957829a098a4aac82104c5254e28c826292a30814131494f8ce6098a4a6c39504c5252e00084cd0651252600083890651251e000805b06512516000886f0651) (q (ReplayFast.packedGroup 6 0x32642944b9d973a1eca650c31707cd2e963d98ba514e5325664a85ef0fcd32564448c94993f17fc64ec08b193712fc544c47d18cf16ec649cc930726319a53fc14b192f325c53f8b51151132665a882ce992f287453f4c95868e15cc09485ff011612fc23e85bb19221ecc5ce83630725324e1b189cf04dd32464e7826e991f2c8c1478824991b2b3c141846c99172cc42634c898e1a1514631cb2115c22c6c6318798990b2d1458d8571012200dc642857697a72c6c00887f90aee0a0401b4b4d8b160c725a8c9b9136e2d4263bc949128e180414c821512d529c6538825894fb2c7c10e4a6b958e03f40f84b4b969211b44d1860a9713273c13784d70ce22c7c4e68193104e2e22539c9cd032627fc4fe841714e62d2c5354a7986ee100a622cac706ee1bc40f88c45074528ae4e8826f1456043c4db89b90d5e29e453e8c770d562d345e94a7994f2185a5acc0dd16b1321e5a48ab3155a241a4facb350f5227d2642cbb30359320e4b681e098bb237462e4c818d1e2bac4484c7f932626344d7849508b931f6471852098f7227c331898698f32c8c28e4c77989629f263ac741120131ce34887d294bb29741514a7b884e2ab42db4c619642318253fc529080e0c5c05f81ed02ce0a2400f85530fda1ca4357826f0c2e29fc53cc40f092214e42e6837c96a32d446258b52945727445158a7904de0c5c08786af0c2e103c29c837d0b9a0f9c24882cf143a29ea638c68306fd298626b820294ef107c4c68991136e26e453b8a610b66098404f8acf03412eae5d5853e98df2cb447b89d909e131b64d680e898d7285c593879496ab29dc5aa82a294c7015c557876a94b7291c522822d14b62d345314c69963604443778766974b03745d24c67973a1eca632c4350675318e5af879e98c31d6c5bc4c5f809e1e442954a6993162c9c5618a6898b32c9c5638c5898bb1a6c2014c5b8e42160c0854c598f822b0427d4c57903e1b8262ac22d0b65314e0bf876f10d5314650b812d0f29313e15c89371459313658e8726950705b444c4bb9964e285c3ca4a89859e2ef40f681670512007c2a987ed15121abc5418bb89897290c536c3c714da0a8a624c94713c5311e1bf8c458d060b12621c34b05b530860b58c209883105c5a58574987f2a144994c3d803a161447b4c3b82d6308449983df128215145bc4c398a020992602c17f180928763f384e7143a0f5a61bc6af021d30d61a580a4943b291c50e4c3395b620042d34a1d943a26d435582a3169a30c61ac822d052d30be569893c985b107c1df85470ee2298a615cb2f03cd30a634880f6984f093c2954c25853200244dd4c238f8e1242610ca17164e1e525bec05516f9307e5fd83d709ce1f9a60ecb370659306e2c28b9694f328ac5cf8a7898332cdc49e4c17924202ca60ac48f0349304e22986e098232d146084b7d95c215c425e8b7d006d30462f187c2981f2d1c34e4c0d8a721c140ff4bc397861f9a605c7b30dce1262604c09f078e296c2d94b97961e18545cb4c078cea2bca5bdcb7b0771301615080449807134c19180ae980329f42484bff883e1aac5fec771077d2fee239822d052e0d641514bed880e2fb42944be996a214a420383170b9a0f9c24882cf0f8e2fa43434bf98866284c08b4b9d89562e725acc19716b1297e52f8566977b2ef41294b9f973e16725becb7d04bd29862398a6097c72f8c3ef4bf7917224841514beb97d623da5fac26f09ae19c25f9c32309a52fc63b28bef886a000a5f6c2a30fce0d645e14beb87c62e644354be9948a0f1c15187e70a8e193420f892111712f9e3bc83ca97cb11943824be38d562f863b886a097bf02f45eec13106552f6e59a89f497b30ff429d81d497af0c8c2e54bd5883e29861df85470ee229825cbcae3172d278e5978654979321dc5e44ad793c62b5a5a8cb5105452f4e5a882a297a31b0c3924bcf852218825e6c14500ce119411a840f0c2d287650e82a2979711942074bc995c62c5c3bb8b96976b185c5da4b89971229bc5bc86ce978f092c4614bc58c9a1a1a5e1c3d709cd2e065c0886696f32b845bc4bc196c2190a4e2c1e5166227144d38852977f0d2c1424a679646299a532c8c71201299e1cd867b14ce04745324bbd925e09f45cfc159173e297c1214bbb8c2e1aba5d6cbad0a7d2ee630b837d176f14e42074bb5846a019a52ec35914ba027a5d9c85b0e6d2ec624785fc975f236c57885dc975b014c3d981330dce12641f54bab87d604cc0294ba98696056a50eca45078e29b63f38a5b14da139a4fac9f5143a288c0d14ba781de21825d2c86717471a5c06384fd12092e8637b8490973f04643f34b9780d623dc5cb866c973b15e45acc8d103e6181c1db8b5897370514033883507961f4c3bc4b99891e067a5cbc71905792dae5938a1703921f844998ad716d52e5601b8a1303292dd64f58b7497272b840cc4b9184462e3e3d981a70dce1e6a5c6c9bd0715275e24e89d704bd2e2e0b4897904412e264598487082e2e1e34b87b3120a037427e8867018d2e164e484409707137c35b8258970303743d94b7f8e1a082c2a289eb15c60bec2e98b7303312d7e5af894096e70cac5b9819496fb2dc43fc4b7b86960c925bccaff0f3d2dde2a2879e96eb174c0ca4b7390b606b25b8c32312812dbe38c88b496db0d2c1dc4b6b8f2a) (ReplayFast.packedGroup 6 0x29fe3d981a714fe162c31c4b598f662d640d34b4d8f6629fc5a64bcf83262f3c2ba4c419882064a541ca83032529860c98291060530de0c98417090d325612c86cf0aba10c2537c2590d9e1adc5374be185460f1c04f86ab17c23254082848a992b1ce464a4c178546305c3924c3198620a8a650c2a3060e0ac25cfc35f059e2e7c6504ba197420d7a5d3cba706bd3276167844f193a231c0254a89859e101c6504a6594ca0b3a64fcc9f05820b3a5f2c14503fe2fb45f24c9b9936087c0a24bcb828a2fb45e54a5b94b616a40ff4c2983fe30a45444c9984de19ac64c834f186d328e13780671946211c0874b9d84de1b845308b9c977709bc5dd810e9c57009c2ba4e29878e027c2a3871497c72f8c1e34bfd813e1aac5fe871498ab315404f4bbd977a13dc2274e278cb2113a655c66b00ce32646554e258cd6019c64989150795388e33589150141319e63382fd0cd52f9e0338be71925297e3f3872514be139a5e2cbc50fcd325e3f3803b00f5304e64b8c12930f1a0c284898695231a0c2048a909c431a0c39f4e1f8d060e4270ec6830745386e34180349c331a0c47d4d038a02050c6814ab58a020cfc55a4e178a0203c45484e158a0207d2709c50111d9384628085fa9c1f14040344e0d8a0208c2516c131094e28b2603c131180d285609884211429382e09885c49c1304c449f4e0782622422702c435035628b2701c4350f19380621a83d09bff0c8c19c8a2c95e70c8c0378af29a0f0c8c2ca8d069bfb0c8c1774dfb8186213c6984df981861ef455a496b81861d8c4b54c8381860aec6414df7818609fc5484df5818623326f9c0c302f937c606181ee99b322543538cd8937722543d589ba9bdf22544098986971b22542268b8c9bdb22541074deb912a04da6f4c8950ba1379e251839f1a0d3796251884a9bc7128c4754a498696141c5244d2d86960b6c6964de186961bb46834ddf869611c26eec34b0369376e1a581849bb30d2c0694dd7869621726eac34b0791374e2da829d19b137462da850f1a0533762da831319b9373e2da821512d537362da88a09b9716d41824dc98b6a201a6e3c5b50b7137162da838c9b8716d43694dc18b6a115a6dfc5b5097136f62858333137536ee2858015156936e6285853312d536de28581fd171936d62858803190536ce28587c9152136c628589229b5f142c36d4dad8a1617b26d5c50b024d36a6285887a9b4f1b3c1e7843098fb1b3c4598a6e970b232c2e78c7d1709369638c88111491368e38c800f1459368638c887f15e5367e38c84cf1429281638c82511409367638c87589b371c641fa4d998e3206326cbc7190bc136561178cd89b27026466c4d91914a33626c7c3c319b136364a18cd89b171d445c64d89902a2e326c3c13f171936163328b8c9b0719145c64d8181aa26ea6bfc2cd1a0535f61638ab49af7111c4c34d79868633726bbc123190535d621c8c829ae71cf46414d7189de320a6b7c505190535b6417896a9ad705844b54d6988be25aa6b3c6f91521359625a8a909ac701645484d61827629226afc2c9149135762248a489ab71ed45164d59872e2bca6abc7e1142935564748d2c9aa700e46964d51831e28126a7c85f1409353603a8d069a9709dc6834d49837221826a3c77901412f4e5a28bd296fb2c845be4b9589fe2c6c5a2857101222e5261ecb2d187932e65678cb898372cb44cb8a3f1835316e58f8c5a991b2d246464b8b96362e2a636cb4518d930ce58f8c32985f2cdc6174d4596721c5a6a1cb370009350659d80ba96632cc420c4d3f96621c4269ecb310fb534ee58f88a69a732c6c24b4d379636219269acb1b0aed34ce58d87989a632adc0554d2f967614b2696c96f0ec134ae58d87669a532c8c3f74d2796461362692cb1f0e41348e5a4846c9a432cdc2254d1f960a06da68ecb490da9346e59b813c9a332cdc1654d17963e0eb268acb1f0111344e59c87cc9a232cb41ba4d0f965a078a686cb2d0089342e58f85a69a132cb42784d0792960ffa682cb49120d340e4cc86689413282405a4d019646054267fcb3b0ad533f658f810a99f72c7c14f4cf9966e068267bcb490c1533d6596808699e72cb41d54cf1965a223a677cb2d043533b659883d499d72d140744ce9968a12ca673cb1b04413396596853699c72d143784ce1932e1e5a66fcb1b106d33764b7878a99b72c6c0b44cd9937e1c7a66bcb330f393356598856299a72cc44294cd1966208fa667cb310d7d3336571806a99972cb43284cc9968a00da621cb1b032932de5638cb6984325bc2288afd076a05ac610876118860c62535cb2714d5320e4c58c8294ef2cdc53b4c51964e3142608c2e118212de65908b7895032c9c5404baf966e2eba663cb1f19012b7e4f78ade95232a7c5484b8d95922e32531cb4914c529ee58f8a7a998b2cdc3d28ab30941330e5a287c299832bf46104cbf966e26344c8831b1536128265ec145106a1f4a65dc4350a8132e659b8863081a24f265bcb2700a132d6591872c9967174c4f58a7499632c8c2144c91974a19c426b8c9096ef2b84590820b16ed32be4998cad86461ac2655c34f046932a63eb8c58994f113c3e986590d21329659880fe970b165c4a38b8495071b443a483831505328e00f8c998512296e0b38bed83da2ef65de80bf062e2fb414b8a5b080e))) (q (ReplayFast.packedGroup 6 0x240c6f48f5b1b693d7659d8bae9eb72ab472a4f599582393a7abc2750ca6028c6674f5597e22de2754c9b31d513d4e618815d00fe3c6a7a8c22318d53d3e61885a10a5e3c6a7a6c6eb16a53d2e5428e8a9e932da47314f478e56337a7a1c5c313663d0a7a2c27519d93d0e5658d829e83393c79fc83f1a553cf64a8822919cd3cee0888d2a9e7302dc4d68d829e6f2ccc5fc4b6796ce310a79acacb1a453cce03f815d05ba3022798c29b130d3cbe0978de90b56246430d858d0b863092796cac11ca93cae21b8c189e532a4c78a4bdf97be332a657ccaf1a4d3c9e54a89551e013c960e08ef89807300c5d74f238ca633aa790ca45148e30b278fc3db15a6360a788c8d7148e29147884f1d948e29146188f1b936a2d5a78ccbcf12c23b1a604cc0918aa26d64da8b529e2f247c64a8da712c238aa78ac9571e2722ec6b74f119ca6235c07e8e5516a62abc5568b4f016e35bc4c28d829e1f1f5c7294f0d96a62d3a5b1cb631a1d3c2e5ee86ba9e132a547804f0794c2302c5d54f0584ea194c6764f038222337a780c4951ac539c65518e709d4b399c49c8d32945328a47524eff932a2e8277ecd3b1df738343a24ef98456390a4bbca3f00c638ca625cc4b0a512d465a885289d5f25dc7574ef78b5e34ca77ac96512d22f3c5384ef386ae3942778cc1318153bbe4ff8a4894132a8c191824514113bb650a81ac9dd7273461b8c4118fa27dc4428a709dd317344ca8b9f174228742944ee7855a2d4a772c57119913b8e10588271b4e2e12770cbe718e61734532837d19222edc5da4b9b979e29c25e6cc37188227dc5384bed97da06a43198bcc9927324c006849517352a2e5458c92937728cc09c8e3f9146397276ec5e502ea209c57f8ed905d23b7276fcbf5173a273476f8b8117453b7e61b894d1dbe3a3c4a68a9f158e0e8454b8e3f0cb6240c6f48db51ca603f40838def138626ea71fca970742253454f8ac71a56339c41f871b1ca60b142218a91130e36d44cf89c30c1a38fa76fca7113ee310420087d70222394c1628c711a553b765bc8ae5064a3b6e61a8cb49db3151457f88271c922fc453e4e9194c23a4276bce0d19fa2ad41908ed09dab3b245bc4ed398e630a40868be69da30d3472c4ead95a63ab2767ccbd17cd3b362c683529d972b0467e4ec99bc20c92763ca6117053b164d78d7a9d872edc6a38e231d823ac465e4ec1976e351c711800d19793afe7158b829d6f298475b4ebd9602275a75dcc41186e25845384eb794de3adc63e4eb996022dda75bc961179d327e63a8c9f18e6351c6484e658fca399275ac8f90bc6338a759c8d71366170c22d8d83155e3952758c9551536358a757c957074930b62398c2c9d5b350c61783ef16693aae5c08ba29d4b2f147524ea991ae11cc6fa8b4f18aa2b2c6c54ea7932a2e82752c995174d3a8e3918d129d4337b41b64e9f978a3a765ea8bf69d37388c62ec8f918b93a664e68a6112d225947484e979b4e32544fb8e2a9d2b264c4c68e7f1c453a4e4c6898f09853a4663e8a6f13ee2f3a747c9691d1e25944fb8a71139a30da747c9cd18813a364e78bf49d172b6468549f1939e27346d149ef92ca29c44b489cf139a2eec5e7851717593a0e4b48c7d179e273c5d58bbb1d052796742896912ca25c43218b7117de00443b28d3514ea27944f485af1c56281453789ef13e229f2744c9b9136e31546048a4316a5311e6238bce970b272c5c24e879c5629ba742cb4d0e1e2a0c5d58a2b94563a0e28b8c0a950f10542288d33150e29f2740cafb1c9139fe0ab8985105539f62cf83d314c539ee57d822b044639e67248b5d18d5311e53089f717052f564dc89b708e62f525f5cb2d15c22faa62cc52316363164623876696fb2d145be4b97965a265c5cb4c3b96422bec61d4bc9932e28dc5e44b7f96362c845bf4ce1958e2c9c1ab84fa98bb2d144d78c5c980b11645968c0495432a84280893519c139de55185010c9e17c273acaa301861ffc2f84e739546225427585f09a3f25b4251827b1a3d39c61a583d9141139be55185b5007e17c2736caa10a1618c46704e6b9546142c1b885f09cd31c643628a089ccf25b438c87c51a3d3996550819b19c1398e4b686f51a3d39864b680ed1a3d397e4b684051a3d320658f867d08a23202646cac5191931fe34d895518fd2dce5908b0113d62b8458d85e9088a1f445b9825e98a72b84590845918a531364f88c4c9cbb2d1c0b94e5b96561fa272ccb2901b1278e4c989e29857264c6154e57931a2cf442b495b963a256c3d64e55958e2c9c0284e53958e2c9c1c04e51958e2c9c0f84e4f958e2c9c27d4e4d96860d12725cb3f14421562724cae116421e7a5c9cb211725391e5708b2110d5275e5908ae113ad39165908ae104bd390e5908ae109392dd658d8b74965f2cf450f82089437286c5978a250d95257e50d8b2f144a093259acb3512be235256fca9d0e3219bc56f4e41953a207456f4b0b953a145456f4ad792b2072456b4a8f92be2a3a50ccb2914322c2a584cb2914322c22624c993189138fe4c4868302c61a3271ec989112a11843464e3b9312142c29a868c9c732624419868c9c6f262410c868c9c6b2ae428587f703b533364cb813110363332719c997086a144c6664e31932e0c8c1008ccc9c5f265c38c866d199938b64cb81491999) (q (ReplayFast.packedGroup 6 0x2aa455e8b290c660c6c59981bf0a9e0d3417684770d4a1c6c6bd8b8f172232f453d89891c6e220c58e8dd10c8e2d1c11d8de51a4d371e4a689b9136e26344c78d471b8e119c1118475142a2a3a6e3c94d152a222c65f8cbd17723f343174ef59dea398c5da894d131a263c4458a8e9b8b315c5638ac11b8a27f44ff8a7118162eac7638bcf1f26253462c4dc594ca25a44db8c0b1756311c7c98523129a301c67e8d3b10ea33846738d2b107e11dc352871b1eb21cac09782c508861d146e28dc71c3e2a444c38fe312b6396c4cf8e3b1dae24ac2c88dd099c3180432d8dc51bd233844ad4f418cbe235c7a04c07908615346f48c711e8130f622c8c3d180a27c25f0cafb02d631ac005854517de3f3a731c54502d62bec7e78b71126631aa50ac9ed13f2285c1d386fd197a2b744418a151cc2398c5f08a091622301a547c76d19ce07146e6cdf1011d32fe18d8cbf1a8337dc02e4ed39482355a4eacafb152a31cc2e6837d14ca27f44ff8a1f144629cc5388ba318162eac7638bcf1f263f944a684b1120601346d985451c1a2ca47e88b8f1722258c5b88cad17e63a047e789d51dc232d47d38ae715ca348465e4c47988e2d6a7f1c94d19ce0d346d94fc19f2229945c38a7292c724cc6354f058b623c127f2c94d022212c46954fdf929a3cea7d1cfa31fbe27347f24fd5910a2a4c4458eca9f93197c0fb8d6319ce0d3467e4fcf95f63f3a7f2cf8f17ea2e045d18c3716b63f947c989eb1f920ed45498965192215141058fd5173a2b044428963041615144f58445188600445b88b7715ee2d641ab8efd163a24c47e049639dc2222c76588431bd22a027f5c10718f53e764858f9c9fcb2fd47e48c911fca2adc5608abd173a2d641b0816b0a8a16641da895312ca29947f5836102d60ed44b28a651526254c4818db3165216646da8b3d13162a7c4b186011b9230ac0268e0d0cb637b46e28545128a25844b28b1f056602dc64d8fe308ee1cac38d8ed31bde2cb43b68633111638ec53d895b1672330c5a089d70c860c945cc8d9b16c230d43148bdb1a4e2ebc4078d409fc7013470686011b8a25147f1888b14f6256c6e68dc3151e30940a380e1047a35127f1cdcb0a8a3b4c44d8fe29fd734ac3958c291ea2002c499831917de32b46fe8d2d13ae349c15488b11466140c72e4fe59f9232444b28a651dbe15141da816b15f63f944ea8e789fc730943758fe29fd3244c4eb8f6d973238b27f3c65b1fc237a47d24fe58a8a16644a989651fca1cac7698fe715263db40264fe78eda339a7f2c5450b32254c549896312ca34ac3008903009a37246e58db51c1a30ac67e80b7014e222c0e98c251fc63b4a7b6ce0d1ed93f8e0928cce9fc32a4c4b08601009a37147068fd89fbf2fd44e68fde9f9f3f3c7404fcb9c923f3e1558e429fbf3f7c4fb8a71186e3a5c5d14fdf9f463aac7d98fdf1f9e1c3454a8f8f1d56151410589ed18c62bdc5ac83571f9631045c08ba29f9f2e741058eab0e1a3e3c4f68d3300222dc42a28e809fbf3e4c7ef8fcf173a253454a8f8f192212c479d8903009a36cc7068a951fa22d647c88a651ea218bc7e68c9b06363b8422c8fd11cf62d627efcc4117022e8a7eec20b15f632227edc54513d6111428f8c43002206b45b88fd717253f6667e8d3b10ea256a7ebc17f003a28b27eacafb18c53b4e7708ed308b23b247404fd38eda339a7e8cabd092634ea7e7c94d18b231045c08ba298b304443eb8c589f9b27b456e88831ccd3f067e08c9c9f971f042498efc9f8311143918c431a0e004277ecac11dfa393a77dcefb1d953e8e7d18fc91f863f044e68bf51f1e3aac7d989ed1f2e3e4a7e4c9cd1f793f1e2228a749f8b28fc2c28ccc9f872fd44e68fb19f6231f27e0cfa31f8227347de4fc197ea3b7c7c78c9115463aaa707c99f13860acc3068e591c1e38e27dfc94f0eda339a7dec96117ea3ea250ac9ed073a290450a8e629f77179465a4fb995363e9a7dbcafd044617946358c3f14f92a8e4f68ad915fa15147d5864316e22fbc7338933073a31446ae4e69954639a27dac10d044a3782755ceab1f313ece5ad8fb19d5630da7d7c8271f5b15145bc4fab904e2de27d4cb8718813e8618d8d629f472fd47d18b8117463e8461d8ede9f4f0c6c6d94f8d8e563e327d2cabb19c132d61788cb49877209c61d4f55904e11442a28f55198d3e8e5fa8f9517022e8c7d08f8f13d63e5a7d0cc7d139a30da7cfcbfb04c230645678a5c9f3b0a846f04f9b939a3a427ccca71139a30da7cbc67d15fe32227cacbf51f262d6c5c08ba3139a30da7c9c94917093e465c38e8e9f1f17341be8bb718ce388c6398c9114ca3a3c5d18bf517013a5e5fa8b809d0b3a1448f896912ca3a5a7c6c29319b53ac60068eb09f1730347c4c72b19b53e1e4d983db07493e161598d6e9f072b9465a4f819c2a348a7bfc75b1c893df64218ded19d53dee2e18acb1b6d3de670e8d869eef225c66e4f5195ea3d427bac9551af53dce0518677024a33b27b8cdcb0ca63d8463686eb18493dbe03e8cfc9edb222c67e4f6b952235d27b4c37719d53d9e6f6865a9ecb26344c982109ec72aac07e810718f6270c6124f618e56194c6674f5f8822186a792cba3156e2b0c55d8c551e4a2e3a6b8c9571caa394c5578aad01fa320c6b88c251b1726cc6c54f5b8cb6) (ReplayFast.packedGroup 6 0x3e3c7c98fa71f46351c63985cd06fa2edc71d89fd13fe2eec28b8bbf1f2625346058bab12e228945108a1f1b8a3e3c413854516f2190c1928b7117de2dbc5b689330eca3dc432f8c6b08161bec687865f129a17341be8b331f162e2c66d8ee1179e1cac5388c0d152e322c6b189df0636396a687cbf9194a2ca46068d631f1a2a6c6878bb49ee3351c413854516f22dc4499832516da25346058bab144a28842e6837d1ee231ac20586fb1f9225244a3897115a93f264818fc9194a303439582e719b53dc66398c751a92325c5228a47185a209c2a28b7917320f8c1928b6d0c8625344b88a25144217341be8f711dc23c2c6398c75148a291c6168bf7178a209c2a28b7917de1d943218b61129a288c50f85cd06fa240c0268fb91c2232f456d8e371fde2ca43198d21162e2e9a7f7c76d19e226946774f0b9a56339c7c68b1916660bb46068c3d182d3e9e62b8ed71f4e359441385451e162de27d3cf93129a29cc5d189710b9a0df4413854516f2190c5cc8bef07c61d947b88ee11f4e196c4818de91f723e9465e8b8f15b6179453e4fa79a563e9c41f84431ca53fb61068279173535166f688dd19853b5e20083a11735343e6198cbc9acb197c4a68fdf19ce2f3c5998a7117f22a5c5948d6295ab1bbc3408db8987b15c46524cdd963a237c66e83fb1c4d3dc66398c75148a291c6168bf7178a2dbc4a68949128e25c45128a1f0b9a0df47b88bf9187a2ca42c2826d16762e9c65e8ad5153636cc5488d65120615f47ef8c190566373a7e4c9ff13fa2ccc5c58a8e9f172ccc2358f8a995b29cc5d18b8f17223d447db893315ca32b47dd4a77944a288458c872b181a04346f3816f1a7d3dc64a6894712e231cc63a8d490b9a0df4599813508d6339c60686010cb637246f68c9718563dc460b4e398dde2a3e3408b9a9b8b27342e6837d176e371471d8bbb13fa27fc5474c3981ce01dc75f4ea39c5622145c14c3f9482367a6e3cac5167333f443a8d3a951f145c5d68eb69f4f25344a489471e763efc6dc4e3b9f46351c63985cd06fa2edc5dd8517177e37147e08f8f14ca0df45db8bbb0a2e302c5d58e991c760df45db8bbb0a2e302c5d58e99131a263c6a3894d1f4e2a3c1be8bb71776145c6058bab1d322bfc41385451c922fbc3b28e36951f2a3c22d8b3918ad3e9e1be8bb71776145c6058bab1d32351c5da8fa71b8e054c1be8bb717762cec61f845b18ad371e6e38c0b17563a640a98c3f1002172465e82e7131a263c6398c751a923a8c43684c29d47325c54d898d1322263c6508ea3159e33e46d784110985371e22d8c569f4f3e9c59d88010b9232f46e38a9b129a26dc4c68991153e2abc5548cf910e215f461c8c711522339c69581a90c1a1c6c71c8dee9b8f2bfc0a9894d176e31cc63a8d491b8e325c6398c751d3e2a6c53b894d131a26446508ea3159e33e42be8c711522339c0d4889b0c1a3f245d34fa7976e054c4a68fa70cbe371c6738d2b156e2ab4599872b1ac63034594810d1a1e0f8c5cc8d129f4f31cc63a8bd502a625344c9898f1a92325c57f85451c92190c5cc83e3187a2ccc09a846b1f4e339a71dcf9313d63e5a4cfc3571ca1396e65e8adb14f93f8e7518ca0997f2a6c65f4a1597de1d9468a4de595fe15147248f5517de27bc3b28e8a9ba30d346b14e37967631cc1be82f7096e389c65e88df1da72b6c68a4c3f976e2bf461f89ef13da3a2c7a582e5150a0e745b48c511ac13f266068c17147e2df2689c5451c913e9e60b8c0d0c02372c7b04c3f88a2330461f8cc69e972b647a58e609b8f2eec7a08c57167330ec55189ee94672eec28b4fdb97ae2fe45c9883118792efe5ad8f3712ca25846058a65175627fc5e74dc59f1e37142e6837d176e2eec7d18d4718e63f045df8fdb13d63f727edc15518ad2efe2e6837d176e2eec54a8fa31a8e31cc7e08bbf18ae2b047ed888b1d96210c6f48e549fb717341be8bb71f4637147c78fdb176937f651f80630c8d3a8e23989b9136e2ff45218e289e6f3cdc532896918162eac6234f3793fa2eb47634fdb8e1a3f6a5dfcf8f1b8a27ac57d820b19112fce2c28d0e980f15147e74dc58b9a0df45db8bbb0a2e2a544a28fa31a8e31cc7e08f8f1b8a25944b08953181629945d589ff143e28845118a25179e2d6c7c98599180e17341be8bb71776145c6e28c0b1f46351c639896514ca29cc4b08bab13fe2f3c5ad8f930a8a16645d18a47144a288c5108a1f12a62a544a28f8f15f62fcc57d8545152a3f3c321832516e22dbc5df896317222af479b854d19fa34ec59d8b1d10ea3a8c7134bf39dc2222c77a8cfd14f62af458e8b8f1722258c5b88cad17e637f44eb8cb51a4e2b9c5728a331bfe28bc4898d211cba32f459c8fa71b8d301e62b8ac11fce301c6958cfd1a7620fc3958b3b163a21d47ac8c0d1c4e0b144548d131e6e38040404dc78cce256a77ac54d18e23efa79bcc711522339c5948f369b8b17341be8bb71776145c54a8a9f128a3e8c6a38c731f8237142e6837d176e2eec28b8fa31a8e3e3c4ea896918162eac6238f9310520df45db8bbb0a2e302c5d58ef5129a3a3c5d189b715f62b845db8bbb0a2e2a5454f8d4713da15146e385451f9e2e645b8893313da25c45708a171f92119c23a8ed31abd3f2657d8c6a9b8f2ed46e3865f03ee3f246b18ce71a56)))) (q (q (ReplayFast.packedGroup 6 0x30b46058bab179e3adc10590270b9a0df45db8dc51776145c0738d4718e62994539820b17461c342a28e7b1d022e3c1928b71157a00447fd9018a04f315c65482c51ffa2ed46e28c7318ea35245328a45185a32a41628e1d204e1f043eb8c970a8a40145c98c1716e20fb4811502f8a8a405a816c9e91fb940ae74a8df70c9540a64d98deea00b26bc2a19005053633aa6f3c8df0e46379a80bcf651886403e0088b6516e22e4c0bf900e9ecb2ccc1f68c17135e3d9480b8f2c9ffb2a544aa8ffca04f325c5a084bd182e26bc47c8ce2a04b2c743c990249efb2cec4878c050e46389a7fdca9518e631d46a48c9712aa17347fd8b3318e60df41f68385182e30344d786531efa34ec59c8b1d204b389c3918de09ff73b8424a888b1522153467e4fb18a8a082c38689eb0ba62dfc5ba8fb10c6e2e4c1198c4ea03f3ffc80f8ffaa047004480c5021935e150c675501f97ea3aac4f48f96a03b37a46b4501b93d23e5a806cafb20193ec65b880111a031c346214ffb9f863fec5fa8f5ca0331c3469a4a7782ea2bdc7e54f5d81ce3d727fdca9517ea3e446e289551ffe3aac4f48e6b1dc212546d984431fce3f745ce4e6b97ea3aac54a8c911f2229946e289551292251c73589e91fb939ae5ce8ac715823f9c09782c508861d1454890071c1a2ca464d8cfd167639ac7e88dce9cd72b7454f894916b239ac57b81751b763f2c55c86431ff62d840398d1a9fcf32a45c38c409ebb31045c08ba29fff3ffc7ae8d4718e617341be8bb71776145c5df8f93202a2a5c6e289571fce08a424a8db312061a046734fe78d0217341be8bb7176a054c4b28d4718e629945128a231442287c54b8dc512ae151457f8b7918a60c943f18b6d1fce240c7c48ce71a5630345998b1920253d767de8ffea027043469f4fe7a00e36cc65e8b2910022eba80acc730b9a0df45db8bbb0a2e2efc7c98c0b17562a5c6e2895712da259475b8599202a37144b08c730b9a0df45db8bbb0a2e2efc7c98c0b175625b475b859912ca29946208545144a288c5108a1f1f822e8c54b894512ae11647f385450b9a0df45db8bbb0a2e302c5d58eb71b8a2bec4ea8c0718a62e4420586fb064a1f8c55e8b6d2026240c02690071b66383465e8b291eba33f2809cf89202630327f3cc5715823f9c6738d2b166620fc53b8b1d1df940567708f3d892a3cf470b804ca027043464549d595f63f3c5b889629ed72a5c4ab8f6b19ce240c6d986f31b693dae54b8957036624b47b54fff9ffe351c63985cd06fa2edc5dd8517177e3e4c4ea85cd06fa2edc4f789691776145c6058bab179e404c63e8ad91d1e2e8c6e28955202a08a424a90190eae240c66d8bd91d2a20fc3528ed911ce2c742f28e17171e2a945568d00a02b25a46a385cd06fa2edc5dd851718162eac5e789ef202631f46e29015176927567ff8d4718e617341be8bb71776145c6e28a6513fa29c46058bab179e27546a38c730b9a0df45db8bbb0a2e2efc7c98dc512aa31a46a385cd06fa3714481804d200e32f463985cd06fa2edc5dd8517177e38447c98dc51f623b8424a8229104e2bfc2e685451f562fbc3b28e3719e2269467749d59a8e31cc53289fd14e2145c6058bab179e3adc6a38c730a2e2efc7c989551f8231644ea8c56997f32fc65e5019892a264c4c689551b5a2f6441550179c360b1280ac153131a26444aa8bb7202a32f40068a9b152215f46628b3b1bc940560a988011bc9404e2e6837d1d3e26e44db8dc5202620a46e289551072339a809ca9512aa351c6398c751a922edc48190071b6632f45948495066e2b745da8ba7162e325c650801d17c601cc51e8c77999a16040848ff8a00330145cc89d6a0230fec41e81c49f63209c57f8c530eca30ca7ffc9cb1ffe3ec45fa8c911f2637146ae8b9d1f22299457f88270a8a39245f7876520123b84808849512aa196c4818de91b662ab48008c76a023400c6208b81174530161f18d0d180a403e00e8d5a98a72fbc62989d7003a3812806cc6b1bff002c4998bef18a6275c00e8dfea017196c6f48cb6a01340248018c4117022e8a804c903200e30cc64d500792aa003454d8db29f1304047c44d5d9d562bf456c8b0515c2209c2a28e7b1c92190c5f78e691ab2292c6ae5005958e255454f89af18f6110c7294c3f8c8630fc7fd500388023f7a800c7d70802393a7ffcbf51f653ec65fa8fb11fee3e4c7ff8ba317ea2e027ffcbf51f222a546e2895518823f942588c59120601345ce8db31c1a12547e88ee116b2116473d4ffd892a2a427fdcb711ac13fe668d8d210a622f6a7fbcbf51f652966228804f076a2bfc7cb854516ee282c1928ba91a5a29642954ff587da34d27f7c65f12ae3fba7f9ce5d1a4d3fc632f8a9712ae16646b18fef9ade1e3c6734f0b92a208a45c54fc9936635ea4facaf913e9343e57e8c5093b72ecc6644d398cfa2b6472f8e6718ca059469c89db14f927d62f28a7c9bb324e45b086371bb234844fa8d1a9f1f2bec4eb4dc5939a371457f8f8e9f4f30b43d0846f1f4d3dc661687a10c1a3e9e47c8cc29ec32ccc09a846b17a23d846064c5f8a7a317a7d1c9df1a2138ee2a28b790c862dbc5128a1f17f216144cc8da29f1f37147c78e3b13d63e5a71dce3b1f46351c63989fd13fe17341be8bb71776145c5df8c0b1756289450f8dc51f82) (q (ReplayFast.packedGroup 6 0x2fd46198ec2942319f457f8b7716e2004480c8b3317de1d945cc88bd06620c945b68f971422284c321870d148a2b844e58fc117ea351c63a8d490b9a0df45db8dc51cf639e473486fb19ae2bfc5bb8b710cfa39ec008901917de1d945cc88bd000e0f8c1928ddf0c86365c61983ed0ffa1f442e48cc71a16237c4ef8af11a2234745848a27181d335e5da8cd709fe0b746068e3715be12544aa886d04c20fc454d8f87086e32e42618c9719421bac7144adf997a2b6c6d08b171332313a714cb531c51352e5ec8dc493df2bfc33e85cd06fa2edc53289ef13d232227ffcc091586395278ac913108a368a7b5ca71175a2f3a7efcfdf1ed62e6a5bcc42317623452785c5cd06fa2edc5dd85171aba2efc7c98fc117ea37144aa8f7d07e2197c5ec8f0b1b8a2f642e6837d1aba40547e08bf51efa054c57f854516f22fbc3b28c331d853c2e5da8229092a3c2c74a8d6314ca2a5c4fe8a7118162eac5e74c4d971e2e8a80acd5d1f8217341be8bb71efa405462685cd06fa2edc6ae8fc117ea37147be89fd1776145c6058bab1d6e3c9c5da8a451446287c80a88d717b23c546ea8ffe9e2b17341be8bb71776145c6058f7d1b8a35747e089fd17563adc54a88d71e2a35742e6837d176e2eec28b8c0b14e63df46e289551f822fd480a89fd143e288c5d18bab1d6e3c9c5da8bd90a8a1c3428f8c0715f6190c1928b611a953c5662b8ca9179e3c545384c4d94ca27bc7418fd78b9a0df45db8bf51b8a3c9c5da89e91fad3756570851f1396285c6038afb1cf6190c1928b9916e22fbc7348b611baa0f8c00388bd002240641f687fd0fa231346cb8adf1ab21d345878b09189e0a846884c4d9e7e13b45888c4d175e347443b841d189d3c8e4d78f22980b0f8c28f83ed097a30140a08cca9e7f2d842a2870d0a3e37847ce8da3162e007443b8e2f175e284c3808c429fe713b45888d189a97377c61a8a9503ee0df46b18ec316522ebc6a58b3b0a6213b455e8a7b171e2e4458e8f9d1fe53ffe62b888519522e6a6a5cd3b19fa2ce458e8b3b1c4e2ebc3918b611a9540567e08bf51a8e17341be8bb71776145c5df865f1f2640547ff8fc117ea351c2e6837d176e2eec6e289550cbe27f45328e8f1d063c9c5da8f89181a145c46b865f1e7e2a545d181f708b2151460383251f6a2c7473d8b8f157a349404d8d3a9e7f315c2918f3f1eb13ffe5388c0b17563adc7f28bce9abb35746398d471ffe3f0c7de8bf520363aaa749cdb909c13ea63eb8fa89abb31cc6a38fbd1fee3e4c5fa8eab1ffe3f0c7be8d5d173a235c56c8ed90bca2d647d28401170e31026c3c22919cd39ae5568e4e9ebb054c7da83251f553d1e0808f469abb31cc6a38c91139635727ffcc731a8e3fdc7be8fff1f263ef45fa8f911b8a3df47938ee11eba39aa7ebc51f0e1a34cc00881ad16e215147eb8b929fff31cc6a38bf50cbe3f946208b811745409e6da84431ca93df67be90270b9a0df45db8bbb1b8a3ffc7de89650a2e302c5d5896118822e8c5c08a9712da255445d8d871a8e31cc532870d17b2327c6a48c9719422914616867d12aa11cc2e6837d15fa32b47cb8b771cf2284c321832517322dc45f78b250df62db419888bd00221d9480c8b331d263b8466b84951c6e13fc16e8c0d17fa386c1d289b317c638a43758125116e00a4288835d1a06364a6c3cc571fda36d42218d7097fb0a2c26186eb17c62ff44d98acb1b0d3d7e6da8f5e9efb409c2e6837d176e2eec28b896d1ffe3df47de8c0b17563adc03b8f309efb409c6398d471f793cc638685cd06fa2edc6e28965193e29945dd820b1a92325c5228c2d1a8e3f0454b898b12aa2a7c45d8d751b6a3ff4798844308222ed460b8f2d07da315c603832517322db47be8c3d181a132430d4e798416151457d8e789e6338744d785431e6233aa60dc5c91836331c6ad89df0aa23432813cfff0b9a0df45db9027203e27bc4f48f96a03f407c6a38c7314ca27f453885cd06fa2edc5dd851718162eac5e78a45185a3ffc8138fc11b8a401480f8d4718e629944fe8a710b9a0df45db8bbb0a2e302c5d58bcf1ffe409c5708afd142e351c6398a6518ea352464b8ca1148a30b433e89cb0b9a0df45db8bbb0a2e37144aa8bd90e1a3e5c73d8cad16ee284c3858643064a2e645b88bef1cd22db419888bd002224cc3b2901918d62ccc37d8e931dc2125471b8cd705ba13fc6068275205a32f456d8d59162e26646ad500598ae3fb478782c51c3a04bc3eb8c7314ca31d46a48c970b9a0df48028c1713e22ccc1f684ff1e5e3b8460684b7014632f466e8c8a93e31c34097867d18e60df480c863700222db45428c3d181a13240518f2f19ba2cec6634c8b95b63b6261eca25144230f2816c473086e40b42618be31c5203e409288b71ba5335e6cb8a45144a288466b87fd1916277c04e8ed9198e27c45788adb0baa40be50c8e2e9d272ccc6a3895518660fb41c28cbd1d82305c60684371d2540b64d98f8715a6386c6c34e93935e194c1d28ea119d5409e80f8d4718e617341be8bb71776145c7e08dc51ffe409c80f85cd06fa2edc7ff89ef1d0617341be8bb71b8a3a4c2e6837d176e2eec6a38c731f8240b462b851f02aa27a46a38c7318ea352464b8bd51b8a25545ec870d205d3a4e5da8ffd11160eec1458e92a04f29944fe8a4514e2) (ReplayFast.packedGroup 6 0x3144114800b0c5e24cc5f78a8513ae2d0478a8fe31d3211444138a7d198e2b6c59d8cbe9fc712544aa8a951e1236cc7f182e3074e33c27ebc24f19921ddc3568da2933f2aec4cf4be18e1a15148078d329ed728442e6837d176e3c2c5238a651776145c4b489651ed62f847eb8caf1d053f5e2e6837d176e37147858a111f82291c5328bf504162a546a3895518ea352464b8993131a2f647eb8bd51d3e40ac386820b13d234cc2a2900ea0572ed424a8e1711ce31fc74a8685182e2ccc0e58989136230345d382fb19092f866e28f0b142217341be8bb7148e29945dd8fc117ea145c4b28f371f262f84741902b12aa2f645778f0b148e284453285cd06fa2edc6e28fc117ea2f8474185451f562fbc3b28aff104e2f646a38955131a26446f28c331a812bbe5da849515dd40ae7e08c5715fa119c635800b17de3eba5f0c5cd06fa2edc7858a471422299454a89651776145c79b8f9312d23f046e2895512962f842e6837d176e3c2c5238a1114ca2a547e08bf51b8a25545ec8467201a40aa5f0cc570a4633847614a1198e6351c7858ff714222f847c98a5918e6351c5088bf51b8a27dc4c3901b173a2b045c08ba31efa3e6280dcc731a8e3fdc5f08f931cf228425f0cc731a8e2fd47c88dc512aa28445f0845120362e7474b83a120163d1c6c38c2915163b8274bcc731a8e28444fb8f991d2e2e8a80dca1118762f866398d47142227dc5f08f991d2e2e8a7feca3b026a12f44eb8b99055e294c6644987930e31f2508cc731a8e3ef45fa8eab1fee28447c98fdd173a32bc7e18ac11f2237147fe8bf51f7a3aac7ee8b9d1f521514105870d1f2225244a3901b1f862a545c3812f0e8a38344cc8c9d0f82373a64ecf0b148e3bf459c8b1d193a1c8c6f08d4d064a28b400e8b929ffb3b846398d471f7a2fd47558fdd173a3ff41628fe6995f27a47cb4b8797ea3ef47558fdd173a32a45c38c4095eb3d4457a8cae9cd72a144fa4dff93d219f47524fdd93d23f72508cc731a8e2fd46e28a1117ce37fc5ce8fa91cd610046208b81174539ae24a89551b0e196c4818de91cd636ca79eca950a463cf26ffcc7314222f9c6a38f0b1f7a2fd47c88dc50a8a37fc7e18d0f16ba3eaa6ffc949128e2a547fe8f3d096235aa508cc731a8e3c2c5fa8dc514223f0c0a98aff1bfe314c5ce8765201128465fa8a111e1637144aa8c59173a119c8064a1198822e045d14dff95fe37fc6874bbf95e229f266acb2b021a33546064a1582ba2f42785cdc517b23c2c2e6837d176e2eec28b8a151a8e31cc5df8a111f2627fc5328c0b175625944b78c611b8a2f6478585cd06fa2edc5dd8517142a351c6398bbf14223e4c4ff8a651326263463a8d4912aa2a5410589e50b9a0df45db8bbb1e1628546a38c731f82145c5df8a111f26371473c8c57152a25540aa8e9b0b9a0df45db8bbb1e1628546a38c731f82145c5df8a111f2627fc5328dc51cf2315c0aa8ac1158e15141058a9517b20ed44db8c7512aa2a7c4a4894512de2ca400683371d82405c0fb88d7167233f469d899f12b601f440b86671c6a39cc6be501782aa35245ea8e9f174e405c64b4e9b9c2e1d1479649e5976a12547848df717aa3a7c3258c9718fe3a543428c171666072c4c489b1181a3a845d34c619f3611446308bb513ca2a7476c49e5892a25545db8df70c960eec74a4c618cfa11441da854515fe31847aa832513ca1c046f04ea1990a3a3c5d18b811d1a388c6a38c7318ea352464b801d05f62ed460b8c7f1d423a6a80bc01d162e405c5c98a131ed928467858a11142934a65898e2e9d8720e4731c45b19cd28462e6837d176e2eec28b89ff1a8e31cc5328c0b175625947e0896f1b8a28446e28bd90b9a0df45db8bbb0a2e27fc6a38c7314ca302c5d5896512aa25bc61d8f9b152a398c8154a1198ae28444aa8945152a148c670883919cd28467cd8d4b876a11442a288271f560c946f08b2b17b2264c4c78d4712aa2edc66a8c0d021a2ed411484951d2a239c70b8a9d1db13356080872b1f1233546e5860099c32b040268e0d1672338469d4aef9072116c74a8ce71be2192a815cbb5045212548154d41967632f47608a9b1a823312574cae915de2a1a50aca151b8a3c2c5fa8d4b17022e8c61b8e79173a28445608f7c942331f476e8b5915763df273cc16b1cf13df654b8955041a22ec6b98de91ca927be03b88bb1aed352e7858bf513ee3e645c08ba2930f2e1c61b4f59952a358a50acf0b1f2a2fd47e08f911b8a255450a8be108a230ec5ce83a120163e246c38c2915163b8250acf0b17ea27dc7cc8b8117452a2e2a28f5ca0172a5c4aa89032016401c6d98ab71936125456d8ee11516209c2a28a151f952f865fa8b81174630dc54b898b1f2237144aa8a9f13ee405463e8f3d1dc22f845ce8ac1201634ac41f871b1eb20b142218987152203ac6da4f3d92aa3cf280acc371f32166463e4d8792aa361a79fcd9b13be1c8c5ed8f3e983312dc60c4d5d821a08942358d3e9e173c2c6ae85cd06fa2edc5dd8517202a2bfc7e08d4b16ee2fbc3b283251bbe30d43218d971f2e284c5ee85450e1a27bc6058bab14e62e8c4fe867d1efa235c5088c571d863fb47d28b8f13ea34a456d8a189a5317944fa8cc71a9a2bc45728d29137628d47178da29d8717341be867d15fe2ddc5f787651f82))) (q (ReplayFast.packedGroup 6 0x2c5c43b8c7319862ebc4c48b411c092cb65b1851f1e1628742948b2d10ee26545d04e059c661f8a5e3cb5b143a27444ff89fd1e312d8e63a8a47148a30b45fb4e6593562b347324b2d98ea0c9c3d08b2d143a27446488d47148e29145118a1f175e2d8c3f1810d05421c8c5e38e0518de2f245a086151e3a2fdc6048bd11f2230345de86130162298a7c8c5b10bf2330a791c7dd1e452d8e5118a1f16c62eba64fcb5b1b8a2e8c61b4c7398ea291c47c8bf7185a1e846754b4d95122f0c2944b85988230dc5ad89491cf22e124b3c96112ce30dc7cc8b5b1fba2e125e2ca951fa1308e4f589e91c4628a67de8bf51d5531d663a8a291e162f146114a83923e28ae3878bab14562d345414c7598ea31cc6a38c9f1d1b3a347c84c01978627464e88c011e1527ee51f89ed13f636645b78f090c8d37f651f888313da27ec6cc8b6f1bfa3c260ec856f1435307e1e28dc103ee307c23980291e120f4c533496392c635245db8c41174637145db8f931aea31044a389491e922c8c4b689ed13f227f450b8bb71746253454a8d6d1702385c5fa8d47176a2b8457d831b197a2b744418fcd1a3e39843178a0918a22bcc5258d5e9e93251c4a48c41174625b44f68bb71776145c4a68a951ada2e045c78e1717ea351c5da831b197a2b744418f489aeb36a45db8bbb0a2e31045d1894d152a2a7c7858b8118162fd45d58bb5179e29c44c585991aea16644a28b290c663f847df4d759b66359c54889031aea34ac67389950e360bb44e18dee9b532af45dd851718822e8c54a8b8118162fd45d58bb5179e29c42cc8ef5111633f271eca95157a166477a888b19f9270e4e18e3c9fc3197c7f08473183e2b147844f619b9e18027a4cf491ea1258e6a48f93176e3c2c54a894d1fca197c481804d08e6307c6d98e0d1652258c7c98a9509623f940268e0d1fa225344818db316522edc5dd85170cbe307c23989611e163d8454a8fd11b662ca42948da9176e3c2c4fe8a891f162ca456289951e113e2e62d8f8b0446151454a8f0b1a76316c59c8b1d1e2a2f9c6398e27132a088c6118e5905062f145fb8c55052a2bd27c5cb5917ea2ed431983a71e113d867558f9917ea2e8c5da8b910c663c547b08f0892c72e745da86331e122b141d38c5a9ec32b1462d4f098a52308c5d08a3f178a2fdc62a8c3f961e244c7b68ebc9e2b2bec7858c23074e2ee45e28bf7001618bc62a8bef1e2a3af26a4d025176e31045d18dc5176e2eec28b8f93129a2a547858d4913da27f450b8ae115f6301c5b8893318d6314423a8c3e9a93352455e8f091f7a16646a38f6115f60f8c5eb8b9912c53d867b08599157a253454a8f8b0cbe07dc6b78ce7014e33f27c5cb2918e616644c58abd129a2a5454f8b2d1846307c2948f8b157a2a545968903009a36a46da8e0d19fa03444ca8e589f173e2c6958ce70e561c6c6068995174200745e28bf71e422a247e788430d5237bc7078db49ec336cc54889030d5235d467380a719f93c265198a709f9f2ce467e8e271676342626a8d0892c7258c1a48fce9a9331044ea8ba2a04b3e4c2588961176e3c2c6118a95129a3f945dd865f120601342398c1f1b6638342948b291fa240947c98a9509623f940268e0d1fa22edc5dd851712c23c2c6a48d471e1231cc4a68a951fca240c6d98b290cbe307c294804d1c1a36a43008dcb1b922fec23984b1165a251c61189fd1512265472c8ba118562f145fb80f318b629ec562879312fa31547138f610c2a2c3c39185f31f8a02f46844f099f3227545d1502598ae2e747558b591a8e2b844fe8b0513da08ac6398a8908b229dc321832517323f3465e81a9174228fc00e8bc51b3e38b45fb82f5161e409462a8ac51a7527565c78b91045627526a5ce31015d2f7e15084591f9e05fc5ef4c978c02372c32f8bfb08d63d8413a8c0c9a932fd45ac84591cf537165c08bbb18ad28ce5198bcf18162eaa7e0cfb3188212c47c94f0b939a3c2a4a5cadb1b413cde7478ba315ee2e3c1ab8e50984f013c6134eed92ae2a5c7804cb394822c1c4f58eed19653afe7b58f111e1e3afa7b5c279041a3afa78fc9b31e3d3d36264886d1e9a3cca7e3c9eb1f8d3d367a189191e9a2d3a779cabb1de5299637f8c2c9eef16347bb4a1192aa2a5c1d08fef1ac53c2e2e6837d176e3c2c5238a1114ca2eec28b8c0b17563dac4b28f3712963e4c52c8e99152a082c7e08bf51a8e37144aa8c751a92325c4c9898d1a963c247858a471422299474785cd06fa2edc5dd85171816259479b8bab1a9615147f18f6b12963e4c52c8e9915822a5410584151b8a2e8c63a8d49192e403c69a8bd503ee055469d8b1d1d912f564aa8bd502aa3d92784cbb5092a3c2470b8bd51d3e239c63f8e950d0a305c59981cb131226c46068ea1174d352e5ec8dc49d932b040fb88d716723e947138b8f0e463b2453b4fe394223c2c2e6837d176e291c53289651776145c79b894b1f263dac7e08e7918ad252e7b58f0b148e284453285cd06fa2edc5dd851718162eac7e08bf51a8e37144aa899312d2263c4a583b5009e3f8c62b8d4b1d322a5479e852319c22ed46738d2b1f123354599883f181a3bf445887911a7a2c7465d8d529fc73dac7858a47142229942e6837d176e2eec28b8c0b17563f045fa8d471b8a255463a8d49192e1da48068afb176a) (q (ReplayFast.packedGroup 6 0x302c28b8bf7148e29145a085e311ba30246518b0f0b0a2cb2732cc751e3a34dc5e88c0b0a2e2eec5b187a10c12111452d8ca311ba3e42601cc7513d63c7469b8bd11816145c5b18a25143e300c7328633066e2d9c6514c0398ea29145238a1d1e162fdc5dd8b630f4214a45128a21143e2e8460185e3147e138c7c88fa70b82296c6518b6d1ab934de60585171776382459d8b63019a34dc59983ed09fe174c6518a5b193212542888cee9a6f302c28b8a25143e34dc63a8c0b0a2e2eec5db837d17ee25c45238a4517a631d44aa8a9f1816145c5dd8e0916762fdc5b1826111ae2d247998ef11e123f245578aad1b32047c5e5800d1e552f4e6048ee918ea291c5fb8a4516c63d0c5a78b53177609844e98bcb1c122cec1938a37162e0ab45318b4106ba328c43b851f1c622f4a69bcc9913d628ec271823b16ca34da596cd4b18e53f265638b6311ae291c5228a6b1ca22d4c0838fc9169d38267048b2d143a3c2c294899517423fb417d8c6f161e28dc4ce820b0c862dc481783ed17a531be63a8a1d18de3fb464c851718162eac5968c911c462f2c5fb8b63064e27445238a4513fe27f46048e05159e1f2c1058afb16962b1455f8cad1d6d3fb67048f0b143a14a44ca8ba1146e31bc5128a1f13d6174c271823b16ca34da637cc751c1231bc1f685d3165a3c2c50e85291fda291c5228bf7172e30244ca8ba1161e28dc8178643133940be6cb902e972f382463784ff07da2ccc5968b6304c203346488d4713a62f2c5f28bb50a2212542cf835d19c93fb650e8f0b0a52265417d8ba096bf2d7c6214c6f98de2cb47f68b9717953fb663a89551692382450e8bf716c6235c4e88a73174627fc4fe8bbb0a2e302c5d58f331b8a3fb47878bcf1caa29c45568f1298df31d47858a1d0a5226545d08e09165a2fdc5b1832704c232445238a4518123d0c5a78b53055a274c5e58c6f16821ddc531859f176931be63a8b2d16c609845238a4517ee30247a18b4f16a60ab44e98bcb1922351c65e8c6f143a2eec28b8c0b17562d8c19389d1192227fc4fe8ab3155a2a546438b4b1d6e0d74309867d176a2ef457f8723200131be4ce8b9907c631ba722caff1c8931be4aa8b631922358c7808b2918de2ed24e9ca9b001a274a5f6cf2717692e5e7588b6293a72b3c3e58f2a9c1338244e989eb1602082c64449d3932a274a5e4cc75148a291c5fb8b630f422eec64c8bcb0a863c7c7b48f0c93a731d478e8bd117ee2d8c3d086d71922291c52288f913a62d044d289a3179240847118b9716660e146368a5b169e2d4c3758d8d107e33b25cbce09160217a47228b71002240624e9cc751e3a2f4447c8b630f42330c63a8f1d17a223e45b187a119c631d45998e091e1628742948ba1161e3c745e88b2d192226144c489af1c46274c5968bcb15363c2c50e8529174238245b1851f172e2ca46b149d396023ae47f486431b2e2862704cc751e3a2f445968bf716c60c9c6488a47148a30247048c7513d6291c5228a1d1e162fdc6048f1d17a22cb45b187a10a52289450f89d313d62d8c6488a25143e3994594833717da11145b349d39742178c51f89d315d608ec5b28d3695d7138c4d78aeb135e178c5b187a105c2338a575cb53169e2b2c6c181b319d138262f18f4d135e26b47118b4f17962d4c15687cb14c5381e1bb8ce298072d8c3d08a47148a150c7a18c111e193d362f18b630f4223e467149d38bc62d8c3d08b3311f2330a5b3c51f0e1a2d9c5fc4d379a6e274c53a4b2d932a31d45968a1d1e162fdc78e8529148e29145d08f4d18062f245e88e0718ea2cb47858a1d0a522e847a68c031e3a2f245e88a23162e287c70487e31a3228dc5d78a2f15d62ddc1058b7117a5381e7058c0908f6381a607cbbb1946106c52d4e0b98ea2fdc5b18327148e29145a48e05194632641ae859f1e862d3c5a982ad14c5381650e89d1174a27fc4fe851718ae38146058bab1fd92f266488bc90a8611bc6554e0997de2bec5bb4bc18cfa34d2601ca23143e018c51f8c0318e53d3663a8f0b143a14a45d08b171e3a2d8c3d08a251446287c5998f4d13d6018c51f85d3175e2f443f18e0112ee07645a089af19d13d3663a8b331e1628742948ba1162e2cb45fb8f1d16c60c9c5238a4517922f4427f875f1c0e3ccc7a68bc11816145c6518c990b3e0d747a18a631ee73b9c5a74bc1943a27445118a1f13fe27f45d58eb715f62b6c7bf8bc11a313d3663a8a1d17ee3c745e48bd11e662d8c19386d713a232445238a4513fe27f4562807d16962b2c5a78b53055a298c1ae89a519462ed4655851714b6302c7a68f73175601dc5cd4e0798ea2cb45fb8e0714ce3662703cf0b143a14a45d08b171332291c5228a23143e2b6c68c842302122ec47038e091c1619f40ef8b031a3a345446f85e5181d36665158b6311ae28744e889ff13fa3adc5d58ef11b323c447878e869b3328ac4ff89fd041a3662533cb6311ae2e947848c5719463c9c64c4f0982aa3cb26ccc2791d0d2f2647c8b630f4232446618ceb11ba26bc6554e0596c6235c5238a451ffd26761058545172531ce5128a1f13d61cd2596cc751e162fdc78e8b630f4232445238a45165a2ccc222838507da2f4463989ab19d23da4675899d16a6194c5a78a5b1b06170c7114c73948a28745b187a10a52288c50f8ba111f2) (ReplayFast.packedGroup 6 0x28945108d5d168a34dc64c8a2b1cca11647c98bc7175628744e88a47148a27fc4fe8f6b18723bc478b8afb180e314c5cc8765056a0f8c3fe87d10b92306c66388191f4535766ae8b6311ae2adc57d8e551de135767e5832516da357452d86530b62375467585e3131226ac6048ba1161e16147f4497197a23a9c5c9864316de25c269bcc75145628745fb89d1148e29144ff89fd1a6e2eac759860d1ee239ec5a085e311ba30246518b2d1ee22d8c3d089a120412cb664c8b2d16c61e844c289a119d52cb659688290d021bbc7158a6f13ae209c62985c91c762e643b28cc710320f8c7d14b2d96c6197c6734eb398ea28ac7858a1d1a6e2eac5dd8bb717ee3c745b1832704c227fc4fe8bd11d4e39ec759845b10521a043778ef11c563ccc53789d7104e25345f78765165a274c5e58c3315b6328c53e89f50b3e237c53f8f01151a2ef2596cc751e162874759894d1e3a2f4469b8bab1cf63594499845b1de231ac3fc80af1d4e2eec5db837d16c6197c64c86fb147625c46648ca305d62cb2759cc751e3a2f4469b8bab1cf635940578bbb176e0df45fb8eb31de23ccc7ed8b630cbe254441c8ce69fb732647ed8c751a6e2eac7598ef11e3a2f4473d8d6512663d427edca7f157e25c47b98ca292e325c45128a1f026a2fe42c28ee89d6731d450e8f0b1e3a2f4469b8bab1cf635943fc8ea717762fdc5b188d70cbe291c5228ac71caa394c55580fd16a62d3c7598c991fb620fc51d898519be2ccc44d894b9dca296a73dcb6311ae2adc57d8ef108b63952705c94d05da339a6b2ca1d1e163a9c5b889d69fb72d8c083894d1af52cb67c68a5a9a6f38e463a8d371e3a2cb45e88bbb1fb6299c599894d16c6197c50e89d1144a287c4ff89fd1aca34ac2e08b1910922db461e8a5a9c7328744e889ff13fa38e27edc839129a2d8c32f8ce69a6f326469b8a1d13a227fc4fe8e389a6f20e45334b2d98ea2fdc5968bbb144a288450f8d37143a27444ff89fd1c7134de69b8b3305da05c40498ca314b611642a28d5d02de1a641138b9916de3f6a69bc94d16c6197c6734b2d993226bc5964b9b943a27444ff89fd096216645cd4b7996f234da500ca9b129a2d8c50e89d113fe27f45008a7114ce1bbc5e74f6f958a20a47b74f7386ba167c7b94b7992e21ddc7744b039606288c50f8adb16f23fca69bca371c652dce5b18a1d0a522c445878bcb17422a6c0d48d629ee331d45fb8a47148a3dc2704cb630cbe28744e889ff13fa16647f28b9a94cf25345b1865f19cd28063408f84951f25345b1865f143a27444ff89fd0eda31a45478ce69ee72d8c1938a47148a3dca732cc751e3a39945e88a0114ce0fb41058b7100224062533cc75143a3c2c78e8e6517a23a9c4ce4f739696298c5658f72940331d450e8f0b1e3a39945e88ea71402082c5708a47148a2fdc5338c091c122dcc7228aff0c862fbc3b2830f1a6e28dc5bf8e0b142e39ec734894b19fe40bc46f8bbe9a6f31d450e8f0b1e3a39945e88ea704162dcc72289d10c8626646d1494b962e252a753c52905f63a9a5b9cc75143a3c2c78e8e6517a214a45b98a37132a2e825b9ca1d1e1614a45b98c751e3a39945e88b7f18ea28745238a4517ee299c60489fd13a234dc5d589ff1d6e2b147048b3b16c60c9c6398ab9169531ce63a8d37175626745b880110416287478e8e6517a22e641578b950c8627f44e889ff1d6e2a545238a4517ee299c6048e0916762d8c6488e2f165231cc5b180cd19220d746794c73995625546b14b73932a2e82533cc75143a3c2c78e8e6517a214a44ca8ba108f6082c58089d716e2004453383ed2031299e63a8a1d1e163c747328bd10a5226545d0847b1a6e2eac58089d716fe190c5878a37169238245fb89d113fe27f4817811f1d6e3ccc5334cf39e4e388c679851114b5399663a8bf71cca26bc5964e6598ea29145238bf70416399438685451f4e375459985b116e631cc63a8e65148a291c50e8bf71f4e375459985b116e61514386820b168a27445128a2113fe403c62189eb18462f4c52d8e05021a301c5bd8d3e98e7328c6398e0500222dc47404b738e1a082c6488a2514423ae41928b7116da00446398b731c46404c52d4dd596c61e8447c8cc298e72d8c3d08c9119562ed44f58c4316661824661865314b5399663a8bf7148e291473289eb0bc630241058b011911399663a88dd17ee32447328c75148a291c50e8bf71c1223745a28c73181237546518c9909da26bc5e44dd59a6e2eac5b188d713a22e945118a1f13fe27f42e48eb71e12375462b4e65995626bc596ca45148e2a7c5b187a112aa150c8108f6905362d4c6bd8ac9169d34de63a8e0917ee3c745238a451816145c69b8bd1165a32644d78e6511ba328c6398c0909da2f22732cd371816145c5968bd298e731d478e85e317a12f4e63a8f1d17a232644d78b630f4223e46714b2d98ea3c7469b8bd116c61e845968bd318ea2874605851718e6328c7858529132a2e8451f8e6513d63c7469b8bd1177628945108a1f0d361c4c2718a5b047617040488b6516da310c4ec8d3e97a723e46614c03855a298a5b3c7a1135a3ad2639cc751e1628742948995174228fc7328e0917ee291c522858518e602bc5b38c0318112d9e21d8b0f1c612cb663a8f0b143a14a44ca8ba1147e399478e8d3717a2))))) (q (q (q (ReplayFast.packedGroup 6 0x1a046b74f839f06345278ccf1916b529b65448a6d0a5127fe4d68eb49e17273c7854e2b958629aa64acda7192a27dc7154ef995ee3be24b8c28b09852746389851119e93bde4f58ef694572b0c7284cd1900a14446684c7594ae34b278dcc310dfe1a2478d4b4d93fa2d3264bcc9718e92e7e4fe8b9e97a32f4463a4e9d9d3a31d26a7c9fd1a9d38ae5158e2a9ac327f46b04a4993fa2922541c9fd1b4935464fe8d50940b27f45024a8993fa2a2264aca8319292fde5fb8c74943b27f42344a1598ea2fec50a8c2c9e6731d45fb8f3317a23d3c52e49fd939e27f450e89d112e2145c6058bab13fe2d8c7328bc71f262e9471c8c571dae38ec5338eb7129a197c5398ba3144a287c6738b331e3a2ab455d8d63171e2ca4496817517f208ec5cc8faa9e3b39944b8851718162eac5e38f93174a38e462b89ff13fa28744e88ed7129a3d045b14a67929a2b047a04e3b9cca25c428b8c0b17562f1c7c98ba51c72315c4ff89fd143a274476b894d16c638ec63a8a73174625c428b8b6311ae2e9471c8c571cca302c5d58bc71f2627fc4fe8a1d13a23b5c7d28b8f14ce151478e865f192217947ae8c75143a2fdc52289ff12e2145c6058bab13fa39945e38f9313a22e9471c8c571dae291c5b188d71ffe15147d58bef0eca0c945b68a7317463e945c785e5104e299c5998c91187a252c2e48cc69ebb2f447058171012632ac7118f5d14b538ee75b8ac11e8138e64b8851718162eac5e38e651f2638e471d89710a2e302c5d58bc71cca3e4c5998a669c7731d471d89fd143a27444b8851718162eac4ff8d651d6e3fbc7328bc71f2625345b18f5916522e6c57d8f1d0cbe32445128a21143e3f7c5338d2b17f23a9c58c88490a8a08ec2e08bd117322db47058e49176a276469f8a5a9fdf39944b8851718162eac5e38f93173625345b18f59152a197c50e89d1192227fc4fe8fe5179e29c47f78a8f1955359671d89710a2e302c5d58bc71cca3e4c6488d6512e2145c6058bab178e39947c98bdf18ea38ec57d89710a2e302c5d58bc71cca3e4c78e8c91144a28847538bd105da024c5da8a5b0a8a08947d5832517de2db40058ca50df62ee25efce3912e2145c6058bab178e39945338f929acb15147d5832516da359461e894b1c72299a4a5c94b02020a4c655494b94b62ed41148e229acb31d473289710a2e302c5d58bc71f2638ec78e8b630cbe32445e88d651cca25c428b8c0b17562f1c71c8f929acb299c705817119553a9e71d8afb1cca25c428b8c0b17562f1c7c98f0b143a32447538d6514761fe43b6889b12962ed271dc9710a2e302c5d58bc71cca3e4c71d8e391072299a71dc9710a2e302c5d58bc71cca3e4c71d8b331c72299a71dc9710a2e302c5d58bc7180e2e641f1864316de151471d845915f639947c98b2116c607dc50e89d114e62e8c6488a25143e27fc4fe8bdf17f2368c711801d19962fac0868b3b14b627544b8851718162eac5e38e651f2620045e5889b1401275675b89d5152a382455e8cfc9c7731d450e89d112e2145c6058bab178e11647328f93129a3c745b18c9113fe27f45948f591d6e38ec4fe8a1d13a225c428b8c0b175627fc7328bc71f26280c4a68b6316523d6475b8afb18a61d9422c8ae1042e20644eb864316e2365c6198b6b14622c2271dce3b12e2145c6058bab1cca2f1c7c98e391072299a71dce3b1c72301c7118a67064a183444d8b6d17a2296c61ec22518793c0651f8b738b0a38ba4b8cc7512e225545fb8b63148e29145b98c091e0231d45158a47148a2fdc5b98c0917762d8c4b88e651a6e3ac45e58f93176e07dc4ff89fd154a20042988f17177a30e454a8dc6954b31d45158e651a6e11645238a4517ee2dcc6048bbb16c625c44aa8f93178e2eac5db85d713fe27f45528c75148e291450e8f0b17ee2dcc6048bbb16c625c47588bcb176e0df478e85291446287c5948337175e2e843f1801d162e38cc5bc89891e9a2f42552cd63153a2a945568a95152e3c5c5c18aff1c5631e450e89d118a531e63b28d15163a179446f8a7f177a1af463c4f0199463c045568c751ee62fda63cc70b18f125de58b897696e728ac50e8bbb16c625c47328d371d622f2c4aa8f931e1627445118a1f13fe27f45808b731d4628ac580895516c6288c50f89ff13fa3c9c7808f17153a209c08f8bb11a313a8e65184ed1d461f4427684591602288c50f8adb16063fcc4ee8e470fc53a8e78b8a951ac62ca45d78c530fc5391e5f78e4697631f8c2118bef176234544ee8faa92e331d44b88ca31e3a3a8c5e88c7511ba291c5228fa717ed3dae5948633174228fc7f44ea398ea28ac50e89711946399469b85451f262f1c5d58f0b17ee2d8c46b81f7148e29144ff89fd1d4e3a8c63a8b99055e287464c8a3b1e163a9c4b88ca317762fdc5238a451ed634dc63a8a2b169239947c98bc717562fdc5b188d713fe27f475f4f6b9812167c7b58b331dca303a7b5cb63019a3dac2b88d5d14b53dae5cc82af14762d8c0668cc905d6357452d4ea393ae3eac75e8ab715f63c5c6048ef1152a0e9c6548ea319f93576288835d19e93d160518f449d7f3ccc75f8ef09fd32c045878fe892e331d42a28a1d19322eec5db837d1e163c7422c897118ea399469b8545143a32647c98bc717562eec7858bf716c61e842948a47148a) (q (ReplayFast.packedGroup 6 0x30d45d48a6517a22ba47b58d67160e39dc58680fd06ee25fc5d08fe91aae282c23a8fd300c635645218b0113ae2fbc3b283251bb6190c5b78545076a209c2288cc71bc234b40208e4b0abe1e0c52784e29ab339046ac8e7106c2349c6968b47167e374c66c812f13fa394a6abc9cf17f6252c5328bd1158e151479a8e011602275c1928b711ed6359c73b837701fa2c1c5d48ae917de1d9461a8ae1076a38e41be8bb70a56355c50382e912b2388c56b8bf504162d647dd8de1005215846fa8b2b1afd3f4e4e78e3906fa2edc7118edf19123e524bfcbfb129629945e88ac70a8a3cd47008b0113ae0c945b88f6b1ace39dc1bb80fd160e2ea45748ae112de38e41be8bb7135631146718aaf110e25cc736897f0c66355c4ac8e249acf2ea41da896f17ee11cc6168b4f009e26b4295897f12e623e46714973953e25244a38e9d0b36221c6e7895318f53dae5fb8f6b139e18445a1894b1e6a2c0470089d7064a2ea45fd8a6517a22ba45b8801117de1d9461a8ae1076a38e41be8bb7160e39dc6ab80fd12b2388c56b8bf504163eec1628e1d143e2ccc69a4f6b94a630b27ddcb81174625bc7798e5316b23eec7754959939e25645fd894b14ca2f4471c837d176e27ac7b58bb51eb53dae7858bfb12de25245e189471d3a3dac4b982ed1a8a35a454b8d6692e7273c5fd8c011c720df45db8bbb0a2e302c5d58f931d8e2a5c1068e5315220b12574c9cf17ee151456383b512de2a7c4a48e3906fa2edc4a38e9d08e626245068a1315d214ac5a18ce30b36221c2928dcf1bea254c63d81071ca60e844b98c891f2a2d3c5208e2295d3273c5098e3906fa2edc5fb804f185a32245208e231eb73b7c7ca4f35939e38e41be8bb717f62fdc2398f3517462e045fa8bb511ba2f441ae8a6518a93cd65a0894b12de38e41be8bb717f6300461b8bcd1e6a388c5da88dd17a22a5c4a98b5b041a3d6c77d8c7d15d23f4c7c94f35939e252c4b78bfb18022f3454b8953186e2d041da8e3906fa3cd446e8bd11c6e252c4b78bfb1802253c5e64e379f2a26741058bef17322dc43b282af00222e545ba8c67181a083420d8efb18fa114457f8e371ebe0acc72d4f35939e2fec6008c3716b638e41be8bb71c4a3cd41da899d041627ac5b880111a653cd676f8f9294cb29945fb4efb91163bec7844ae98ba627ac51d83b50cfa2ba469a81ad176633241068f350c2232ca543c2f105d211444f5867d150e3bda4a7c3a11562253a7ddc2e913ea2b947dd4a87950e18dc5728eda9b532fdc37f868918593d6e4a9865b1bd23d6a4a5c9cf1c720df45db8ebb174637144e7894b1392272c5fd8d4f17de3aec5d18e3906fa2edc5dd851718162eac6008545133a3be45c98fab178e2e3c22c8eb7129a31646d4494b939e27244e58bfb1a9e2fbc71c837d176e30045148bbb0a2e302c5d5894917ee251c74e847312961d1470685451c023fac7d58c55176a3adc56183a7152a3b2c62d88851439252e4e78bfb1c720df45db8bbb0a2e3aec5d18c011392272c6a78ef3171e0bc45f78c0b17562bdc7d58b771d6e2f1c2918f2c9acb2fec5fb84731aca252c62a895f17a20ddc4d58ce29acb3c2c5fd8bc317ee11cc5d084f31aca38e41be8bb717f6257c30a8c3d17a135966018c54929701f45668d22980701f46014c3d976a11bc6614fff97ee16842978c2c96e728fc5878b729c032fec4898efe9b83370455f8e9d00520f4c6828aa71596323c6124bf994362fe2701ce031c020764323856f1435291e51f8b171c5929164e781ad176624e42228bfb17ee300451d8fd71dfe30b45898fc49fd72fec7b1c01d1dfd3efe17d8efe929f0e844a78fbf1eb7240c3008ac71d3a39547298f631eb52ac61628c711f7d25ce563897512e636dc5588feb13e53d761628e1d135a23e46714c9184f23c3a78ece6f1b753cd65fb8473185a093c664895f18aa2b0c72a8f351c2a1d1279acbf708e630b45a7824f19922d044af8c550b3e3cd250fc8f91985289651d87f917f633243088eff15c6355a532c68914c929ce5a28bf700fe285271dcbfb18021a043778bcc9daf1c6c7078d7a9feb273c20a820b12de2bfc5c28b77173a2dc45da80111fe938e65fd8e9d16992e9628f9018973f2d544ca8b9e978f3e4c4e68f1893cf2f4452f8b5515112eb65d68f18966318b40b789e716613bfe77f8f0a9ccb26fc6168bf693fb25244a389b904f208346b44c9b917635ca4afcf0b17f62f0c23d8995174131366268c3693e72abc7284eff97863bfa73bca4317fe2fda549cc691f2526de4db8f4317f62d32786c9b713723c32680c51f1a013fe63f1826b1ff13a564c7898d0985254652e8e8916992a1e33e8a86988b2c9c5a28c449c1f1db43c78e0e9d5b26dc7564c898416322253ccb4514f12ba633e8ae89d8725447614e8d9d2a3a324f7c957152627ba7bfcaff1efd25764ae8e769cdf25747374e6993e639a24f3c9e712bd286e4f38a1a966b264459a4a5f94be14a25e1cbc30a51389e7138c9a97d72c845f54ea593d23a92642c4ff1909274646e89d09bff2b646ff4da593fa369269cc9e91a713eee57c8fba954727f45514f578b623d5a782c0a31e0939f61ae8e7c9f0b178c6014a678a46299a54cca991f093e264a88f889e8f25447a34d83935a360a7acc94d1eb13aee4e68eba96c7) (ReplayFast.packedGroup 6 0x2be44e782af17f62fdc6008a371c5a2bc45898d15185a1c047eb4af997a2178c62a8b730b923d6a626cf0b1eba252c79a8feb0a8a11645c98bef0c820c943218ae112de25244e58bfb17862fdc4a38e9d08e639c46268af9139e252c79a8feb0a8a11645c98b7100222e64157832517520ed471c837d176e2fdc54e89cf189a272c7f5854508b22e4c1928e7117ba190c570896f1c720df45db8bfb17ee30042398e65160e28e477f8b131c5e34a443b8e2318ce390465e8bf51b42261c5808c551c3e2b3c14187451c2a2d2a54ecbff009e2ba41278e230a563b7c5058f9507da340257ccbd10bc631545808af91cca03f41bb8a6b160e2c3409782c51bd236846e78e1d153a2c2c4a984ed1a3a29345a38dd313fa409c26d8ceb13363dac5d04af99c720df45db8bfb15f2388c5b98efe95f3273c2398bfb17ee39dc5a7896f18022fd45c0898717462a545e6820d12a602dc8134cff973a371462b8c9f19fe2d6476e8f0b19fe2fec5ac8af91f260d84174896f18022e8c5e68a9712a638e41be8bb71c46351c4a28bc317ee11cc4c390151e022ed477a8db31e1625145fd89971fb22bdc54b89531c720df45fd8643064a30d465a8ae71fc22ca40318e17197a0acc6bb4fe19e1628fc4cb89451fc238bc7058e3c9fb33be451782fb1fc2382c5e84db3974218cc6d989030cce382c7ec8bd1158a3eb276ac8271da938f617d8bd09e032bdc1788bfb1fd63f2c3218325186a32d477f8ae71e012be671c837d176e388c4f58af719112a1e57c8a8699ff25bc5fd8c0117462f344a98e3906fa2edc7118d4719fe2ed471e84511c720df45db8bb51c46351c1da8bfb17ee11cc2a288271f560c945cc8de1055e2cac7e38f9312fe28fc0148b430a8a3eac5f78765104e2bfc71c837d05da23e47c68fb9197a2b6c53e4f8d91ba221c6614b4397a2299417d8b431a8e38e41be8bb7128e2ccc2e9813505d63e4c5da8c0d129a3e3439586011b92372c6158cd0968733247728c551686093c606835d07a62ffc681828f0dd6364a71ecbfb1802261c77f8e3d157a25bc5fd8c0117462f3454b8bf708e6244c7688c5517a20e9c47c807708de33f46a288429c7b2e8c55e896f17f630045e683b51c720df47688bd111ba23e471e8f9313d626741058b710022310c59986091986222c60680791c2227424bfcbfb1dfd3f1e4f58f969f5b299462a4ed1952e2fec5fb8c0108e629945bf8c551f260e9c80a8ef519f933fe5fd8bf719fe3fac76889cf1f5a33fc2c28a3f12de2fec6008ba3179a2a5c4a98e3906fa2fdc239854508b2403c7f48b931f8e31543218b991f2634a45239015169e32f44ff82471b6a221a768cbd10a8a11645c98643173234a41578ae9185933fe5fd8efe9e3b11645c94fc78a3e3f1a7d6cfeb17f63bfc0a98fad0b0a28fc2288e2f15e23b627d6c6431f593d6e7118c811eb53dae43b8e2e9ebb252c79a8feb0a8a11645c98b99055e190c5fd8f5d1ed634a477f4f6b92de2fec5fb8473185a2d3c5748bd1135a3dac78e8b731dfd3c765fb847318aa3c745154f5d939e252c79a896f17f6300471c837d176e2fdc2398e2317ea2e045d18bcd041a3d747f5854508b22e4c5f78765064a30d45fd8bf7180211cc55b8ac115862aec4c38c5516b211442e482e91f053d767ae89cf17f6300471c837d176e388c4b78bf517022e8c5e6820d196e1d1470a82c51c3a2a5c221812f18ce3fac2a2845917262dc40088643158e2a7c5fb84731dbe3e5467f8c550d122f4450f8b3320313d765a78e551eba2f445328f1c989b273c71c837d176e2eec28b8bfb18022b0455d8c4d18f934a652085851a512ba609a8a3b049e332267fcf0b17f639dc71c837d178633fc55c8acf159a32f45d08877147a38ba79ac94b12de3cd45748ed117ee25fc4a5896f1e6a11cc5fb8ae918aa3b446b38bef0eca38ac3a28e15055a298c59d8dc1104e11446634dc19e6a11cc5fb8ae918aa38ac09787451c2a251c4a5896f12923a746e78dc11c1a3b447ea82e918e93f564e78e3906fa2edc5dd851717f630047ea497f97fe013c63a4ed1939e11cc5fd8bf718aa252471c837d176e2eec28b8c01128e3a7457b8aff1c3e04bc3a28dcf1c1a38546e08fd5971e2d645d18bf5186e2ed47ea8c7c9c3f273c2398bf718aa2b0c71c837d176e2eec28b8ef31caa2e3c5d18eea9e3b11cc5fb8c55169e2b2c5618ac71e3933fe6dd8d05116e39ba63ac96f08e62fdc62a8d6717de0c3c3b283250a8a0ed463a882708a2331c76c8de11a5a2b6c38e8cfe98eb11cc5fb8c55139e30d45618545158e0ed44b78e3906fa2edc5dd851717ee11cc63a89cf076a25bc4a48e3906fa2edc5dd851717f630044a38e9d01fa38ac15684f3025e1d146e78dd31c2a2a5c59f8dc11a5a0d845c78b5917462fd461b8eeb176a3bec63e4c759cee2ffc5a78acb1e3a3bcc72a8eeb17462e3c1b08c751a4d359e4eb8f0b15862b1c5fd8bc317ee11cc4ca8ba105f62f446b3899515862b1c07e8e2b188a0b1422187451e3a261470e8e1f1c2a2acc5678db3143e3b447c24d679cee2d3c56589ff135a3c744b981071ca13dae563810702f625cc6714f1d953e25244a38e9d025e110c3a28dcf1c2a2a5c6e08f1c95d33c2c79a894b0a8a2b8456383b513962fec5e18b011c02275c1928bef17ba))) (q (ReplayFast.packedGroup 6 0x38746158f57139e2fec5fb8e3906fa2edc4fb8c01176628cc13c8f0f0e8a385461b8c191c4627b46a38473026a28ec66f8f0b147604d44f68b0517f638e41be8bc317ee11cc1ce8883185a2d3c65e8a9b1b862ca40d48ba10eee28947188aed1ff9337e66f8e3906fa2edc7118a3b13da351c5fd8bc317ee26f4616824f1c063c2c51d81351536370c59481a90c8e2e8435d877713b5380e65e8add04da380c7fc8b171dfd337e5a78cdf197a29044e78bf71c720df45db8bbb0a2e11cc11d8b991e4a3fac3e58acf16953fae5328c549483191c2c28efe9eaf2f447ab8c0d148226b47f588f919c6178c62a8ebd0c862dcc77f4a4197ee27b42398b4f073a3fac520846b17f6352c77f501d8c2a3bfa7b0cbfb0eee3bfa6a5c5851626352c3234cdf93da2b741368b151c063fe25d9c9cf18322fec5fb8e3906fa2edc71189ed1a8e25b4600847316b62ecc4b68cdf1ec225244a38e9d1fca40747844cdf88b625344b68f6113da2c1471c837d17f62fdc2398c7d19be3c0c599860d11362f446068a3b1b5231545f985491dfe2b8c3bb8d9f1cbd2fce71c837d11363034086822517f62ccc0a98bf308b63c3c6f481110fae0fec3098d791d5a2c745a08d071e692fce65388f117e6054c6f34bf387c62fcc77f4cdf88b625344b68f6113da2c144a489471d3a36e422185451fd63eac7298b71107e3cd466f4bb39f261c3428f84451a0224e400881ad16ca2a145eb8bb31bfe00445eb863716da38e41be8bb71c46111428f870d17f6351c4a489471d3a2b040aa8f09025e0b143a28de91b92372c6e78e1d1c2a30ac3eb8c1b139e06b45d989391c720df45db8e23088a2fec5fb8c01147629147eb8b411aca2ffa60dcbd11eae30340868c1b1a8e38e41be89471b9230ac6e58f57181a2fdc74e8b411aca2ffc6128791135a34f46718b3f0e6611dc62c8d789837332c2c28efe9bff37fc63e8b3d073a220c6168b4f197a2b4c60d8c5515861f2c7c08bd114763f5a7c0c9ad0bc63e046c44c598f26329a72fc4e51dc930664e7896d1ec22fec71c837d176e388c6a389f7129230044a38e9d176a306413c8f0f058a38745fd8bf708e6397c62c8e6317a2167c7dc4e63858a38745fd8bf708e63ab462a8c5914ca2f4260cca331b7225ac221805d1e123064549894d0eda398a77dca951df5336e4a681110eda336a549cb5b1f261c346ff4e5f97f62fdc23988dd06ba2f447dcca6518a931662378a1e99ff3a7472b8ecd18493ab63a28e15025e3a745618a631a462b2c1568c249bff2d6c63e8dff1f25370e2218daf025e370c39d8eac983338e41be8bf708e62cf41ce8883169e32f4569831b153630627b0c949128e3a7432d8f611bd232427aece3906fa2edc7118d4713ee2fec6008b811f662e8c6208f5d176a33fc7c9894d18b2220c7dc4c5993ee151471c837d176e388c67f8c591f562fbc56c89ed1cbd3ee665e8c691f72240a62cc9cf17f630047d98f93129a2e045d18c411c720df474e898718b2258a67fcd471c720df45db8e230e1a33fc7ae8bb517f630044fb8b81174631045498d471c720df45db8e230e1a33fc7ae8bb517f630044fb8b81174631044f68bf708e62cf41ce8883169e32f418d84b7185e01746f98caf1912261c55b80e719f92a4e6ff89871116039c54980e711160c6c59a831b17ee11cc70e8a91130a2e344e78bfb180239dc7d88bd111ba11bc53c4b8d969e2b4c4c2873b185e2e344384b358a9a21a42be8cfd14f62abc3c98b3518392a4e65e8a931c3a37640318efe9bb33c2c56e89f717f630043868dff130e2e045d18c410416151444589ed1bb22fdc2398ab7158a2ddc62a86431622366c5b08dd71a35376662d8dd91e161c344f68bfb1786190c5b88dfd00222e845ba8c4317a22ccc46e89aa9bb326747248b4115da2bdc6ec8b5916ea310c385849317a22ccc4d58c1e95272fdc71c84730a9a33f45e28a7b156e2b145ac879316ee31546538bef1c020a54588882d152526ae4d58ce89baf34844168bda9527190468e4f5d939e2fec71c837d176e388c4f68d4717ee30042398f5d147e1614549870d0a3e11146218637127200440d68dd716de37f44fd8bd717661fd465e8b3d073a286c6168b4f021a3f5c5698ccb17a22d0447c89ad1ef2338a549cbfb180227dc5c08ba318823ecc7c9894d15262fec6008fb31f262e045d18e3b13ee38e41be8bb71c4640944c381531eba161462089ed1a8e2c144a3860118e237241458c2b192e15147f58aff1f562fac3218b7111e220044fd8f35194e32f459e90109ebb2fec77f4f3597f62ccc3068a2517a140964e78bfb18023ecc7c9894d17022e8c6208e3906fa3a7462c902499ff38e41be8bfb18022a5454d8987197a220c6ff494b939e2fec6008e3906fa2edc5dd894b19fe273c4a583b517f638e41be8bb717ee11cc2a28f351fd611645c98643064a2fbc5cc87651eba31344e78feb0a8a11645c98b7100222e6415783251bbe37745d48c350c860ed45fd8c0105d20d8457b8cb51a4e37847da8f9d15ce1c8c77f8af9139e2fec77f82e9076a38e41be8bb717ee11cc5a285e318aa040c5b98c2d1c9a388c51e852b1dbe38bc5058f950f9e340257ccbd1146e38bc3e78fd714ca3972626cc4d08a22bfc6f08eff15f2273c71c837d176e161407a8f5a95f3) (q (ReplayFast.packedGroup 6 0x25242218c19128e3a7473a87d712d635a454f8955158e306474e80fd020e40a46c04e7597ee11cc5158c549bf3110c6b84d8b9b1639d46fc4d7198323a7445d820d1ae1386633e870d13d234ca66dcc19092a11cc5fb8e651cee2d3c5658c1913660d742cf83bb0b8636dc171865d19b63392732ce650b3e3862586cc57130d38661ae8c19092a39dc1568a63101a0eec70c8cf09cdb2b645144acd959a0cdc7364c45983226bc73b837708e62fdc6228c5519c6166c4a38e9d161a39dc2398bf7188a315460c88bb12ae25844c589af06ee338c03c8e150b36221c54b89731b6a0ab47c282a5020e374a586c9491b9e225c2c682ad1ba531165fd8e77183226bc62283771c720df45db8bbb18022c345268b011ffe338c5ce8dc518ae166c03c8ded1a8e2e8c4c389490a86384454a895515422ed44b89007193638045fd8c01179a225c2c6901d1ba62d1c68e4ec198322fec600861b123222ec2c68bcca00f251c74e80e7200d2a8624a888b19e1401e03b8dcea03b19045f7901d1d7925c660c89af1c720df459d84ed0be632f465385431ed210dc0708e1d12e140765fd901c988b03f4622500f939e403a4b1c9cf12c528a64e78a289e17273c5f04c9f939e327a6e2c9cf1b8930164e78c049fef273c7fb500d939e40327dec9cf1f7932664e78c989777273c5dd4c4f939e313a6d1c9cf1b4528b64e78a2c97432e847854ca3939e328a6e4c9cf1326263473f8c9897eb273c5fa4b9d939e2e72649cc191c720df42e4811f192529364e78f0b161a2fec73b8377183226bc71c837d176e2f0c7ff8a4f149a338c2cd888700f214946d68df514d62e746e28d47174638046e48f0b183225547008b0d1c720df45fd8bc3200e32f408f8f5d17420cdc5508ab31bed37266e48b29066e12547608ba1176a2b6c63b4dc9983237242a18b1f135e30644aa8bfb180230dc6f88df70a4e3abc6248f991f122a4a7aecadb12ee018c3f18d1a98332c8460c8afb139e3d744fb8c1917f638e41be8bb71776145c6058bab1802390c50f807710523b1c78c4a1f939e390c5fd8a1f1eba27dc60c8c011c720df45db8bbb0a2e302c5d58a6114de369c3408f199cf23e4a721c9cf1c86002c5f78bfb143e3d744fb8c191292300471c837d176e2eec28b8c0b175629845fb847313ae301c6898b411c02315478c896f1292251c74e8a9500fa2b1467e83c510861aa46e78deb12a636d405b8c0318493c664c38a6f1dc62fd44a98bb50b3e1db4673865b009a37ac7088cf519b7269c5314e4398323d740b58c6a943f306461d8f5d939e38e41be8bb71eba2fd47118c1917ee11cc57d8545143e2fbc7218b771f5639246038b411c022ed462a89cf18322c9c5fd8e3906fa2edc5dd851718162eac6008e9d0b3e336c54a8963158a2d6c78c8a3312da316c1e288430d5238346f58db10e0e039c5628c8d1a462b2c67f4cdb939e167c4a48bfb180238e41be8bb71776145c6058bab14c231f47718a330eda336c32d804d1bd6384453189a719e9287e4e78e3906fa2edc7ae8bf51c4630644e589c917f630045dd851718162eac5308bf708e6353c4b68fdd1546287c4e78bfb001627244e58d4f1c720df45db8f5d17ea388c60c8fdd12da2c9c5dd851718162eac6008e9d12c62d6c6238c371746273c0738a9518322bec71c837d176e2eec28b8bf708e631ac6288fff164a2e445ff8a1518aa3f442c688b706ee2e2250fce911b4e3e4c4a686ef14e63ffc5e88c550c1a178c7818f67143d2e266e983c49ebb30645fd8c0117022e8c57d8ebb18823d747ee89671712190c5f787650016285c7e08fe5009a38345e28b5904462ee250bc9cf1d76306457d8ae1142e2fdc7e18ad91a1e209c4fa8c2d1cd2292c6d04b89939e2fec6008b811746306462089671d763d742a28afb17ee11cc5c48e431c4a3f0c7008a951fca31540268ac5074e3b7a712c9cf18322fec5c08ba31d763f747ae854518023ecc5938e3906fa2edc74e8b89180e3f0c4b18e249dbf383462d4c19939e306476f89cf18322fec6008ff712963e4c6118a95195e3f0a611c9cf17f6300460c8ff71f26273c60c894b13ee32bc7e1820b17f638e41be8bb71802308c3868efb17ee11cc4be807d01e6315475c8b710022310c6338cbd139e2fec600894b13ee30645fa8b81174631045ce8caf1f8632a43a28e0d0f822b045708b0517ee11cc59b8add1622273c5fd8c01129627dc60c8bf517022e8c6208b9d195e3f0c6548443025e2b041058e3906fa2edc611870d158e2a7c5fb847316462bdc7378b771b762fbc5b88ab90c8200446218b33138201f462a8e01176527064e78c19173a2fec600894b13ee2fd45c08ba3188232a46fa808f088636c409787c112da33fc4e0861a96232d642498cfb00fa31545808eb916223c3c3214c6797ce1114633497d939e30645ce8bfb1802252c4fb8bf517022e8c6208caf1f8632a46fa808f0e8a38343e08ac1041638e41be8bb718461c3467d849312fa2d6448c8af716662d7c5bb4f0f9cd236825d9cb3b121e347414a8ca69df7273c5fd8c01129627dc60c8bf517022e8c6208b9d1fee09e476f8f93195e3bec7e14c19939e252c71c837d176e2eec7ae8c57139e38e41be8bb71c46351c4fb8bfb17ee30044a3847318322ecc51982791e1e04bc1628dc91b96) (ReplayFast.packedGroup 6 0x39de5fd8fbe9ef730642398bf718aa3fd47bd8b4e948f018c5234f7b93663dea7facbfb1c720df45db8ff5120637e46008e771cca2fec6de8a7317a1399664f8e3b1f2539de5fd8e771cca38e41be8bb715a22ed46de8bd107da26c27facff516822fec73b8e651b7a2f4451c8e3906fa2edc60c8daf159a2b446a38bb513a6275c65e8643162a3dac77f4acd959a2fec73b8daf1fea2d047328dbd17a237e471c837d176e300460c8dc5193e2e745d18d47176a274c61b8aff197a31f403e8e9d1e7e3e4a74ecdf91c720df45db8dc51746252460c89471d3a2b5441c8e3b1b9a3b0279fc45917f6300479f845917f630045b2900f13c2301279fc5451726190c1928b99180a293c4e78f3e936311645fd8c01203215148074ff597f639dc7328dbd17a228e46fc8e3906fa2edc5dd8bc318323fd44d88ba1199a371462b8b9d1746351c5da8f611e8e27bc70a4f479c720df45db8bfb180237e46668bbb18ae39dc732865d1206300c4c38aff1e8d33365fd8dbd14e62f427facff5159b2fec6de8a7317a13fd67fa8bfb1cee39946de8bd1147237e471c837d176e2eec5e18c191b8a315c5ce8ba31a8e2ed47b089ef159a2e8470acdaf17f639dc71c837d180230644e98cbd162a38544c38153100221dc66682e5017a34444ef8ed29c2b252460c89471d3a38524f7cbfb1cee38e41be8bb71bf237145d18c011776315c4a48c19128e3a7457f89871c2b300c03e83871c2a401c38389ef1d8236e43ae8ecc9feb2fec73b8df91c720df45db8bbb180219746018ff515f6315c57f89869feb39dc32e8c03120639947a3cbfb1b7a2f446fc8e3906fa2edc5dd8c0115a2351c5da8a73149e371462b8c9f1746261c7a38e3b1f263fd469c8eba9c7730646fc89551c720df45db8dc5174620e471d8ce69e8f2fec6de8bd11c720df460c83ed00aa3e4c6068e3b1e8d2b465fd8dbd17a237e45398b9c9b7b36f473b837715a2221c8108c189b7b2b444438c1917ee11cc5a7854311f231b2568cc190a8626bc4a48bf7128e3a742398ad10b8622ec5a78dbd1b723da41bb88970b1a149470e8d8f051637c446e8c45186639946fc8561164237ea6f8cc190a862b4474e85c31b7a251c4a488bb1b720ddc4d78f690b1a387444b8d8f051611cc5fb8b4f1be2039c48c8b07128e252474e8c19117636e407385430b8636f44d78f690b3636fc5558aa90bbe31ec38d8f76960f268c6224df19832150c4a389491d3a2b4445d8db9135e170c6de8f690a4a37c46df8b071292251c74e8ad51e052c1e4b7847317ee2d3c5838437167a37e471c837d176e2a4c6a38bb5197a2c547554a939832150c74e8bfb0b8636f44a38949117636e44d78f691b7e14946f8896f167a30045fa8a2917022e8c61b8957152530ce073888b12313aae5fd8c011c720df45db8bbb0a2e302c5d58a611d562f1c7c98add1b4e327c57e880102a630cc7a58165141e3edc7874eab9c720df45db8bbb17f63004755851f139627245fd8c011c720df45db8bbb0a2e302c5d58a611d4a29bc5028afd02ca30ca755cdc518ae2e8c7558c3715253a9628f8add0e1a3a924abce3b1e0536fe4aa8c1895a330642a189af1d3a2b446de8f690a4a25244a38dbf1b72255c6418c19128e252474e8dbf1b72262c2a189af15a236f47b48973128e252474e8dbf1b7230644ab8543135e2b446de8f690b360ddc6d68dab1b96278c4d386eb020e374a4f1c9e317b208426e5c94712923a746df8db900ee30642a189af15a236f47b48e1d0b36372c1bb852508e62fdc5a78dab1bf225e44f186eb19da13446c782ad0ac2268c6228b211bf525e660c89af0a8636b44a389491d3a36fc6dc895717b20842641ca97190536fe60c8543135e3a745688dbd1ed23874145859b1b9636fc1bb8dad1b56251c44b858d0042363c4bc89a9134e33b40de89e317b226041084ad195a230642a189af1b6e23e467585251566384c60c8955092a37da709cc190a8626bc6db88f919d6387414580791c26166c5698acb1b56251c6b9897b1b9625247a2827505a200848038d2e9ae7278c5ec8d7295a330644d78db715a23a742a188f919d638741458ded0a4a11cc5fb8acb18aa2b4c55c8ab3137a37e44a489471b7230b44a389491d3a36e460c8957092a37da616ce01185925ee30d897b098535ce6d68955042130b65808bfb17862e845fb8c2d1b5a36ac71c837d1832251c4b689571ae601dc71989e3182a0df459d84c30f72389c2f9882d1d9d30566b88641000e126c60a8b611b3a2f9c5fd8bf7185a38e41be8bb71776300460c8977165e0e945948d1b15b631445864be7997a40745f34e3397f62f0c5d08dad180238e41be8bb717763064108845d147e2ca471986411ae2324c4c38fff18ad389e7138ca709da2f9a6b8ca511a3937e65fd8c191bf20b146b88a651ce935c670e8bd111f240826fccdf91292251c74e8c911ae236e273acbf71bf2252460c89471d3a11cc62a8e751bea36d46dc87d71d52170c6de858d1ad13aa65fb847318aa252473a87d71bea37e4754858d1ad313cc1568d949d532fdc60c8e9d1cee3aa46de4db59bf230644ab88bb041a2a5c6da4e7588e62fdc62a8ac31bf230644a38e9d1cea38ac72a87d71b7a36e44d98acb12ea36da6fccc19110e2fec6fc8bd111f240826fcca651bf2)))) (q (q (ReplayFast.packedGroup 6 0x388c7fb4cab99563fda620c9cd1881313e4e68c4e9b4727346d14d8d9b1a2fea606cc0d1a8d2ed65da8ff6986f273461b4a61939a2982763c9cd1d8d3a464e68e909d6b362475a4ecb945e3b2a62dca2f18b537265a78dc89af735ec5fd4c69956a31a25c5cab517152d2e6c28b4a990f36146434a69967e29a2636cd8918d930466c48c1095032cfc5404fab967e394a691cd851a45394659f8e509cff2d3c73f4a639b0a298a682cd851a0929ee5178a7a99fb28bc67e4de39802130a67ccac919f133165648cc499eb3a4c67a4cf19d2633c2677ce9319dd33ae6c48cea99d336246744b3198020082673cab519cd3b165a783a4998736246614ce39b12338a669cc1919a528365068a3f173d28367fb89cd1932145c6058bab14c2388c6a18a13141a15147628b3308de18342d88cab14b6116480789b50f2208940868c4316623e4c5cc8de316b63ecc7d58e8118be369c62b8e71179d3b166c4898911f233aa5cecb3f1e11296652c8a729a8728f45cf4f1f9b120ddc6714f75967e2b0c5158107164a29ac7798ac71eea2fec5a48f1f159e350c5ce4f759eea2fec4e68bbb0a2e302c5d58a61158e2a7c4aa8ec51af6362c5cf89e713122a247478b5517463efc2a28b8f1df22bdc321832516e230d47468ff71df2190c4b28b171ed62fb456e8da11d313a367468ae7162632c45288d609d1b2d3c717902f165211647468b7d17c93dd65fd89b3153e3dd25ceca6d169a290c62a4d43959226444c68a9b001a350a5f2cd4709922f925edc9cd146e368a5c9c4c914b528e622888271a993bbe51c8eee97af2dc45eb8459172534865ed8d20942328445fd4a2d939a154430a8a2c9a8f351c7fbcff7173a2fd455d8ca89d8b2fec5638ec494532bdc5bb4abb957628a45ac4bbf95da2efa654cb3f19523bcc5ce4d8b9b162f0a654cbf5173a32a44e68b3f16b21f5c7d48b811746395476e8eea99532cfc4e68b9d17ea2d647fb8b81174632a459f89cd17ea2e045d18b9d1c9e2d644b08fbd1dba3baa654cbcd1f3232a44c38e6b8cfa386456c8e6b002128a64e68ac1130e3b745394b9d973a27347fb8e791fba28a27fbc9cd1fee2fd45388e6d16b23e945ce8c3b13f228a2736c9cd14e23ebc5f78765104e3b7473689f49fef27347fb8f9317ea25345c08ba3156a27346348681179929c65fa8b81174629944e68bf51fee3e4c5c08ba3186e27dc538898b956a2fec54b89531ac62a7c4c586811ade339c76b8d2aa00f29745e14ce59d26125467249bf939a25944b48c4693731ddc4dc89bf136a28f45258b4d200e3c6c4a88c3116aa28dc15789b714da2fdc5258b531c5a0ab44d28ca319da015477250079c5a161464c49a59b0a167c1ae8a6299db2fec6c284f3055a2eec52d84c90dd6363441f8ced134a14445318ca30f9621dc5e549e19e362d32724cd85159639225c9cb9313c2332a5f8c82715fe2fc46894f6f945e2a547b74b6397f6253445d8a9716c52e1659f845b1709348658b8d2097db2fec5f68e2299db306452d880519d93e7e54d8f9e9ddb3bb45fd4d8b99ee30c262ecd8918b933de5fb8b52975b27345d64f59939a2fec7d989871eb23e4a6c2c32717f536263d08bfa980321b45fd4ac984c22fea60cc6d717f52d3e1f88bfa9d2703345fd4b3f91ae2fea517c1f717f52ad632f8bfa92bb257455a4d01888a27ac6804f1d8a8a3c724e3c12f01f200844e38e5293f728bc4fd4bc19782273459f86430b4214bc5414b3f9d7a244c4228c4e97830c9475e89131e9e3bfa7e8ca9501ce3f42707c98b0cbe339c6958d6f0e36383c6bd4a85939a12c42cc8bcc9f432a6c4a68fa0984315c45984cc197f621b41da8cc1001631946108933150a32045e08b3316762c6c4a48947167e25bc58f8b2712323a544ba8e9306d125d648c897509853fd65d18edd171d31565fd88d7186229747158b529d172eec28b4bf794862d5a786cf0d17ed3cde55b8f36981330245fb4e899d122fda7cdc20d1f353ca603b8f28970b2b0c72a4ecd8b1a3b343ae891894cb2fec32f89cd186e31045ad8a6518f9259e4b38b849a43018c6904bf197e23a2a7bdc0631c5d29ce7d78caf17de353a6fcc6890dfe2a0a532cfe51f2536862f28ed89ce32fec46b8ca898972a245f48c4b18222d4a7dbcbfb11ae2b044428e54954f2a5405b807712a635ba647c2ad064e175c0148abf191e2a9c682495192a22fda6a7c9c91396353a724cac316952b7656e8adb14dd27762378cc2936b2fdc7868b4d14da26d46184b9f973e3bfa663c615173e3bfa7d2cbfb11ae3e92745c9cb13923a2c663845113ba28143218e4893f32bf456c89f9160a2b842a288271f563edc321832517de39c40058da11a1e292c6d24dbd939a27dc620894d0cbe31a25fdcbfb1b7a2f445328bfb1b7a2f446fc8a731ef61aa432e8a9f08e62fdc62a8ff5169e2b2c60c89b3159225246008ac5152a170c03e8d891b0a33dc6c58ab5200e164467d4a7394e62e72600cd471ef6240c60c847317f62fdc62a8dbd17a237e46008e3906fa2edc71d8cdb176a0fb402a8c0d1f123e4c5398c9e9c772fec6de8bd11bf238e41be8bb7180238ec61b8ba314e6371271dcc7d16b63dec4818bfb1b7a2f444a48c011c720df45db8bbb0a2e302c5d58a6114e638ec7718f931cee39145b880112031) (q (ReplayFast.packedGroup 6 0x29b44da8aed16ce3ff452f4b63976e0df461b8b5b16c62edc1be8c0308b22dc400886431f32254c75d8e8f151230dc4e7901914262ccc1c283ed1ed6296c52f8bcb100a2a646368077189631f480385c91ea92d8e55a8f929b7b2f3c7c94fd1986e2d6c7e88b4f1b7a2ed422c8b6318fa3fc47c9870d201e34cc4f48f291f31403e22c8545201d2d8e61b8b5b16c63e4c65789611f3136f661b8b5b1e4e31f46de8bfb195e3e4a6deceed1f313f467e88bbb186e36f463e8a951dd636f46808f5913ee2992775cbb511163bac62b8b1f0416358c4f5888b152a25b44e68c5b156e32226b1cf9912a601dc6b18cfd165218cc55b8ba11a2628fc5bf8bef1fd20ad46104dbd986e2d6c7e38f93131627344a68c6897f736f45fd4f599f3230dc5ad8d0113163e4a58fca95163e2a7c61b8b5b1f263d644a68fe5150a383c4e64ff19fca3fc44e64fd1986e2d6c7e88b4f17da2d8c7c989611fa230dc5ad8b4f16c63e4c3868bed08b215147cc89e9201e34ca4b0c70d08b2151461b89611e52310463e84511eaa3ebc76a8b710e02004480c4b6392aa2d8c41c8f0297db2d3c4aa8c3716b62ed45f683bb18fa3cec7d78bef0eca190c6cb8bdd104e12541dd89550a8a32bc3868a731f3211447cb8f5514722efc45d8ed914262cec5958ec515b633944d789b314322d0452f8d8b1c5e32145cf837d181a1bac4ba4f3b9f26262c781cf0313993f4661b8b5b1fa227dc7cc8f3b1f8e262c7c94f3b93ee3e6461b8b5b18fa3cec680898b1f253cee4fb8f9900ee2a5c61b8b5b176a222c4c58cfd1f262adc4f58c889fa315145dd8c371d1e310475d89ed1fa2310461b8b5b14e63e4c3778f3a9fa331f465b8a6501ce315c105870d1a022ed44458fd114f62d6458e8a29064a2dc46f0801116562dd462189dd14be18241be8f05181934061058545201e340279dc94d1e7532de61b8c7d196e39c46204eeb986e31f45608a9518b63bac7654cb7986e31f44b78ac11dd632da4eeca8913ba279a5abcbd114ba3d0c5ab4c2186de290c01e4de39a8e378a663c3d314c5378e6f18a8913ba279a6f1c9e7131e26345068de312a137464c28c871ba1277646e846f19d226b46c584f313b92dde4a88a8911ba27fc6c58c4b1c0e3e141568985069a321c6b14de388de378a73cc9cb13922bec73c8fdd16ee2f746a84a0d8b4214bc7864de38b3e378a5e7cbcf141a279c4f0c6890dfe26d26fccd5d1602275c6fc8642956b2ad450689e7179e2d3c4f08b330eda226c6558a5b198e04341128c2117323af24f0cab5193228344f3894d1e06262c4e68ba3170227844a6845b19cd27866a38c56956b2ad450689e71a8e20e45b1894d1e0627345d18b8117b228344f38bcf18ae2e7c51b89e11fd22ca46e44a0d8c1a2534781898b139a2e8c5c08bcf173e23e46618c6d204233ac01788dd134628344c18dcf131e2634598845b187e14bc2d08f0c9b9f2534781898b139a2e8c5c08bcf1292251c5448dcf14da271c4a68f031292262c4a3896b095a2a246c58db91ada2f3c5a48e571536365431f8d629b2b2a6c4a68a9f19ce20a422d81131b2a0a3c4ae86b51a61271e6c5852f187e116c4e34c3f98ae328c64c8585187d2f3e4a88bcf12a23dbc599876d1072226c7618b85129a2f6c4a68c691d0228ec5c28ac91776296c77282af17323c725edcca318d22b22761ccab169e3a0452d810d044a30845cc8f1c9edf2534781898b12a22e146a38ef115923dbc7618bab1d2226645ed4bcf93ce183462fc8f90bc6330a67aca9b159e33e25edcd5d1c8a190c5dd8951173e2f6c4d38ca319ea32644e98bcb1ed72c5c7b54cf59a523ff46d249a786ba167c4d289a719e93a063bb8b9e9a8f3d4c0ae807f1e1a2d325e6c2fb1f1e2f343214ec3931625347818afb1de22eac57f8e909593145c6058bab1ede262c4e68e9117462e0462b8ac91c8b209c7228d5d85f62e7a564c643179b057403f8a829e071bbc7814c03803a2e7a6c4ca971ac62a7c6e283a11c1d30065cf8fe912a13ece22c8ca30a2e302c5d58a61041625247718f931f66315c5608e71188e221465b4a2f9f2639c46234f9d88b23e72796ca611b4e39c47968885188d3fde7788ef314fd2fb65f68ff69fa328bc7e84e0f9c1e2fea7d0cfa117f525d660089749c473fdc5fd8adb10da388c43688bb0985388e7118bcb0566130a766cc011d992a9e5538bfa94572cfc5154dd19ba22fea794cf2917f527766c489dc991f323c5fd4e079b12381a625cd8918953bce59f8ef293e72cfc4f94d859b0a300a4e6c9cd179938ae59f8e2a9d2b300474a4c91967e32425b3cb6717f5274e56489d2a0433624810500f939a403a4b3c9cd12cd2f8659f8f08939f27344e78be092c727344b14f859b0a3e127ebc9cd139e3f5a783c9cd1e0d3cde59f8f369f2336247c84e939d2635724ffcd8913fd3c2e4e68f0a94cf299c5fd4fb3939a3eca791cd891e45267e59f899e95332a645fd500d939a403255acab51d85400e55a90029fcb2ad47f24eb7939a3ada7f8cff117f5311e4e68c469e833d045fd4f279e4e2fea7b4cd891ed13c1660c8f049e772ad479d4f399e722fea781cab51e053d0e7a18bfa9e5b2cfc7964e7d9b0a39f26b1cd6317f5360e6c18bfa9adf35bc5fd4cbd997a351a535cb3f14d532de59f8cb6969f) (ReplayFast.packedGroup 6 0x317c7b58a5b16660af46844c65935e150c6744f6d95ee00741158f6d1f9530865e78f930416351c4f3895118be2ccc73c8c21056a319480c4cf9931a264456787cb19f22ab46914d479a8e3c6c4c8898d13c2254467a8d4712d23fdc6788c0b0a2e328c51b8b9e99eb33d45cf8e8117962b3c3e58cf9155a2d2a740cba31d022eec6e28517170a3dd460581350b0a2eac4df8f930a3e27ac5eb801114e93dd67ba8b4e99eb26344c88cf1176a2f2c3e58cf4946f3a0451b8f6b0c863be24b4cba31e362eac4df896912ca351c6788b81179e3e4c6ae8fb31e1a3c6c6a18a4b1aba264c4c68cf10e1a26743218b9916e20abc0088b9516ea2e7c7b58e2f176a32ac5948b931cfd3c36786870d133a29645cc8b711d220abc008807d17c22e545ba8e951b8a315c5c98c989e372e8c6a38cf117022d3478d89b714a629a462b8ca3136a2e8c6788d4717022d3478d89b71bc6294c5348c571946326451d8e8115d213947b58b9e936b26d45258a4f173e1ddc51e8c990b0a34a409a8fc509ca3b9435d831517f129a64a88b4d170a31546488be114d2311c7488a591f25294e6f189b7169a3c6c6a38cf11756302c778851718aa328c64c8a531d0204d451d8cc909ca3dac5cf4de3969a3c6c4a88d471bc62eac6058ef10a2e2b0c62a8bbb17ee2f2c56587cb1695378e6a38b4d1e3626dc6f18a3b12a230c46788e6b1776328c5e58e81026a287455f8ef90c862e641578fd7173e26e45a94a1d8f962b3c5a54e6b97462e0428b8c57170a32445f0899f14d2311c7488b8f1292251c7c989c9139639ac5438a1c9bc72e8c4a88b81169e32645e58c57159e1f2c5618b4a936f2e8c5a68f1b12a22a246a38b81136e362c7158dc518ae378c6788ca31aba25444db8a6d1a863c743218f6b173d378e4e98bca9ef72c5c7bd4cf199e2279c6f188dd0d3626bc6744cf193c2378c24a895106ba167c1dd8cf09ca32b0c728817b19c5378e5d18b811bc62e7c4e682fb198225447228af704563be41928c351cfa2e8c5cf89cd05f6391477c8b99055e0c9461a822b15ee33044a88a371bc6291c5318b9f139a0bec7228ef91732291c1928c3504562bdc660895115863e645158cbd164a2d1c4d24a639b8a2edc5e5840d14c60ab45a386030df626d45a98cc9137a2ccc74a8be894c72544206835d14c539f65a78c99176e315c73e8b25145539f64d28b47968e02c469387eb177939165d18cc112a22e7c4e682fb1bc639145cc8e7d148e304c55f8f9898272f2c5dd8dc50a2e3bcc5c74e7d9746378c5c08c990a2e315c7798b8e9c8b2e8c6f18b811c8a2e8c6f18cc112a22afc1ae8b9f139a0bec2cf8e7d1f323fdc5318d23171e2eac1568acb0a2e304c6c58bbb1c922f845448bcb16263a62722cc990a2e315c7798b8e9c93267c7248a7f14da2f845d58e451d312afe5d18ac3157e304c5c74cc193c227327cccacf081a2d2a634c0fd1b1527364f388dd11f211bc6614e8f87a6298a6a8c9c913963542745ca611d162eaa5adcc131e0d2e8e5d18c369d173a2c6054c37986e2d6c7478f93131627344a68c689d1f3a3c7cc8cc115fa38647cc4cc199823aea57ecf991d1e2bf431b8939035a2da46878c6b18fa3aec56c89e91cce293c5244c7d82d63a3a7cccf991d1e3ccc61b8c7d158a01f454a4f999f3225b44e68c3716b6259c7c9894d0c1a2e2a7cccc3716b6259c7c9898b1f31259e7478b1b12cd3a3e7478fd1176e0df45448adb196e30dc63e8b63169a3ca462b8ca31116277454a8ac51e36401a794cf29186e2d6c7e88bb706fa2f3c7c98adb18fa2d8c7478a891d2632ac699801116e2267475c8a291682401c5ac807d198d34ce4f5820b1a652a5654a8cfd18b601dc4e64e939fa22edc1be8b9f186e2d6c5e78f9304162b6c63e8e8f1116277451b8d5d133a2e645b882af00222e5452d841b0a223a4c6778b2918013ca67478fd1176e0df45448c3715b631f479489cd01ce3b348038b4d174a3c6c52f4d338e1a34ca56dcfd1176e0df47478a8915b6401c7858b4d174a3c6c52f4ba58a8623e45d289af0a863da256dcfd1176e0df47478ee91e1630dc5ad89b713a629b45e58adb1a2e2d045898ab51f2619f457f8f7f14e62fbc228876514f9345e7e88f0b176e0df44e98bcb15b63a3c54489b71b160ab45318b3b0c262ef446f8aff1a2e1d945f78fae96272b6c589859312ee3d7413587e302be3482785cfd11e162d8c6558bb706fa30dc5ad8e8f1a6a3e4c52c89b519021a244ee4c81986e2d6c4138faf17de1d9469a8f9314e6320459d84511db22dc40088caf20322ccc5db837d1d1e2d346188a5916a63e645cc82af15122ddc52f8d5d172a296c3758e229a6b2edc5e7837c9e173f445db837d186e2d6c7e38bcf1f252d8e7e88bb706fa2d8c5cf4ba598da362a766c9b700fa3b346c54b6396c63f445db837d174a147c4f48f0a974b30dc5ad8bcf1f252d8e75d8fd1176e0df461b8b5b16c62e9449c8bcf1f26147c20a8c4b1a692e965b18f9912a63a3c7e88bb706fa2a2461b8b5b179e3e4c6258ba5035a2a9c5b18fae954f31f403b8aa71532362c5368bcb1a863dac5a08a2d1b0a401a625cb331d1e3f445db837d15120e141f68a5b14be20146368c4b1d72401a5b1cfd10c863a3c5db837d1512300c5b18a3f0b0a2dcc6948e2f200e))) (q (ReplayFast.packedGroup 6 0x30c41ae8d8516962d4c5658bf69ed73dac4e98c5e935f26bc5a48bcd17a230c45ab8a431dce26924d7c9af0d3622ac6744eb5935e3ad2530cbbb0a2e302c6e28bb7175629845da8e791dda2e0c5308bb5152e262c03b8bc697072e0c7c989a78eda269a54bca971dda33f44c58bc79cf23e4c5e38c3b1b4d33f65628cfc94c3272c4e48c070c8628140b5900c99fb0e9c67e4eed9dda2984386854504162eb47e58dc514ba272c4e48bbb0a2e2f647798b8f15ee28a4321832516c2281461a8ddf05d20d847918a551a4e32d46f08bd118123bbc51a8e5d15ce2b947df8a4f1b461c8c45188411a3240ba776cbad1776145c5a78eed13d637147798b8f15ee3222776c9cb13922eb45dd85171b8a3bcc5c78eed1f5e190c76e8a0494c315145d68fcb1b8a272c4e48bbb0a2e3bcc5308b8f15fe209c7d785e50c860c945f78a05186a377c3b283b505d23b547c18d2714a228d471f4a5594a229546934fcb9b8a3f2c1058b01139627242a28eb90c860c945f78a050eca30d45dd851718162eac7798b8f05d20d847968d271e462a0c5288bd118622d4c07e8b3f12de3c247cd8e529f973f2c6e24f239e46303434a8de1021a31745da4fcb9392272c5808bb71f96190c5028bef0eca0c9461a85451776145c508882708a23cb47798b8e9e5b0ba4693880f1f0528465dd851718162eac5db8a111e592a0e34486ff15053f2e2a28faf1f963c9c5da494d929a2f747d7494d929a3cb67968f9294c32edc5d68dc514c228447c94eed976e2eb46e28a61129a3e4a537c8dd17a13c9e7938eed14dd29865dd851718162eac5308da71f6e3b1a508c955142229bc56085231e812536533894d174629ba5d6cbad141a3a225dbcbb71d152e8e5db8d89174537165db8dc5174525264a48ee298bf317c65e4b4f976e2d3a5ddcbb71775303662f8c0c976b2edc5da4b8f971e2e8a5d6cbad1682353c5d68b4102d62bec4eb8bef00162ee26a7cd4f17de3e3a5d6cbad176e2d3c79989af11f2338a5d6ce7917b22edc5938bbb0a2e3ccc47c8cc318162eac5d68bb71e6605ac237900d17692eb66a78bad17de3eba5d6cbb718be2eec28b8bad12c63ada5dbcbb718bf317c1be4bdd9dba2f746a84c5f98be26fc7788bab1b7a33c45c08ca3177635746328f1d08b2190c5cc83e31a8e279c4d68ceb166616c452d810d199616145cf49ad98ca26b45368d29173d33ae67489a119d526fe6788b81194635744df899f188e2eac53f8ef91a8e279c6328be11292251c5ee832504562eec62f8bcf08b234047c98c91131e264c74285e51f6a296c2d88653199e334c58c8b2b1a99333e60c8cce99232f846488a89150236e46b58c951c4217946158fb514b616c43298c6d1b1603f46c88c19138936463758d90988f32446788b81194631946a389e71b7a2a245408c47179e3a3a6deccf11702328c6328d011b792e065d18c5f1702315c7e38a891cd6254428b899f171e302c5d58c9118ca2f3c6fc89e71502311c5ad8f93150e29ca540ca81041a2abc7d58f3918d13f1e5d1851718162eac62f8b8118ae31946de8fc7173a3a62735cba30a2e302c5d58c5f1702315c6328be1195639aa6aecba318be31945c08cf116823574601898913ce328c4a8851718ae2f8462a8c0b169a2eac655ce991f8e36f24dfcbd918c936f64df8dbc9313244c5cf4c6598be2e8c6a389e7170233c46328989135e2e7c6558b4f19322edc28b8c5718062b0c5d18c371a8e279c63289af1932145c6058bab1702315c4d68a6b1746351c4f38c65135e326428b8c0b169233c46558bab1702315c5a78b9f131226444c68c01165221dc5e58b9d198a3a6459d8bf094d72a246c58ef314d603f45608fab04f2116c1068c471d223e4c7fa8a72958725442f18a2b15863c7462a8ef3164a190c1928b4d171e3dac61a8f3704562d1a632cba3170233c46328cab169e326428b8c57181639445d5895113e62e8c728895118162eac7798b8f19222f8478f85c909da3a445e5820d12a62a6278fcd4713ce39444a88c0316023be478f8bef0c822f0c6188b511dd22eda4f9ca89173a3a642e48bf09e3f3c7c6718ce91b1605ec4f98d830aaa3eaa774cd4713ce3ba447c89a3161e34746b8829516a62ef407e80e11b1939466a389e70bc639425adcc9117c23a4264acc951b4e32445ad4c659a8e31944f34c5f98be3d3c5068b4c98cb31944d0902098bf254462f8cf91776145c6058bab191e26fc6788bb5169e2f3c6808f92991f2e8c67c8bbb0a2e33c45da8d4713ce25442f18a89191e34144a84c8f969e292c6474cf999f22a246a389e712a2178c6478985135a362c7c282e1055a304405384810856321c6b78d8d18422edc6a389e71512323c4d68d8b1f0a184c5de87cb17962cec5cf8d0519e2328c64c858518063e42610c8970a2e302c5d58c471841323e6a38eb513cd292e4c489ad14da362c5cf8a4b191e16147b68b8e9a0b351c4f389af1d69315662a8e51135a2fda5a3cb4717962b3c6824e8f9a023e4a62fcd4713ce26bc75a4cf992a2351c4f385e319f22f2c5db8cf118be302c28b8ca31d1e33c460585171946351c4f385e319f22f2c75a8b9f13122c5c43b8f6c9d1f29fc7478b3b0c262ef46018c65193209b47c88d471d6a279a62fcbab137e30827c8cd4713ce178c4c48b9f1f22) (q (ReplayFast.packedGroup 4 0x2e845e08a5d135e29845e68bc114ba27fc57d8bbb0a2e3c1c5a78a3f167a27ec3218d13134e2b144a44a3f94c228fc5518bcd1fba2eec28b8f071f1e190c7bd8c5f1f423e4c5628da697432e847a98a5ea00f401c77f4b3d94c2297459e888318be103418d8f9e93ff0d744ff8c311c0e0ab46088dd11f09401e803835d179a2f4447c8cc2a00f2f044ca900717422f345e88a6f11f2330e2378cc29ec73d8c6e28b491332301c3218b051b462f3400e8eb516ae28f47b54b05960a2984603864315c22d3c4f68da3147e367c23a900c9ec73d8c4cc8dc5097a3c741928bcd189d3d8e7b18dc5178229745e888f920413d8e5a789991b8a2bec6038bc10c862fbc52e8da300163d8c6948c511b4925b64b68a60960b2c14530ca61164e1c342a28a9f158e27ac4aa820b139627247768e2b16922eec28b8a2b1de629dc5db8b25020e2e3c5da8a0b18ba35ec57b8a29133226cc32183251862281461a8ba91bbe2f441b08d2d1a4e309c6f087751cb927ae1058b4f0a8a1c344f58bb79776145c7798b8f15ee318a593cb271776145c7798c0b171e2edc5d5894c94ef151422c89cb13923bb45a48bbb0a2e28ac7798b25171e2bdc53b8643064a2dc45028c351bbe0ed41b08d271f3a37846aa8a570e463972618ccf718612b16562859f17a2) (ReplayFast.packedGroup 2 0x96d14c2371410585451776145c38689e91de62e3c57b8c6292db25b45308dc51f5e2fbc3b2882715b22eec28b8ef313ea2e3a4b6cbbb0a2e25b46058baa92db25b46e28bbb0a2e3c1c5178da71d22400c7c94a2f9b8a25b45338a2e9b8b37147b18bb5178226548038a5d13fe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x20004040100000000040182010000008100040482000000040401800400000120 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x20004040100000000040182010000008100040482000000040401800400000120 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  exact peel_all [5,8,34,47,48,58,66,97,103,106,114,128,135,160,169,175,176,186,224,234,242,257] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b4,b17,b23,b24,b29,b33,b48,b51,b53,b57,b64,b67,b80,b84,b87,b88,b93,b112,b117,b121,b128]) rfl
