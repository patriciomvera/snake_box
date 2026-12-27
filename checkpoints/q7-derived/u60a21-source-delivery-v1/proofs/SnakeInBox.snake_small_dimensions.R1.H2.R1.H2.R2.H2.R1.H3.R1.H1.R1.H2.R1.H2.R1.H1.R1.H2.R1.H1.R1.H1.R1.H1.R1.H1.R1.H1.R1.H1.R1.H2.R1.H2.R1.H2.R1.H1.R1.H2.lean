import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 58384705)) (leaf 67627683438675)) (.fork (leaf 4530727) (leaf 476665144109))) (.fork (.fork (leaf 28039358603267) (leaf 117110136316053)) (.fork (leaf 68727329169461) (leaf 4440477)))) (.fork (.fork (.fork (leaf 54225993848) (leaf 53582199)) (.fork (leaf 18143888236565) (leaf 127008962797667))) (.fork (.fork (leaf 57056031) (leaf 114912858316945)) (.fork (leaf 132505178546321) (leaf 141304358772959))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 871577492225609516479219892256)) (leaf 841863303177095435342177665044)) (.fork (leaf 66527500738601) (leaf 911196409186092210184164016176))) (.fork (.fork (leaf 43756789853) (leaf 99513654485043)) (.fork (leaf 68726792233005) (leaf 87421577420827)))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 56351433)) (.fork (leaf 4243835) (leaf 55974555))) (.fork (.fork (leaf 54663675) (leaf 4276531)) (.fork (leaf 127008023060679) (leaf 88521357615247))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(monoC true 5 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [111, 112, 127, 128] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 51129505521691)) (leaf 101717107974313)) (.fork (leaf 99516339658901) (leaf 54893079))) (.fork (.fork (leaf 435992208065) (leaf 1010224360840251973481186525208)) (.fork (leaf 138004481663099) (leaf 61027123585067)))) (.fork (.fork (.fork (leaf 4399639) (leaf 72018749874179)) (.fork (leaf 1030033819615609698666218127392) (leaf 141303419314385))) (.fork (.fork (leaf 53565813) (leaf 134702322573365)) (.fork (leaf 911196408632676376074215096368) (leaf 55040553))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 140204577906811)) (leaf 56138415)) (.fork (leaf 129207986053219) (leaf 4465183))) (.fork (.fork (leaf 4374827) (leaf 110512261177481)) (.fork (leaf 138005018599603) (leaf 67627817787491)))) (.fork (.fork (.fork (leaf 455724622579) (leaf 136905641074869)) (.fork (leaf 101716973658265) (leaf 451026428647))) (.fork (.fork (leaf 4473321) (leaf 767577834835439091427274178582)) (.fork (leaf 4407743) (leaf 123705863938201))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩,⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [116, 128, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 112713163448397)) (leaf 1188499817268446144018875940960)) (.fork (leaf 137997233119323) (leaf 66528440148023))) (.fork (.fork (leaf 97318390046765) (leaf 88521357615255)) (.fork (leaf 56531679) (leaf 443375084243)))) (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 139104127393965)) (.fork (leaf 70927023611969) (leaf 100615985504407))) (.fork (.fork (leaf 35738356211743) (leaf 871577492225609515379708264480)) (.fork (leaf 98416693764227) (leaf 34636696870927))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 112705378295877)) (leaf 91819355463811)) (.fork (leaf 132503030833297) (leaf 460154348287))) (.fork (.fork (leaf 4571523) (leaf 4358465)) (.fork (leaf 4301323) (leaf 4292989)))) (.fork (.fork (.fork (leaf 54139323) (leaf 891386950410734484999266435112)) (.fork (leaf 138003407855771) (leaf 39058595863))) (.fork (.fork (leaf 92918464454791) (leaf 58384657)) (.fork (leaf 53332555767885) (leaf 443777786579))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(incC true 8 16 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60, 36, 20, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70927023824959) (leaf 54499815)) (leaf 4571547)) (.fork (leaf 56187573) (leaf 116008879808643))) (.fork (.fork (leaf 56367819) (leaf 66524279119913)) (.fork (leaf 4571527) (leaf 97318390276241)))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 110510650499207)) (.fork (leaf 935920755438411884356153589818) (leaf 127004935774343))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 4424081)) (.fork (leaf 45501833335) (leaf 117110136348821))))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 74225826193411)) (.fork (leaf 437334549187) (leaf 66524816023605))) (.fork (.fork (leaf 49796268086) (leaf 80823165411331)) (.fork (leaf 4587977) (leaf 2163392811492445440261135065858036871672676356)))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 48185458718)) (.fork (leaf 52883652708) (leaf 85222151577731))) (.fork (.fork (leaf 58203051) (leaf 1010224359954776731096469012504)) (.fork (leaf 130304007577645) (leaf 29139004465157))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 118207768879239)) (leaf 141304224555201)) (.fork (leaf 48051224604) (leaf 4473271))) (.fork (.fork (leaf 54696447) (leaf 139103053717709)) (.fork (leaf 1129071441495703231432567619656) (leaf 56154801)))) (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 67626341195803)) (.fork (leaf 4473335) (leaf 58384687))) (.fork (.fork (leaf 18143082831881) (leaf 70926889590897)) (.fork (leaf 58384717) (leaf 123708011454617))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 473711993635)) (leaf 452368769771)) (.fork (leaf 4588017) (leaf 26941189365801))) (.fork (.fork (leaf 25841275035655) (leaf 4473289)) (.fork (leaf 54303183) (leaf 4227369)))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 62128917192781)) (.fork (leaf 57729259741193) (leaf 95118293082253))) (.fork (.fork (leaf 453979579121) (leaf 463107498759)) (.fork (leaf 4530727) (leaf 26940249612297))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(endC h 22 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(endC h 37 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 24] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 4260113)) (leaf 134705544077493)) (.fork (leaf 4571549) (leaf 4243797))) (.fork (.fork (leaf 62125695672337) (leaf 475322802985)) (.fork (leaf 24740152582149) (leaf 66524279136309)))) (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 55433817)) (.fork (leaf 101716972740661) (leaf 140200686117023))) (.fork (.fork (leaf 67626206978075) (leaf 121506840682651)) (.fork (leaf 123710025179351) (leaf 58384737))))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 671)) (.fork (leaf 1158785629363652716749034520660) (leaf 455858856691))) (.fork (.fork (leaf 139105067229307) (leaf 4243789)) (.fork (leaf 68725718556749) (leaf 16084304263614980227)))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 4538755)) (.fork (leaf 141302345244833) (leaf 26))) (.fork (.fork (leaf 70927023349823) (leaf 4334095)) (.fork (leaf 4588001) (leaf 4465183))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(monoC true 15 6 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 4276569)) (leaf 4399639)) (.fork (leaf 44) (leaf 38521659407))) (.fork (.fork (leaf 55450203) (leaf 698225385127853240133640929290)) (.fork (leaf 792339658304644129070137081888) (leaf 57990033)))) (.fork (.fork (.fork (leaf 4538825) (leaf 792339655980340863884071403552)) (.fork (leaf 136901614297269) (leaf 92919001391241))) (.fork (.fork (leaf 807196751205662003570263212038) (leaf 442032743119)) (.fork (leaf 965653078595662189055595044870) (leaf 1109271653573455062323789299776))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 49259331630)) (leaf 4210991)) (.fork (leaf 4456905) (leaf 1143923699357457876775989264462))) (.fork (.fork (leaf 55530505183301) (leaf 70927023825007)) (.fork (leaf 668530540958600925356459376646) (leaf 625)))) (.fork (.fork (.fork (leaf 4506029) (leaf 4555191)) (.fork (leaf 747768374289135386171611070478) (leaf 1109252612881106658073752371264))) (.fork (.fork (leaf 469013799703) (leaf 55417431)) (.fork (leaf 136904835801289) (leaf 643))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 15 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (missingC h 22 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(monoC true 15 5 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 85218258296859)) (leaf 990414901474535384244131266576)) (.fork (leaf 58022805) (leaf 123709890863261))) (.fork (.fork (leaf 100616656707719) (leaf 471966950177)) (.fork (leaf 122606352326811) (leaf 119311307448473)))) (.fork (.fork (.fork (leaf 601) (leaf 57269049)) (.fork (leaf 130) (leaf 70927023743041))) (.fork (.fork (leaf 4374801) (leaf 58384765)) (.fork (leaf 58006419) (leaf 4505991))))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 455590388467)) (.fork (leaf 57416523) (leaf 4342045))) (.fork (.fork (leaf 40132468775) (leaf 56498907)) (.fork (leaf 4391267) (leaf 58219437)))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 172)) (.fork (leaf 35737953558581) (leaf 4374837))) (.fork (.fork (leaf 55528894341157) (leaf 54319569)) (.fork (leaf 4210999) (leaf 54843921))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(incC true 27 55 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩,⟨(monoC true 29 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(incC true 16 32 6 (by decide +kernel))⟩,⟨(monoC true 26 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 1158785629363652716749034913876)) (leaf 122608365592731)) (.fork (leaf 464852542219) (leaf 132506789404873))) (.fork (.fork (leaf 4227393) (leaf 69825498701855)) (.fork (leaf 123709622493385) (leaf 70926621089889)))) (.fork (.fork (.fork (leaf 4407735) (leaf 40133315338247)) (.fork (leaf 4538777) (leaf 132506252353741))) (.fork (.fork (leaf 4391273) (leaf 478410187567)) (.fork (leaf 48934106603603) (leaf 30239724216359))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 33538661785629)) (leaf 4325755)) (.fork (leaf 641) (leaf 467671458581))) (.fork (.fork (leaf 94018647187587) (leaf 4440451)) (.fork (leaf 139100905971885) (leaf 4538849)))) (.fork (.fork (.fork (leaf 467537224469) (leaf 54335955)) (.fork (leaf 55530505150469) (leaf 101717107974297))) (.fork (.fork (leaf 4292909) (leaf 62129856700463)) (.fork (leaf 639) (leaf 86322064891931))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 5 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 87421711769627)) (leaf 4456927)) (.fork (leaf 53008689) (leaf 4211027))) (.fork (.fork (leaf 57285435) (leaf 681)) (.fork (leaf 940910596906454227163330347068) (leaf 66528037642341)))) (.fork (.fork (.fork (leaf 95119231787051) (leaf 4309293)) (.fork (leaf 99517816021045) (leaf 138004750229731))) (.fork (.fork (leaf 57465681) (leaf 134702322065461)) (.fork (leaf 57088803) (leaf 1247920940039705221737177874552))))) (.fork (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 4555257)) (leaf 136901614280857)) (.fork (leaf 137997098901619) (leaf 66527500738633))) (.fork (.fork (leaf 122) (leaf 130305886822477)) (.fork (leaf 57645927) (leaf 469148033815)))) (.fork (.fork (.fork (leaf 42817151055) (leaf 68725718491165)) (.fork (leaf 665) (leaf 1049828770395719859609753681960))) (.fork (.fork (leaf 461496689413) (leaf 53188935)) (.fork (leaf 46843117578) (leaf 22541666164741))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 25 9 (by decide)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(incC true 25 50 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(monoC true 3 1 (by decide))⟩,⟨(carry (missingC h 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 1228113899115955198962762645616)) (leaf 114912858317001)) (.fork (leaf 1049843277800734667185862017064) (leaf 4440499))) (.fork (.fork (leaf 51809779796) (leaf 141304358969537)) (.fork (leaf 1104319288879598739917588643902) (leaf 62127843434573)))) (.fork (.fork (.fork (leaf 4473219) (leaf 125909315919971)) (.fork (leaf 70926621089897) (leaf 42280214599))) (.fork (.fork (leaf 4440533) (leaf 35738221977645)) (.fork (leaf 134702322458677) (leaf 4522395))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 4489665)) (leaf 911196409186092209084383756336)) (.fork (leaf 4432411) (leaf 679))) (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 58384695)) (.fork (leaf 54494462076) (leaf 454113813233)))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 136904835915977)) (.fork (leaf 57039645) (leaf 78624276406403))) (.fork (.fork (leaf 53330676293661) (leaf 4227453)) (.fork (leaf 955748349207967563039883952259) (leaf 4555261))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 4555255)) (leaf 1109271653573455062324326301760)) (.fork (leaf 113809185431687) (leaf 4374793))) (.fork (.fork (leaf 62127843418129) (leaf 138005152948451)) (.fork (leaf 35736342732817) (leaf 1267728283084220674327277469824)))) (.fork (.fork (.fork (leaf 452503003883) (leaf 121510062301261)) (.fork (leaf 4424105) (leaf 7147429601283))) (.fork (.fork (leaf 120407060602907) (leaf 4522489)) (.fork (leaf 443509318355) (leaf 5021876))))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 34637770743823)) (.fork (leaf 68727597867061) (leaf 132504104607917))) (.fork (.fork (leaf 55220799) (leaf 138004481728683)) (.fork (leaf 464718308107) (leaf 445120127705)))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 4309291)) (.fork (leaf 455456154355) (leaf 53332690001999))) (.fork (.fork (leaf 457201197817) (leaf 5014111)) (.fork (leaf 51944013910) (leaf 47380054034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 4 (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 14 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (missingC h 42 (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 110512261243017)) (leaf 4473241)) (.fork (leaf 990414902064898750246514917392) (leaf 440556167885))) (.fork (.fork (leaf 132505178579145) (leaf 53002939)) (.fork (leaf 132507057627309) (leaf 45099130993)))) (.fork (.fork (.fork (leaf 138005018599635) (leaf 4227357)) (.fork (leaf 11545476112387) (leaf 4391293))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 55990941)) (.fork (leaf 140204578857083) (leaf 577))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 585)) (leaf 599)) (.fork (leaf 57613155) (leaf 85218258280459))) (.fork (.fork (leaf 123708011454609) (leaf 4555199)) (.fork (leaf 99517413531813) (leaf 72019286745091)))) (.fork (.fork (.fork (leaf 673) (leaf 141304358985919)) (.fork (leaf 593) (leaf 1238016210762704572061983604852))) (.fork (.fork (leaf 4571573) (leaf 1104319288916514748262167855166)) (.fork (leaf 40134925950983) (leaf 4366867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87, 79, 127, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 1188490447982663666200514658400)) (leaf 99513654485013)) (.fork (leaf 35737416622125) (leaf 124808731320451))) (.fork (.fork (leaf 16079800114231795843) (leaf 55777923)) (.fork (leaf 767577834835439090877182820374) (leaf 123705863954585)))) (.fork (.fork (.fork (leaf 4407763) (leaf 41877512257)) (.fork (leaf 48856629288) (leaf 123709085573325))) (.fork (.fork (leaf 107211712913411) (leaf 4456897)) (.fork (leaf 56171187) (leaf 97318389293101))))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 727958917284696619459446849542)) (.fork (leaf 631) (leaf 1084492905179650891422031331382))) (.fork (.fork (leaf 4292987) (leaf 141303956119745)) (.fork (leaf 99509627953173) (leaf 461630923525)))) (.fork (.fork (.fork (leaf 53598585) (leaf 1109271653573446052925511303232)) (.fork (leaf 1059748007188411278803332268172) (leaf 124807791796355))) (.fork (.fork (leaf 4489679) (leaf 141304224751857)) (.fork (leaf 114912724066449) (leaf 120406926254107))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 7 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 99517815234611)) (leaf 85214231765019)) (.fork (leaf 117111747322053) (leaf 4505987))) (.fork (.fork (leaf 767577832769376733023948816406) (leaf 57730333745161)) (.fork (leaf 54532587) (leaf 4489645)))) (.fork (.fork (.fork (leaf 56728311) (leaf 4301323)) (.fork (leaf 112711552868493) (leaf 67627683438643))) (.fork (.fork (leaf 55614063) (leaf 4440565)) (.fork (leaf 35736342749201) (leaf 133606435217507))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 4456849)) (leaf 85218258313243)) (.fork (leaf 464449839883) (leaf 475188568873))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 100615582834823)) (.fork (leaf 53778831) (leaf 53221707)))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 85221614641283)) (.fork (leaf 85214231748619) (leaf 55531042054213))) (.fork (.fork (leaf 62125695672361) (leaf 4555189)) (.fork (leaf 120407194820635) (leaf 69827109511223))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [44, 52, 4] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 22 8 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(monoC true 3 3 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 136904835899561)) (leaf 1049843277800734667185996464168)) (.fork (leaf 4489725) (leaf 432904823479))) (.fork (.fork (leaf 70927023808577) (leaf 68725987057741)) (.fork (leaf 141304358772929) (leaf 4243741)))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 141304224751809)) (.fork (leaf 841863304062539150880236142612) (leaf 16084238292916330507))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 64328208916533)) (.fork (leaf 61026049810447) (leaf 35736342732825))))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 1084509830362490931463398277174)) (.fork (leaf 141303956250817) (leaf 56695539))) (.fork (.fork (leaf 112706183635021) (leaf 133)) (.fork (leaf 54876693) (leaf 457335431929)))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 742796666782183246296282071052)) (.fork (leaf 437603017411) (leaf 52642485))) (.fork (.fork (leaf 106113677861009) (leaf 1242968575345848894931856703606)) (.fork (leaf 436126442177) (leaf 137997098901595))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(incC true 17 35 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩,⟨(incC true 3 7 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 34637770743847)) (leaf 822024830477183337389646970892)) (.fork (leaf 4440475) (leaf 54628696190))) (.fork (.fork (leaf 141304358510783) (leaf 452771472107)) (.fork (leaf 57449295) (leaf 57072417)))) (.fork (.fork (.fork (leaf 55794309) (leaf 106113677910169)) (.fork (leaf 138004481728715) (leaf 54712833))) (.fork (.fork (leaf 70926889525313) (leaf 931005867666333557036501631032)) (.fork (leaf 137997233119347) (leaf 85221748859011))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 657)) (leaf 139105067163771)) (.fork (leaf 53823291506) (leaf 4538781))) (.fork (.fork (leaf 4407775) (leaf 136903761928345)) (.fork (leaf 1010224360840251973481320841240) (leaf 46574649350)))) (.fork (.fork (.fork (leaf 4489629) (leaf 106115691372703)) (.fork (leaf 4555201) (leaf 4260111))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 1129071441200555326253214793800)) (.fork (leaf 62129454227497) (leaf 62125695688749))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(monoC true 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 1129071441495734758279226654792)) (leaf 653)) (.fork (leaf 1079557465668652625655670014100) (leaf 4243755))) (.fork (.fork (leaf 114912723574861) (leaf 4342113)) (.fork (leaf 4227373) (leaf 127007486189767)))) (.fork (.fork (.fork (leaf 54860307) (leaf 97318390243373)) (.fork (leaf 473577759523) (leaf 141303956250849))) (.fork (.fork (leaf 88521357598865) (leaf 39192829977)) (.fork (leaf 4522397) (leaf 137996964618331))))) (.fork (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 841863304062557166928214392852)) (leaf 26939175854089)) (.fork (leaf 123709085556881) (leaf 118210990497927))) (.fork (.fork (leaf 58384741) (leaf 53401953)) (.fork (leaf 123705863938193) (leaf 105014032031887)))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 123705863905425)) (.fork (leaf 871577492225609516479488393248) (leaf 4473337))) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 84122371432583)) (.fork (leaf 133605897429091) (leaf 57629541))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 24] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(monoC true 4 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 57, 113, 121] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 66528305913909)) (leaf 445254361817)) (.fork (leaf 4243795) (leaf 472235418401))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 467805692693)) (.fork (leaf 4309265) (leaf 727958917284696616160911966214)))) (.fork (.fork (.fork (leaf 38118957065) (leaf 87421577486363)) (.fork (leaf 85214097530891) (leaf 100617327796375))) (.fork (.fork (leaf 44535523156041) (leaf 44025258081)) (.fork (leaf 55253571) (leaf 112706183602251))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 56924943)) (leaf 112713566560333)) (.fork (leaf 136904298930329) (leaf 4292961))) (.fork (.fork (leaf 4538779) (leaf 132505178579089)) (.fork (leaf 62129453998121) (leaf 114912724066501)))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 15976151900248694787)) (.fork (leaf 91818818592899) (leaf 762606125262424593148619816980))) (.fork (.fork (leaf 53205321) (leaf 4243757)) (.fork (leaf 136904298930377) (leaf 4268551))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 123709085573321)) (leaf 56892171)) (.fork (leaf 45636067449) (leaf 452637237995))) (.fork (.fork (leaf 54352341) (leaf 53746059)) (.fork (leaf 434515632827) (leaf 67626072694811)))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 435857973953)) (.fork (leaf 4497955) (leaf 478275953455))) (.fork (.fork (leaf 130307497500845) (leaf 139105066262651)) (.fork (leaf 87420906365063) (leaf 4440501))))) (.fork (.fork (.fork (.fork (leaf 44532435656713) (leaf 4440493)) (.fork (leaf 121509793800269) (leaf 13745036271621))) (.fork (.fork (leaf 4538769) (leaf 18143888236557)) (.fork (leaf 1015176725534081272640691126410) (leaf 985462537371051437238592258062)))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 55024167)) (.fork (leaf 100615985488007) (leaf 134702859460661))) (.fork (.fork (leaf 4334095) (leaf 56335047)) (.fork (leaf 4358525) (leaf 4309347))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 6 (by decide)),(monoC true 6 2 (by decide))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 40] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 633)) (leaf 138004616012003)) (.fork (leaf 127008828317795) (leaf 43354087511))) (.fork (.fork (leaf 4260137) (leaf 4473223)) (.fork (leaf 69826572574767) (leaf 44531361898505)))) (.fork (.fork (.fork (leaf 440421933773) (leaf 136903762026697)) (.fork (leaf 58399683) (leaf 72019286777859))) (.fork (.fork (leaf 136901614280873) (leaf 4227433)) (.fork (leaf 98) (leaf 4571571))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 103916265447477)) (leaf 103915996749877)) (.fork (leaf 88521223381137) (leaf 70926084087873))) (.fork (.fork (leaf 139104664330421) (leaf 56711925)) (.fork (leaf 4407759) (leaf 123709085556937)))) (.fork (.fork (.fork (leaf 460020114175) (leaf 476799378221)) (.fork (leaf 101716973494325) (leaf 441898509007))) (.fork (.fork (leaf 42334217707533) (leaf 4342033)) (.fork (leaf 123705863954577) (leaf 106115557138605))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 1105924)) (leaf 653673446877058986333161201670)) (.fork (leaf 57105189) (leaf 140204578791547))) (.fork (.fork (leaf 4325659) (leaf 4235779)) (.fork (leaf 615) (leaf 4489713)))) (.fork (.fork (.fork (leaf 154) (leaf 24740957888517)) (.fork (leaf 56908557) (leaf 1188499817268455151218130681952))) (.fork (.fork (leaf 123709622493337) (leaf 466194883345)) (.fork (leaf 70926620958785) (leaf 72018481422339))))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 69823350956087)) (.fork (leaf 52212482138) (leaf 43433863553039))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 1228113899115955196763739390064)) (.fork (leaf 569) (leaf 4424089)))) (.fork (.fork (.fork (leaf 88520954880137) (leaf 56859399)) (.fork (leaf 473846227747) (leaf 841863304062557166928214507588))) (.fork (.fork (leaf 444985893593) (leaf 57252663)) (.fork (leaf 448073278175) (leaf 4506057))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12, 20, 36, 68] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)) (by decide +kernel)),(monoC true 23 5 (by decide))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(monoC true 25 7 (by decide))⟩,⟨(incC true 11 22 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 141303419248833)) (leaf 70927023743073)) (.fork (leaf 4276565) (leaf 99513654517813))) (.fork (.fork (leaf 42334217805837) (leaf 62129722466349)) (.fork (leaf 4424161) (leaf 76424849481731)))) (.fork (.fork (.fork (leaf 4260207) (leaf 54680061)) (.fork (leaf 655) (leaf 53385567))) (.fork (.fork (leaf 135805190037703) (leaf 4260175)) (.fork (leaf 52822711) (leaf 46734412161093))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 55531042086981)) (leaf 70926889394241)) (.fork (leaf 120406926319643) (leaf 136905775440055))) (.fork (.fork (leaf 129207851573347) (leaf 128108608643239)) (.fork (leaf 645) (leaf 92919001325703)))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 43488321625)) (.fork (leaf 70926889525345) (leaf 881482221023039860632889884708))) (.fork (.fork (leaf 851768033450251791294590943256) (leaf 24740957921293)) (.fork (leaf 906244044492244896076461097006) (leaf 53762445))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide)) (by decide +kernel)),(monoC true 11 4 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 1 2 1 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 55 [53, 51, 63, 39, 23, 119] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 4260201)) (leaf 55056939)) (.fork (leaf 4235779) (leaf 4407687))) (.fork (.fork (leaf 476933612333) (leaf 40133315338245)) (.fork (leaf 468879565591) (leaf 107212249784323)))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 851768033450220264447797690392)) (.fork (leaf 4555177) (leaf 85214097530899))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 70925010083873)) (.fork (leaf 4555181) (leaf 53025075))))) (.fork (.fork (.fork (.fork (leaf 4276519) (leaf 25839664226311)) (.fork (leaf 4227417) (leaf 4424137))) (.fork (.fork (leaf 109411004637315) (leaf 4227345)) (.fork (leaf 129208120270947) (leaf 15971647750865510403)))) (.fork (.fork (.fork (leaf 4292893) (leaf 4325717)) (.fork (leaf 123710025162959) (leaf 109411541508227))) (.fork (.fork (leaf 136905641205941) (leaf 62127843418185)) (.fork (leaf 110512261111943) (leaf 737863646672391243276268879882))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩,⟨(incC true 25 50 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 70927023824991)) (leaf 469282267927)) (.fork (leaf 64328477483107) (leaf 55810695))) (.fork (.fork (leaf 4563499) (leaf 5021748)) (.fork (leaf 80823433846787) (leaf 136904835670185)))) (.fork (.fork (.fork (leaf 43219853397) (leaf 106114751766697)) (.fork (leaf 1188499817268455153417153937504) (leaf 137997233135739))) (.fork (.fork (leaf 136905372803241) (leaf 37933755179011)) (.fork (leaf 1247920940039705215139034103928) (leaf 827006209981051255601953849414))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 53975463)) (leaf 4596271)) (.fork (leaf 128106594902153) (leaf 141304358969585))) (.fork (.fork (leaf 53926305) (leaf 18144022454295)) (.fork (leaf 5014110) (leaf 447939044063)))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 4506063)) (.fork (leaf 4506001) (leaf 43891023967))) (.fork (.fork (leaf 51407077454) (leaf 817101480593356630685620125706)) (.fork (leaf 35737953542169) (leaf 1010224360840251973481320742936))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(incC true 11 22 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 56515293)) (leaf 53942691)) (.fork (leaf 53330676293663) (leaf 226))) (.fork (.fork (leaf 141304224686273) (leaf 4210983)) (.fork (leaf 55401045) (leaf 55630449)))) (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 4268551)) (.fork (leaf 583) (leaf 4522393))) (.fork (.fork (leaf 22541129293831) (leaf 91818415939715)) (.fork (leaf 66526426865737) (leaf 1049843277800703140339202981928))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 4473257)) (leaf 871577492225609516479488393296)) (.fork (leaf 58384693) (leaf 53689057392))) (.fork (.fork (leaf 4571561) (leaf 66528306044981)) (.fork (leaf 40134925950981) (leaf 62126769446957)))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 38655893521)) (.fork (leaf 35738356211759) (leaf 58384753))) (.fork (.fork (leaf 124802288099427) (leaf 53328528777233)) (.fork (leaf 4260161) (leaf 53332555702301))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(monoC true 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 57432909)) (leaf 58383297)) (.fork (leaf 58384725) (leaf 51132995575837))) (.fork (.fork (leaf 4588005) (leaf 26941189365777)) (.fork (leaf 80814775779332) (leaf 4489633)))) (.fork (.fork (.fork (leaf 34636831121435) (leaf 46440415236)) (.fork (leaf 16079734143533146123) (leaf 4440541))) (.fork (.fork (leaf 53017886822) (leaf 112711552966797)) (.fork (leaf 139103322218701) (leaf 56875785))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 4276581)) (leaf 53332287332425)) (.fork (leaf 4374813) (leaf 54155709))) (.fork (.fork (leaf 48453926946) (leaf 1158778375661147563935220793428)) (.fork (leaf 457066963705) (leaf 42334217674757)))) (.fork (.fork (.fork (leaf 475054334761) (leaf 55827081)) (.fork (leaf 4432411) (leaf 466060649233))) (.fork (.fork (leaf 105014032031895) (leaf 4440549)) (.fork (leaf 4325661) (leaf 4260167))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(monoC true 31 10 (by decide))⟩,⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 29 59 8 (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 7129)) (leaf 42336097181701)) (.fork (leaf 443643552467) (leaf 134702322327605))) (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 106113677893785)) (.fork (leaf 114912724033613) (leaf 4374835)))) (.fork (.fork (.fork (leaf 99516876496949) (leaf 122606218076311)) (.fork (leaf 58384761) (leaf 135804653068487))) (.fork (.fork (leaf 56548065) (leaf 4456873)) (.fork (leaf 1143928535060736335292688089166) (leaf 121510330736797))))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 4473301)) (.fork (leaf 1228113899115946189564484649072) (leaf 123709622395033))) (.fork (.fork (leaf 134702591025205) (leaf 4571545)) (.fork (leaf 46732801122309) (leaf 53331750395921)))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 4276563)) (.fork (leaf 635) (leaf 40266702889))) (.fork (.fork (leaf 647) (leaf 113810124955783)) (.fork (leaf 87421443301511) (leaf 125909316690019))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 123] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 437468783299)) (leaf 461765157637)) (.fork (leaf 4292907) (leaf 29140078338053))) (.fork (.fork (leaf 58384681) (leaf 4227441)) (.fork (leaf 86322065793051) (leaf 35738356146207)))) (.fork (.fork (.fork (leaf 472101184289) (leaf 1129071441495734758279361364040)) (.fork (leaf 747768376060085868192602570766) (leaf 135805324288227))) (.fork (.fork (leaf 44964896879) (leaf 106115288703145)) (.fork (leaf 4440531) (leaf 4563499))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 109410601984131)) (leaf 123709890928845)) (.fork (leaf 22541129293829) (leaf 62129722662957))) (.fork (.fork (leaf 57793401) (leaf 47245819920)) (.fork (leaf 58186665) (leaf 103915728511021)))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 70927023808625)) (.fork (leaf 4276533) (leaf 57809787))) (.fork (.fork (leaf 623) (leaf 4456929)) (.fork (leaf 106114751766673) (leaf 46173003905))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 19 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 28 7 (by decide)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 4407695)) (leaf 4596271)) (.fork (leaf 68727060930605) (leaf 50467438656))) (.fork (.fork (leaf 4456857) (leaf 43085619283)) (.fork (leaf 139103053652125) (leaf 22541666164743)))) (.fork (.fork (.fork (leaf 4391291) (leaf 1178595087991454503742496538716)) (.fork (leaf 55073325) (leaf 931005867666333557035696324664))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 55530236715013)) (.fork (leaf 4260193) (leaf 125908377215173))))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 53331750412365)) (.fork (leaf 110511187435657) (leaf 42951385169))) (.fork (.fork (leaf 4571585) (leaf 757673105447744466510940487698)) (.fork (leaf 4497955) (leaf 673482905652448238364382052364)))) (.fork (.fork (.fork (leaf 4506097) (leaf 57731139264581)) (.fork (leaf 4424149) (leaf 50064736314))) (.fork (.fork (leaf 44535388905489) (leaf 26941055115281)) (.fork (leaf 58384685) (leaf 464584073995))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩,⟨(endC h 21 true (by decide)),(incC true 22 44 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 119311441666201)) (leaf 55958169)) (.fork (leaf 50601672770) (leaf 4407707))) (.fork (.fork (leaf 110511187370119) (leaf 1208304440598833875863278518376)) (.fork (leaf 72019286728707) (leaf 1257824460501553204927940493436)))) (.fork (.fork (.fork (leaf 46732801187861) (leaf 58384669)) (.fork (leaf 53959077) (leaf 53332555735117))) (.fork (.fork (leaf 31339772813353) (leaf 57826173)) (.fork (leaf 121509793849421) (leaf 990414902064898750246649167888))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 95115071037483)) (leaf 132506789159081)) (.fork (leaf 4325697) (leaf 4571565))) (.fork (.fork (leaf 450892194535) (leaf 42414448713)) (.fork (leaf 29140078370853) (leaf 130306155323469)))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 440690401997)) (.fork (leaf 136905372803273) (leaf 990405230067978467210733617168))) (.fork (.fork (leaf 4210971) (leaf 41743278143)) (.fork (leaf 45631544647683) (leaf 138005287166179))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(endC h 13 true (by decide))⟩,⟨(monoC true 7 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 106115288703129)) (leaf 250)) (.fork (leaf 127007083520135) (leaf 53328528793617))) (.fork (.fork (leaf 128108608430249) (leaf 4555265)) (.fork (leaf 35737416605737) (leaf 4211019)))) (.fork (.fork (.fork (leaf 52828443) (leaf 35737416605713)) (.fork (leaf 140204713140347) (leaf 132506789388489))) (.fork (.fork (leaf 4489697) (leaf 1228113899115955198964373520496)) (.fork (leaf 4587989) (leaf 112707257475149))))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 123710025162911)) (.fork (leaf 76425118900227) (leaf 4211043))) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 54483429)) (.fork (leaf 4210987) (leaf 649)))) (.fork (.fork (.fork (leaf 56679153) (leaf 125907840344261)) (.fork (leaf 121509793341517) (leaf 35736342749209))) (.fork (.fork (leaf 575) (leaf 125906229502117)) (.fork (leaf 53330676293649) (leaf 836910939368709853920291733522))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 22 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x29362be83d50571292e2de89dc94930c044ee4a47807a2772522c81313b9290e2b389dc948309d44ee4a3f93ba00ac10c48d391a6277251ec9dd0b2a086251dc53113b928e633889dc946f0f1c4ee4a3581ce2772519c72913b928c60cf89dc945f0be44ee4a2d93b616944ee4a2b93b60aa44ee4a298da62772513c9dd085a276a512c9dd0c36276a511c9db06da2772510c9dd0a82276a50fc9dd103a276a50ec9dd03f2086250dc9dd0c1e086245ac8b513b928661bb89dc942f027c4ee4a158fe22772509c7d90a5e029a508c52d083e11842f981e50e1204543608739141f0d5c02d4a0d8cd2087a505c00f13fb0acc20649fb853e247448d891713f618343fa848110e627c42b189fd07c928264f789f3084e1b2c3ed808b0902203c4ec49eb85e227ac0cb4a07880e065a501c703132e280a502c70314071d940cb49d1939220dc48088fd03e204ec2c289d094031f6c4ffc481101d27f63ae833290ff21fc0e149fb93e60a7c045860d0b321204278880f129e074c4ef49f98f1a139c10649df8f76277c434886b0e860f94030839a93bf271c37e80bf0c7a01843a1886f07c927de4f789f313ee109c3ed84810d96022c4ec880f03a601844ef83e51122252410449df8a66109c3ed848101161b2c4ef49f793e627bc36584270116225444d89f58412251427849ef8a6627ce0d0869b03a61eec4f889f310d621bc4f749f393e608942f2869b04e2074c3fa806112320f924f9c0bf07361bf44e388690e86244c48a83e50fea143413885e493e321b443889ef9056271c3a189ed8c7a1bf24f5c4070c8927a61ae8951129627a24f0c70309721d9432289e093d3211c01684df13cf13c4448820893cb0ccc1f249e3824a0e94289840713c30bc44c7819693bf13c44ec894f101e0f940e9806093b71ed44ed49dd8a0e276e2fa834693b3276444888990412251c3fa49d989e225144a6820911261fd24ebc9bb137e27561aa88f90c05274e47d88ff13a30d544dc8602939f266412188fb137a0d524e6c995032d272e3bc89c9906e0a2a4e3c57d092d2716266843e938710fc1908164938310fc3158164937f10fc1c68164937b10fc2218164937710fc0b48164937310fc15f8164936f10fc1b08626936b10fc0468626936710fc3ef8626936310fc29a8626935f124427c49ad836613e24d5c30d09f126a63138575087d269e3138283087d269631386a5087d268e313840b087d26860cd8626933f156c313499d8d1e189a4cdc62702b60e2a4ccc6270f3a0e2a4cbc62704160e2a4cac62706f60e2a4c9c6270fee0e2a4c8c62704c20e2a4c7c6270d020e2a4c6c43f05a202aa4c5c43f002e02aa4c4c6270c5a0ae24c3c62701620ae24c2c6270dda0ae24c1c7cb09f1260612884f892ff19d427c497d879e13e24bdc0f309f125e639884f892ef121c27c497585da13e24b9c4f9005e08624b8c4f907e208624b7c4f9022208624b6c4f90e9e08624b5c4f9094608624b4c4050155259e3b180aa92cb12dc055496383ae02aa4b0c3390155257e03180aa92bb1f04055495b8a2202aa4acc5a90155255e1b980aa92ab02ac3f686e892a702ac12d86e892a302ac1ee86e8929f02ac3a086e8929b02ac24986e8929702ac0da86e8929302ac18786e8928f02ac02486e8928b02ac41286e8928702ac31882b8928302ac1c882b8927f02ac05982b8927b02ac37882b89277165c27c4939853a13e249bc6c909f124d615c8145015524ce15c8783015524c615c84dd015524be05e82b8925b1bec15c492b88a20ae2494c17b0571249e16982b8924b006415c4923909e0ae2490c5a70571247e36a82b8923b0ae439d800092370ae40d6800092330ae41838000922f0ae40218000922b0ae42b8800092270ae413f80009223036c0b2490f80620592486c80702c9242e2ac816492130594430843e920f05942d9843e920b0ac40b2490382ca1e8c21f490182ca084421f48ff82ca0e0c21f48fd82ca1ff421f48fb82ca099421f48f982ca1a1c21f48f782ca1a741c548f582ca10041c548f382ca1d841c548f186820862477c06b043123b628d821891d708bc10c48e98c9e0862473c4ef07152396103838a91c70e2c1f1862691c30e2c24a862691bf06ec1c548dd8716079c31348db82ca03d437448d982ca1ccc37448d782ca122437448d582ca06a437448d3908a0862468c1290431233e3b38218919b12fc10c48cb83ba0862464c5ef0431231e19f8218918b1f0c10c48c38a2e0862460c22d043122fe3248218917b08643d684f8917713f410c48b98432217c27c48b78432029427c48b586be0862459c7910dd122c604b86e8915f151c37448ad90421ba2455c5730dd122a614086e8914f1ba403480aa914b1ba43e280aa9147146437448a18dd21934055489f8dd20324055489d8dd21174055489b8dd20b7405548998dd2007c05548978dd220e405548958dd20a4c05548938dd21aec05548918dd21074055488f8dd20f7c000488d8dd20404000488b82360862444c7570431221e2558218910b072c10c48838bb60862440c329043121fe032800090fb161c000487b851a000243cc6b5000121de000871b057121d60008471057121ce000868b057121c6000874d057121be00084a1057121b6000831f057121ae0008057057121a600087ab0571) (ReplayFast.packedGroup 6 0x15241b7872b134a01025c8c237021201542624b8f8e9606c25c6c10900aa1dd24eeca9f13b92e2e486878693b71fbc41349879312261c4c2891d123614b420f846100e215e444b843316da2d3c135825d0fde1b5c41380330be6079438481150d822d8c1ab819500b61fa43a58b8096db10cc2a5831109820eb42c68989130e26140418b6703ea1b040ca805b0e121fa42f98259104e06c433e874b16d9277619685e113ba03dc4ed4b8990a62e1e1158b8595ba04925c1ca2f09312dfe56e8b7f074a101c4ca8196970309640d84b7f81061b0438485f3104e1fbc15585ab06ea00cc18884c1075a16340fa805b0e96011433d825904aa1fa4056819512862d9e04186c116ce1c225becabd09a12dee18884a916f3130407083ad16ef16343034b5f96be13125b8c0830d821c242f988270fde0aac2d5837500660c44260876d075a04542c68b7096eb13041d64b738d8210cc384854b0be60c4441384c10eda19f41d681150dae16340198b7183ea0c1402d4b6f940a2db636b803296d707d402d49cb85d6272c0404b698fde16ac0194b6789821db41d681150b1a2d8c0fa821d00b52d96217857696c72014536855696c31f6c21383b50eea2d7e02a86ef02122d7631989b588760df24c6c37d02120152588cb1103d5250e4a18989131a26d40b54b5b94ce29ac4ba4b05818a1e5a5abcb4b112e17640e48b570c5e09ac4c18b0496b327f40df4b579122254427886ef159602d41da8b558f422d4e2fc80a3093620c25a8c64508652b760d28add06c92c163f785ab00661a143c4881b160a13b25a7c89112a213c459b86ee965f01744118b2f0bad2d361818add0c252d2e5a184490ddd2ce64e6867d0f2e2b7459c8613018a0c0c3b24b4995820e825a3c8d3114a1cf42e98b45835e1efc45d4b4389e62d063fc81c1167f15fc1a489ee967b20ac3a14b3b93322b741b281a5139a090c2038645167323744c882f0966f2b2c1da85f91062126c05187a1016a17640ce847909520e4c31982af087618841be868302120c7402a8133098a1f4411b802d0b320d743ed80ed090227643ae89f10fea203c0e98afd043d2cd608a805b0eda0d5c38486c0966725ec4768666966310bc0b34aef95de208a597c66104b12cb618c862e96570f240774aff92722bfa594c997032d2c9e1aa8603159a132a592c6ef02e218cc3704b1d963a21a43a1839b13ee0ed42fc88310936028c3d080b50ddd2c8e4838324964301043334921887a248410a4b1f91a628543f381ae963b271c37e80bf13ee0ed42fc88310936028c3d080b50ddd2c6e56f87f4963317e43778831016a126c3d080a2962f244c1f24b15890218341044b1383d62c46418849b01461e84587c0b50ddd2bae5758866961b2adc1978397041200cc4698a150bce06ba585cab1043a1ce4528811296130aec57d815c960f2be43954b05850e2c0e16181070e89279653e86e493e321cc4f289f0960328f4113864b0631276614f856305fa12043ed860d0b32276257fc55302b92bf648b891b13bd2bee3c7817295f30acc4334af7950a0cd42f3862f09da10240194af582fe1c043f485cf08212bce16b834a95e31e3c1614aef84b22bb6330819495d70acc0074ae990ce0acc42a49fb923a246c3fa8873113227c41f289fb066627643ae859915ca158a573c0350bb20bd410f89171236277c0ab81d314120ed42fc88310936028c3d080b50ddd2806448889309e21fd42cc8a0095cb1f6c2404ae393e6109c1da815695bf203c0e949ef82ae1c440a389ee95c3281c5708add06ca06945038adf159a26544cd89c304d623f45698a050866152c18884c1075a163430380e1043d2b864cc89c30486240c13549939326265c17881970eca031256fc9c11386180c480826a95bb26644de89c115ba2b3430188f911fe2b6a56ec59f077207c4265823905d6273a56dc3550486272456cc23905d52b5e566860295ab087c4f5c993132e27aa503c9951336087c07086070b1a0eb4260831106ea0aac50383a495a70c0c3f18849137a2b461dc84cb06a92b3e0ce80830d821c242f988270fde10cc25c8a03074a0aac1ba831109820eb42c6860701c2087a566c8370b0927264e4813a9397272c03e4acb8d9627ba4f9c08b13e52b262be8770958f01e43e74ac58a4a08ca561c65507612b06066870c957f11a40c74abd85ca00a255dc8430b252ae614d86c6956f108c0a04ab58efe136a559c1f70c152ac61ad8086955f1f642974aad848a19ba555c3c501c92aa617b8036954f202c2af4aa584da1a52551c75909592a860e785de953f0cac02f4a9d81721bda54dc44d02f12a661668012952f21342d14a95854e1b42549c78d09cd2a460ff8618951f0dac0494a8d8852276a545c14b13b52a2627089da950f07ec4ed4a8593b60d1427c4a8393b601d427c49839306276a540c46513b529fe0c589da94fb0b844ed4a7b804a276a53cc83f13b529de2c789da94eb0a644ed4a738d8a276a538c42113b529be11189da94db276c31b89dc94d7276c1ca89dc94d3276c05b89dc94cf276c37989dc94cb276c22589dc94c7276c0bb89dc94c3276c16589dc94bf276c00889dc94bb276c42589dc94b7276c2d089dc94b3276c15289dc94af276c2ff84f894ab276c1a684f894a71ec44ed4a518a02276a527c22113b5)) (q (ReplayFast.packedGroup 6 0x62443d887d10f22ea455a8b391562185c0d7848d01f608ec1a8867f0436110443188f51496237a59ccba9156a020c36087090be6209c44b81890e16118c29d887b10f2286c59c88b911e21efc5a38ba3168a1f4c11d8417175a0ebc0048905121a2dcc4e18b9f04d612e41d28b7096732ea45d287e717122e1c29d8897138609ac10281b701061b043848b390a7606ac08a840f075a16340fa867700b52ce6019801b06ea0c44260876d075a04542c681f50e72016a486cabb0b2224340c64b7f8c5e04f418c4ba990f60624452887911a62ea430b81af093e020c36087090be6209c44b8ba511de23c45d6887b114a21e446981af091a08ec33f88de974b21ec0c488a510f2234c0d783d703e600fc252848d04761cfc1bf88970e16118c43e8a1b10d622ec20188b70ff62aa433585c697532b745d4866b01061b0438485f3104e234c452889703121c2c231853b10f621e45478a1b174a2dfc46e8bad1672278c24f86e7168a0aac0d78b1f11720ef455b8bcb138609ac3f783750b560c4401984c10ca2071c5c589ab17312dfe0c4846310f621e450d8b7f117223bc5d1823b0cfe237a5bfcadd175219ac04186c10e1217cc41388d3114a225c0c4870b08c62a4443d887914362db45bf89c304d61fbc2198b9f082e127c5a281af077a2adc5bd899515ba020c36087090be6209c44b89c304d61fbc2198b9f082e1b9c5a6853b151e065c20383a505560dd418884c10ca2071c5c58add112e270c1358197080e0e941558375062214ec1278a8f17912dee01985ab074a101c4ca819696ff020c36087090be6209c44b89c304d61fbc219899514092e9646988a5112e21ec43e887910d623c42728ba5035d2bbe39180449717020c36087090eda045426083ad0b1a07d402d821d0d5a199c5c58b49155e2af45778b6697932b7426083ad0b1a07d402d80830d8219440e386ad112221a457089a70952055c377863308760df40848055179213041d6858d03ea2dfc02d4bc9855a1dd41da89f715960e6c278874301d21cb406e8659105a0d2c16b831a9717020c36087090eda045426083ad0b1a07d402d821d0d5a199c5a480c1157a2b1c411867b04b2152412a87e906de02b40ca81bf16ce014c17d8942979b27043014b6d914a225c43e887910d62c7c3f38ba5891a0f5c11d81f30e7e00fc5d28402954b0c2c0604ad586e22cc43d34a13882a03740d84ba981061b0438485f3104e225c0c4846310f621e450d8ba9117223c44778ba3168a08ec5d6867f11bd2ea604186c10e1217cc41388970312118c43d887914362ea456e885901061b0438485f3104e234c4528897112206243858463049e14ec548887b10f22a3c4358869116e1fec1bf8623041e13d411d87d306a207cc246850f0d861f5c2cd84f7088a06bc58f8359156e13943c98a1311ba278c1558bcb1386055c1358375062213043b683ad022a16340fa805b15aa2b7410e88dd13c60aac44b89c304d60dd418884c1075a16343038aa50b5600cc07084a90e962db4203864505e226b44f788dd05e22a345978021055a2d740f54b6d93de22440cb86ef0c6610ec1be83eb106217e40f583b5055a27dc565813f073613c441187430cf61ac411f83f704aa18ec1cc4a13912e21b4509890516da2f3444b89c304d62d345c58bc915ba020c36087090be6209c3f785ab074a101c4ca8196979300cc56e8bc9074a101c4ca819697930aac5e4837516f52f264f782ab06ea0c4426083ad0b1a07d402d874b17912e2e4348b8a979b266c10f4b6d96da055c04186c10e1217cc4138aa508661c0c3b28995032d2ea65d48b45082e2eb45d0889701061b0438485f3104e270c13587ef086626545024b5d96ba20c25cccadd11ba278c1558375062213041d6858d03ea016c3a580830d821c243b6811517320bc43228407132a065a5e5c0830d821c242f98827112e10cc3f789c304d52de61888b7897931bbc319843b06fa0fac41881eb055a2dfe4bd845f17252db610f8a0316d92e2e5c58666954b225c448854b0fde0c4413584c112a20eb427886ef0b1a2b2c30383b501c217e425488310c6626d64da83ea9717011c5a48b8b157a2a945bf8198978f1e9c5db804496bb0fac5ae86ee978b1b041ab4bc3855616ac1ba8033062206ac3b681149783276c5df4b4591a622945a24b8b95822e2a5dfcbbf14220bd25dfc21f122e2c742ec8a1100692dce5b98082968b127c1f78b44977b180c5ddc6b30c012ee647988f500092ede04c8bb5820e0aea5c0c52d083e1184038857904ba10cc36b87ef0066209c2f981e50e12032c08a86c1038e2d8c1ab8b8097670dd41884bb1955e250a588cb1113dd2ebe1598548975b2eac21987ef138609aa5d5c41711ba27845698b3a93a7105c1a784cb0d66274a5c0c19500b61fa44198b809753234c45288f109ca22ec0d784a50bd20f5a5d3c81703b2065a597ca57165d2e9655485c697331ebc5cc4ba391a62294246832316892e86569899904852e7e5698b3a973b184c3334b9b846e16625ccca57151a1afc5974b6b8b1a2daa589cb1313dd2e5e10087ea96ff2acc5bf4b4f92a625545a78156961f2c3c3d04b95950a1c7a589c9e516260ab24f2ca5513c92e2e5558047171603025c9c9ab1582020c36087090eda045426083ad0b1a07d402d821d1046) (q (ReplayFast.packedGroup 6 0x14ec43d8879151e286c4cb88dd11e623dc47f8b7b11721efc5a281af175a03ec41383510be60b3c3848a290d8228ac4e7815716962d74193885915ce19ac2968357083e016c23080cb038e079408a8a8d112e2d3c1358b4b064e2b9c296841f08c201c42bc825d0f2e105410e8b61055a29544528a9316e22aec4c9821f08f2176458e80dd036215243f5809914a20dbc100878f0e2e1a9c15d852100de24ac4ad86e512ee0a825b8cb71089e00ca5bdc997174a1f9c5bd8ba502ae2b74547853b049e19cc5d48997156e1f9c5b888dd13c623dc47a88f311c6225c5a7826b11a621ec50d8b4b16ba0c9c42c8ae70cd614b420f846100e215e412e89eb0fce2adc339824f0a762a3c5338ad311fe2b344e0860295a72b4c59d49eb806616ac36b87ef1756209c13385f314521c240658a2b0d82071c1ab805b043a10544f5821f08f2176458e891501ba06c433d82590fd6294412a87e9040202b40ca86a7178d2dee08a815715ba225c5d48b4f04d623744f182ab06ea0c443b687090d8223dc47988d30ce6093c29d887b151e286c5a58b5d16c20c9c42c82ad15ce19ac52a852d06ae107c02d8461019607940e38827082a1fbc5d684330b56099c4f580331452087c51584790bb22c745bd80dd080e2b540cb498791e213945d249cf882e0c0c56987e3139e1b3c4e08bbd977a1c624c9c8dd132527ae56e88dd13d5299e5a5832715ce225c5a7826b130e299a5b8c8dd112e2d3c13589e116e210cc42c87ef0cd6209c0ab8b4b17960c9c08a8bc915cd2f2e44b8b4f04d62d2c5e5832700662a3457349978312118c43d88791436265c45c88ef174608ec33f88de932f055c5c38add174a1f9c55b889717522d3c1358673049e14ec5478b4b16ba0c9c42c8ae70cd614b420f8461132e2dcc5a5832715ce14b420f8ba916ba21643358ba5112e2d3c1358673049e2a445478bcd17522d7442c866b0fce2adc44b8b4f04d60674254818908c619cc127853b10f621e45478a1b10da261410f84790bb22e045cf841710022d1445b847515152f3608a899b043e11e42ec8b1d16220ab453e8add122a244c44886ef166e13c44ca89a5134e1cb41fb81970f8e101c3b583a504aa0aac1a58bcc932f00cc00d83750622265c5a5832715ce2d3c0ce84a910da261410f84790bb22c7458882ad14fa225c1358add14a22454489852d083e22443778b3709e20fdc4ca806f032e1a9c2038201074a1fac5094997822a07943b688270e12032c3f786c1038e16ac1ab83a500b6101c20a8197132e1c8c10f84790bb22c7458882ad14aa29f456a49fb8fc621241214b61833a12a41c982af0c421a0c18e841316222d8411b85d9090211e410f8afd15be27ea5e3cb6300de20240b54b73912e2ea45a7826b16960c9c573852d083e1184038857904ba2d7442c866b174a1f9c55b824f0a762a3c25c8b73074a087c23c85d9163a2c441568a5514fa2f1c5d48a8f0a762e9455b87e716960c9c5738b73043e11e42ec824f16220ab453e8a55163a225c5a7826b09720e941558375062214b420f846116ba21643358b7f0ce62ea4547853b174a2adc3f38b4b064e2b9c5b9821f08f217641278b5d10b219ac44b8b4f04d62e044ca8a0496ff04543b681e50e12032c41386c1038e1fbc1ab86ad0866016c50280dd15a92f1e01986d70b5628143f786b1104e17cc38480cb0d82071c1ab807f00b6105409f8bc695ab04fc02286b115a9299e5c08b2f843e262623c85d897972d2c1938ae7112e2d3c1358b73043e11e42ec8bcb1701284e2d587ef104e17cc38480cb0d82071c1ab805b043a284a4c2c8a5123624744c2898915fa1fd45b181d305de065440782550fd2120430f812f16c20ab45288a7d0a4201bc4ad8956951b14b420f846100e215e412e86d70972280c1d28645043e16ac17884790fde26b402c8a8d0bb2209c58885f3055a1c2406586c1038e0d5c02d841500422cba5e6c37506221db406581c70d5a03a40694b5d833a12a459c85d908f2087c57e81d314120ed45ae85f895172d2c3f38ab7112e2d3c13585d903922c745888b81122624541568b9f14fa2b345458bcd14a229f418187e30fce2adc469889106aa27243778b3709e21cb44a185211362299c544812f081a090c3f4836f1092268c2398855037e14a40408b7f154625dc36c8b5b12d2048c4164a8b8fce2adc4488a8b0dde250c59b84f09287294439685210ed604bc20682550fd20dbc0568195037e044c1348337155e250c23f882c979314b40f28461083d2dee1d282ab06ea0c443b687090d822d2c58e8b11064e0ab45738a5514fa14b41ab841f00b61184065874b03ca071c41380dd0fde10cc32282f1135a13fc01081b1165e1fac04c8a6d04021e3c35382bb00de24ac3d34a85950a26bc545871f161608f41598476973329f43c489770a421b943538b8b8792000a5c0c4330fde209c2f987090d822d2c58e8b11064e0ab4573852d06ae29f4528841f00b6032c3a5821d038e03745c081b1155e19ec3f58255040202b43538943101201ba5e5c4b9114a19140ab82f1163a2c4402c8a8d122624541568a7d14a2044c177819504aa1fa430f812f0a421cb44ab4b71967e1d1c05187a102ea0c9c5738b390bb211e410f815716e7280c4c34b39967e1d1c05187a1016a1bba5d4c8d3114a) (ReplayFast.packedGroup 6 0x26161d28997032d2a9633388ed15492efe55a8b4b064e2b9c50a85f3177e1c2456a86c11309278625c83a5042e2c745a5832716b62f3c44b8b4f04d6285445282b500060954100861f0d4e255c1fb87c703c62ad45e08a5110c6292c4f04b9991222e64296841f08c201c42bc825d0dae00cc21987ef104e17cc38486c106ae016c3a58677130625dc53e8a5507ee2dfc20686a706de080442a81bf00061fac36c86e512d224bc5078273171d2e662788b370ddd2b564318b7b148a0202509ca1308f2266c10f4a13930e221c50a85d9167221644618bcb14262b5447c88fb13c626545024ad59426234c2ec8b3910b2230c50a8887130e2b540ab8b4b17022e645518b83049e2d841568b1d1796229444b886917561bbc05a8b4102e204e45e4817d035e123411d852708b2002448280cf165a242c389828e979317640ab8b1d049e2d8415688d3167221644618a15110e261c56a8b4b17022e645518b831796284c5d586ef016a2d040b88139112e2a4c434876f0af608ec2938459001224140678b2d12161c4c14749439492218a509c53b02ae2d2c1938ae7112e2d3c13584330fde209c2f987090d820d5c02d852d083e1184038857904ba1b5c4c385d9167221644618bd500661d2c06581e5173219cc1278b61055a29f45c08b1d16b62f3c50a888715aa2a3c549889114261d2c33b88d315462e0c53e8b1d114a224441487d30e7a06bc55b8617022a29443778b37016a13c45a083f70e5a250c0b8806f14b604e43b5840d04aa0dbc04281bf179225a44164a138ede035450981c70dde2cdc5e84bd59526221c4528777163e1dbc39e84a710512f46278872d17a12e663398157049e2d841568a7d14aa2d2c5c085d9163a2d6c5e78a15110e261c59c885911862f2c29d887d151e2a4c46988a5112218bc4bb8b990e062f5447c88fb09ca278c0d787650e7a03ec3e983511052086c3b787770dde2cdc27883f709062f0c353820100061b94358819697ab2e64381824f02ae2d841568b4b170218bc4bb867314fa29542ec8b1d16b62f3c50a8887130e2ce442c88c31796105c29d887d151e234c4528891173e1d943778b3709e20fdc2418bd50eee05f40d780fb06a2086c5e186a70402000c37286b1032d2f560ab8b4b170218bc339889116b62f3c50a8887130e176459c885911862f2c20b8b990dde2cdc2788483163a0fdc5cf84b9074a093c5b082ad12ee29f452a8327112e2d3c135853b151e2a4c46988a50ede20a43e9873d035e2c7c30b8bc10f8e1a9c10080030dca1ac45024bc3897219141d28b61055a2d2c53e8327112e2d3c1358a150f8e078c55a8bc114a2218c52582f1131e28125e0cae717862f025ccc24f02ae2d841568b4b170218bc44b8b4f04d60c9c573852d083e1184038857904ba19cc53e85d9163a2d6c5e78b3910b2230c4c3853b151e2a4c443889108661b5c3f788270be61c2406586c106ae016c5cc873d0fa620a43b78aad01aa1ddc0e38a1300661e245e884f1166e1bba5cccb4b064e2b9c44b8b4f04d610cc3f788270be61c24360835700b614b420f846103ca01c42bc825d0dae2d841568a7d14aa221c50a88d3114a06bc58f861700662efc08a878914a208742908b990d4e24bc10087eb171d2f4e42a836f081a219c3e3892b0dc92f4633b83f70bee03a43e3876b0d4e0954100834b0fd6196422981b095ab2a4c46988a507ce097c3e981f30e7a0c4c56a4b8f8a5a107c23080710af2097421986d70fde00cc41385f30e121b041ab805b0cee2e3a5adc91312362d6a5e7c915123a2d6e5978b1c93ab0ee41a784cb0d6627525bfc72d0cee1f1a509c52d083e1c2406586c1038e0d5c06e805a951717cc0654b81833a1d540e48b1d08f2245c10f4b83970618ba4c2c3570a86016a5e6c23b001224125b9c70308652f260b8855d17912e0e1738b82979319b40b84bcb9526234c45285d1093e2b563b7817d035d2f1e0e3805b0ca22f12569c9831546120c36c49e386061f8c4cc89e30485299e55882bc93d72ac443148e3932a28124c9c849011d2dc6217816e96f32de410f4a8d958617f24e7c4c10ca2071a5bdc529139226f41aa490d90361e242084b4588222c0e58184ec97471bbc319843a968f02041aa89c90a512cee18187e310922cea507c05305d220b25b6c5dd14dd2ea611f804493c721244e083b90c061acc1a749d7882e07c411c859f05d60ee4121834f09961acc4eb4ba5970a26441784987942a0624452888711a6261c30b81af091a08ec33f8ba511de21f407d83510436237c5dccab117712d0e2248b429683057c5a04b3f8e8e2cfa5c3cb87003527be0f589ee95bb2b744f14b89971208125c2cb850a25265e56e8406940f2b745034ae195ba2b824c3c987132e2ea40c4853b10f22db4507815696db055c4cb8ab5112e2ea45a7826b03121c2c231853b10f621e450d8b4b064e2b9c5df88270fde2db445c87bf168e2e8c5a287d30476105c1d780091742241425c890d074a2f0a5b6cadd112e2ea45a7826b0a76265c5a58327177e209c3f78ae716ba216433581890e162db45e183a5080e26540cb4a0f95ba23744f18897169e09ac4528b4b064e2b9c5df88270fde2eb45e1849f163d2f0e2d58bc300661c2433b86c1141d265e4c3889717522d3c13588d3114a06242318673049e)))) (q (q (ReplayFast.packedGroup 6 0x1d1410a8abd08be199c47688bb08aa22dc563841100760bfc4ba4aef91fe23b445d8455116e1fec392816111be10641bc4a0581061b0438485f3104e225c13587ef171210ca58fc983067a1aa40aa4b998bce00cc5cc8a55066a2a6458f86770e962e6415a886700060aec12a836f04021e3c0a181bf0d4e02643e38823008a281413983c115de10444168ab912ca1e040444b1f842a1e9c4bb862f0eaa2c743588a04969704cc3e84b89932a2812471caa313061b641748434959f2b3c29d88e300b6270c4cd821f112e09ac5c481b7026208c4011877d01c22d2c58f4acf959e2d3c44b8b5b142a221c04186c10e1217cc4138bad130e2f2a567cb4f0a76238c02d81f50b1a0eb42608311112e12e41d282ab06ea270c1354bd585661b8a471c8e3169a2d2c1278a8f17aa22f446888cd0c5e2b3c1568b1115c21d525eaca15110e225c5a780830d821c242f9882716b6238c5d6898717952b3e33389ab021a295422f821510ce0dbc39589a5164128361358b89036e04c4118802309ae266c50648e391c62d6a58fc8c3119a18bc3aa8b3910b12d2e4e1824f16960ab44f7883116b62d3c04186c10e1217cc41389870a76221c50a889704d62e240db81310462008c58f8acf169e020c36087090be6209c44b826b049e2d2c1568b5b17aa2d345d686ef169e020c3608709142a229444388d3093e06bc30b8bb3156e17cc41387ef13de20c44c38bcb117a230c4688667021a2c0c0198b79095218cc21d837d07d621625eac8e316b52c7e02d81f50efa16341d684c106220dd44cd82ab043e0e9407084b909522eb4377863308760df41f5885911862f2a5d9c7390cee0454019876d170e2eca486c21d179e208c594cb970d4d2de65c385ab06ea2de41d2899716512c0e3c48aa31306206c581890c959f225c135824f16960ab44f7883116b62d3c04186c10e1217cc4138987159e221c452849f163d2b3e5d68acf09522f5446186ef0c6626d442c4b5986fa0faa507c3b5159613c25a5c9c316b62d3c04186c10e1217cc41389870ce614ec5478887142a234c452889704d62e240db8b4b141e2d345d6849f16b22d6c50a8887169e2d2c5078b4d0106234c452849f035e2e4c3608709112e09ac33b873900662e1c1ba83110eda185c08a4b93942a221c44b826b169e261c127853b151e2294469849f035e2adc4bb8a551796185c4688667021a117c10a886706de06fc4868033170e2ecc5c94b59835e016c55b81f50b1a0eb4260840f06220dd45c380330f122d640d5861702292d665e5861711a204543338a510d0a24345ac8520975b105c5d689e311f22e7a577c13f15dd2b7646e8adc968b2a8c4c18409072e2d125ccc13f14092d2e5a780830d821c242f98827112e2d2c20b8bad1702283c5ad4b8193c623e45d04ae7893a086a5a5c887114a127c58f4b5b912e2d3c04186c10e1217cc41384330fde270c1354ba9827e2ea25d6c8fb17592e361be8b8d05592c360198409161a10425e7ca510e721482509c2eb03e208e25a7cb4f08f2266c10f4b4f951e14ec1278673112e2d3c1358a1315320cd42f38157179e2d6c5b082ad16960c9c5738b810c5e176458e8b99175623e447d8b5d11e22a3c29d824f0ce6225c5a7826b14262a6419a85e702ae2f3c5ad8b61055a2d2c1938ae7170218bc58e8b9912ee29f452a8073115a1f2443e82170dce16e44f08b4d16762f4c4788b4b170218bc5b082ad12ee29f452a8327112e2d3c1358a15156a2f0442a836f081a219c37286b1125626145c781e297832d2c5c0862f13060c9c44b8b4f04d6234c2768ac7164629245238ba517812f4e5e988f9130625dc53e8a5511a6224427686d9158e271459186030dde29045668b3703e213c429483f701021f1c13e86a70cce080422a8003157a24824f0ca8f0a76093c3398897169e09ac5098a99066a179c0ab8bcf16b62d841568b4b064e2b9c5c0862f163a2e644bb8a7d14aa22b443e89e10dca1ac45024b5d93c6283a5d5ca8f0a76093c3398897169e09ac5098a99066a179c0ab8bcf16b62d841568b4b064e2b9c5c0862f0bb22c745cc8bab151e14ec1278673112e2d3c1358a1315320cd42f38157179e2d6c5b082ad16960c9c5738b810c5e176458e8b99130625dc53e8a5516ba216403988ad0f92261c43e88870d120e2410b86e7056e2e0c5a68b3b07722da42ec8b1d16962e043178983064e2d6c5e78897169e09ac50a88a5056a16dc433800304aa1fa41b782010c3e1a5c42a86a709da1b644e286ef12ae02d41fb84c312d22d043e381e302e22ad45288bbf104e28cc46e8bb915ba2f02519cac7169a22945d08b7b159a180c552881b04fa049c257808114661f74357858311ca2e945ab4b6992421b9455e8a9b0d6224bc4958139124e26141558375062213045b487c70ed6103412a836f07c20d2c42a84ed0db22b1c4e28aa1062a25a416c828f1172100c5548bc9158e2a9407e86a108be19645e34bc98c062b342658355024e11543334b83951e14ec1278673112e2d3c1358a1315320cd42f38157179e2d6c5b082ad16960c9c5738b810c5e2c745cc897714fa2954456887d13c21b943588a049757105c5d58ba1141d2e3e5e08a511285283e3818765132a065a5b4cb4b064e225c5a7826b142a2ad45e08ab115aa2efc1298b69104d) (ReplayFast.packedGroup 6 0x140c1574af79206240447e8af6959721b4435857b0476077c45149f393e60822589ca9703c52d8651e80cf118206f248bc917043e11e42ec815716c22c4c3ad82ac940f281c0ab83b5159613c4448853704112b8e0ab895112960ed45718acb13cd25b618583a0968302d45a04ae1914a06ba530c5f114c21f1a471c8eb0b121c9422a4b2191b6235447684370805272640784b29593013c18b882b15912b3633e8826960717cc3844985916a070a4e5c9cb04852e2654e8b889673225444d89f501a217e4418849b01461e8405a86ee940712e41d282ab013a06dc09882310046135c39386690c0e087c2c68a03075a10cc260854b06212cce05f839b0dfa1d0c43489c695ef2e844ebc9c115ad274e4e989d6975b11e40e44b3b906217e25a6c43b131b26342624923954e208c491848e93eb0a7c3ed860d0b3227d256cc98315461b624e8c90313a22b6412149ff922e2c740ab4a0193062a8c078879893b325544a9895112960a7c4ec8a010eba08244f8860d13fe1fd25aac0b516a92e661e482c6940f27cc21383b502ad2bae57586e497131a644f24b79870e298c3d24ba9953a1a641258ace940b2a8c51e86ff146e1262567ca550dca2bac4fc4afb85862bec4fc4aa593862d3c29d889704d62a9456785e7151e093c3398b4f02ae2a6419a88ad140a2ea4019889704d6020c36087090be6209c3f7843310d22de45c4889704d6281c5bc8acf0bce2a3c43e853b049e19cc5a7815715320cd43e488ad00e628145d4803301061b0438485f3104e225c13587ef086622445cc8b4d16762eb437782170dce16e457b897712f62ccc31786670eaa2ce458e80b510b21e843a5898501460aac24d837510620c442fc84c1076a194456584f107ee1f1c20686a706de08040df80030fd62c0c55e845507422b1c2e286ab01d2071a57bca55112e09ac48388f90d821c242f98a1511a6268c4d289c115ee180c1558acd06ea07c418885c90a521db43a589c9042a219c00182bb06de08043c781bf0e5616d404c8b2110460114475821d022a250c5248005070a0c941fa8ac70b121aac04086b7070d2e6636087090be6209c44b826b0fde2e642194b89855a2e245a68b3b175a1bbc2dc88e315c225b458888f911a6224425487550c6618bc21d837d021201543ba874b076a27dc565839b09e21d0c1fb87c7081a0dbc42a81bf163e180c56681f10a522d1459348e3912e1b0438485f3104e09ac3f7843310d22e245d685b90dde2cec5a68ae111c52a9602d81f50b1a0eb4260831106ea2bdc1554aef8eaa18ba4e2c44f1615238e58888f911a6224425487550c6618bc21d898306fa042402a8775076a27dc565839b09e21d0c1fb87c7081a0dbc42a8bb309da180c5a28acd12cb07c42944b898d821c242f98827112e09ac3f78b890865272655e845f0e0e199c04088eb0b1211525a2c907158e15b440d80810cce2904475832496f32b3c2f38b4f175219dc0194ba981061b0438485f3104e225c13587ef15ee16aa4c2c96b112225dc3178755163a02d43d080a3093620c42fc83b5159613c41fb87c70d4e08040018985179704fc35887a695ef0e944cb8995032d2ece4c184ed02061b62502c9c315c2225c1358b4f0a76281402d81f50b1a0eb4260831106ea0aac1d28997132a065a502c4a9169e020c36087090be6209c44b826b0fde10cc4348887151e21f41278673130e055c56787c900e62814377863308760df40848055175a1b9c10b8689093e2cec1dc8b4d0bce22b419a8a99142a22445d98897169e020c36087090be6209c13587ef159e179c57b8897169e020c36087090be6209c13587ef08662a3c29d824f0ce6055c56787c900e628145d686e70dde2d342f38335153222443a58bcb12f625dc59986670c5e1d5459c8b1d016a21643d080a30cee126c41885f9076a2b2c27883f70f8e1034353836f040206fc00187eb17522c0c55e898508aa0e841558ac70b8a0dd4355831116f12f2e3a58a55112e2d3c04186c10e1217cc413826b0fde10cc547853b049e19cc0ab8acf0f9201cc5028bad0dce1bbc5a685e7066a2a644488bcb169e020c36087090be6209c44b826b0fde10cc547824f159e1f240398a05175a1b9c1f78b3b169a179c19a8a9913061d2c1dc888711a6286c4358677168a0d544e484cb0a522b344b288e309da2714563856d1036180c0408667154a2bba5e5c62f0eaa2c7405a87a1014619dc24d88310bf20ed456584f107ee1f1c20686a706de08040df80030fd608543728abd08be24bc33381b111da2f2a57bc0330b560e944cb8995032d2ece15689ef16221dd44188755076a0fac317842713ee2b2c4c18bb313e60e6c278874307ee21643e3876b081a0a1412a836f0f1e18ec42a81bf10ca2bdc4bf866711da2c342d583a515ba265c5bd89c117422b343018aa506162b1c267890f051e0e840aa808115362af44b38387073226840cb4b0d930600cc3a58b1f161a0d542658acd0c062d6c5934af788662cec1dc8b4d15ee16ac1d2899713992c9e0aa89690d552bde19a862f1532260c27686d9138a179c0198af716b62c9a5d9c5f3104e1fbc2198b3b156a1ce42a18ad517652de607489ce960729543d3892f00892f2e1398455158e10425adcac710362a924b2c74b14aa16b442a82c30fd20dbc3c7847310ce)) (q (ReplayFast.packedGroup 6 0x198430a80909917229433087011171322650e816312cd321e45b820f0ff5321645286431171262e45280c3117126ce45283a3117129860d18a970bc60fdc5304b218bf622245904b0992f22a7453f893914aa2a4c2b083ed0e0e2c2410a4bcb94aa2a741fd8bca950b241c2848a84951b26cc5464ac393662b0c09b4abf957e0f6a43fc8b5153a21fa580c8cf15462c0255ccab913160222641ca3d15460142640ca3d15460c6263fca3d154606f263eca3d1546126263dca9b08d931e65518983086931de550831498eb2a842e64c739546260c0aa4c71952224cc3b94c6f94aa2a743724b5994aa2a743d34921953a295449049e7953a295410a488f953a295421e4aff93022a4c57f4aaf955e223c3ff4a57809e0f943a1856317c5271e41587430f76271a470c8e1022e295a5a0c6ef168205c2501c6ef1406279a4f7c859055a2d644f74b3b90b22d6459d4b3f90b2028c59f4c6d855a27bc051849a9737055c5cd84f0941f283c0ab4b4b9696055a635c157046e0a7a634c157076a109a4c9c2431326199a633c2430cce282415185389427284c1214b4384860a8c1264a0d85e200cc32286d6970b0bc40198b850b552d465a882f0960b2c14178498984d60fd44c487ef00952e1e1358033170e0dd256fc26b074a2b7a4edc9db04d527b64f6825d04d5247648e81e502292a2e0e38a8b14192eb610f862f175a2d0a5bbc21f16ee0382632c02d09e1318e1aa8081099619725decbbd06a925964b28080978b016c5e289fe98c31d940cb4997932e065a62fc033074a16aa62ec0330e061b5a46fc5e90fe6237a62dc5e9007d28a624e82cf1451316624e881898af127403d4b6d820e2db24bac107077625d262ac1070a7d314e083886498a3041c41a4c4f820e1532626c10709b1312e1e480d912e921d61e487b910e929361e4861d14993126159850b10e9311e159809514993116159828898870acc0f04c4181421be45144ae18142095c5704c3f814206e261ec0a10c6928fe3e683f3147d30ee3e6855094df111c0e68a6e9873111c32f897492af111c2188956986f111c1988874986b111c0a88a4c98670b5c31d887498630b5c1f04c2f85ae20ba616c52b0cfe237a451c52b03be228a615c52b0c4930a629583f8984f14ac22c4905894e0b044824c25894e00545144c23894e1cf45704c21894e18a260fc4a704253076253856893931fd42a782fd02412cce3fa854f13922cca60dc6610f6629ba60cc66108e625d260bc6610406255a60ac6610a8a2932609c661071d30463468a3e981f1d4451f4c0d8baa28fa605c5b9147d30260578904980f05b44824c05888a2412601c37911bd30061338a289177071445d4bff87de22ea5fec0fb15c12fee33c8ae097f3127c5704bf78256228a5fac71d12e92fce0a9895697e31e544ab4bef89d229325f6c6cf0fc52fae40b85ea97d306043cb4be78d82020a5f2c35d01d92eee5dd80d7029d27be41889ee97c30ff45f04be38eba2f8619989c696ff2a5c5bf4b91948a2e42471cac111c52f3e54b8bce92872ac44a14bdf956200125eecac110292f6e56085be97b32b042b54bd795760a1a555caab076d2f0e555865897a32a4c21c490b95261e7a596ca930dbd2f1e55e851e97932ad425d4aa9956a076a54fca9f08f922e6541817e96af2a5c1a14a33952e01ba5dfcabb08212da655d882c97072a9c1844b37954e208a5d2caa703612e3e553804497832a5c290487590ea0e625e9ca9f0239278656280a896bb2aec4204bab957606325cfcabb08cd278e55d82e2972728b436649b59582030256acac108a92736563873496b72aec01349a1958219024b3c8e10db5243e549876e94af295c02e4b7b954e170a56ecac100812c36547842a964f2a4c0ae49d9947a2762588c98316212d865518b60940325f45004ae191a62b824c2ca9d13092b4e53c8ad297672a8c5d949e5953a27925b1cab116c52de65628b7896472a5c5304a3f947e2c8a513cab10dd6289c2204b8992f22e224fbc9f7062d21de4c18a7916212c5e5608276967b04543b68708969b0f242634b9195621e6c1d3886293b32a8c02881e9093127d64f8848113ea08dc0ab49e9953e19b257ec9810aa624e44fc4b5596aa1764377819d08f212a457e89e90c66074c076843b13b20df45c8815693d31bbc4f48633169a195a437c2b30c11281638788c114092cce286822507362ccc437886b16792cce58b8b3296971884341831d16952d0e5a186ee95bf0aac1ba4b558dde2d545714a09932a09e4504833b032d27b62bc898980e224762308a0d883e14b44ff4a038232270c5018af71419282616a84eb01fe15e40388461083e14b44ffc15713fe0c9c0ba87a10146126c41885f9076a28240e98afd0dde2d0c17a832693ff00d42ec82f513fd2c7658e85d908f2247410f4b1d82ae245458e49ff93fe087a4e9c59f13a60ee257ecafd043d246e48d898913d9246e48d821e93db055c4898b1c938f27b44e34b39968a2ce42404b45968a2b7c43b886b163d2d1643989f70fe92c7e41589de93ef27dc58f80ab0ed20ae258fcb1f0dd21af40554b1f80021dec15c49f793ee2c7c00084d305712c7e3748297015527de055812d057127c657e81d3123a246c2b1880f0eba27c43fa4b11954613b2575ca9d14aa2a4c57586de93cf) (q (ReplayFast.packedGroup 6 0x270c4ed8b0317ce246c58f8bed13da35b445f824b1276286c4008a3d0e1e28d463f8c0118fa2b1c50c8227123a28341318d169adb2eb44be824b15ee270c4ed8b0317ce246c4ef893b149e2c7c6a8836719ad2ea66a08a5512f22ea469f8975124e217425a890a9a2f06ac68b4d6b8f6e03e468d4d5194f2178c6a88d4f0b62003c61889fd18ee35a62ae8b129acf0e746734b8192362c745978b0f16a631a45728cbd13be35043ad8a7d14aa35344f98a4f150634fc09785b7122e04e44958b4116262a645038d3d17592fb65f688fb170128c653b89209ac728c46b14d658496068c5a549759506293c49d89749ac71e144c24b6383aa089c6674d31873a0cd46674d3991ba34e2551c2e71a622a8a4adca51043a28cc4ad880916962ec44ac8b6291c32f7c5168a4b160a26b427f802111c12c6e49d86391a37293c68d898a99b714dc2418cda992f152c1888b75192e276c4a98955163e32f46b08b77095132f665e88731635325e64b898d17462ddc2544d6195ca358444b88911746276c4c68951173534ee5de8d3a9ac335844ed889d1746263444f4d6192962d7c6624d5d9abe336c4a7894d1ab9357e4a489471abb32f44ef489f913e2b92655c99919552c6657a89db16322b8a612c8f311ee3092447ca77111d2fb620b830317422fb44de89c111fe2ef26adc83d12422cc44704b81882e2e026acc8f311ee28a2447c88f1931355e637888f848e223a666c3051999355649d8a530f6e322a6a9c93904c6138c4fc4d51927207f46a78b9914f2002c56c4d4f87da27e25e9c739043a248a614c749021630a46108bd3144227aa6a6c891165e350a6a5c93b065e26bc4bac9751909323650f8c8c9a4f26ac6934abb92761f8431c874b157532b66568d349a932c6469a4d4795ca32b46344d458eb627926a1cb19141d35065878c6c9a7f26a44d18c1897c720ac5f14d3d945e2a8a69dcb43174d34e662e84b918c2263c50649d393a6085c2cf8bb913d6250c5228b471376272a69bc8f311ee300269acc6913e528fe53e8a3e9a6731f4698c5bb18fd32f665e8b1a9a5f068c2f18a6114162cb2696cb2f16722ccc5728b0f16a631a2599ccbd16652bd658c89f095772aec33b8a4f15e934ae3328d2991de3222625c9a91895296652c89e897af1a644f34ab991de32da5dfcbbf15722f5a693c10d08be2c5a692c249162d28fe34c8aea982323c46084bfb98762fea445c4e5111628945118a3f17f52ae61d48ab89a471a645d44d2183061ae45e6491994260a4422d89189a3f231c51a89d89a3b284c28a84bd19ed346e4fe8c64917322e41df4d198cd6243a687c88b1a1d345e52980bb15e9345668a8a12969323a406f8b489a2b0cf42048cf69a1334245e04d1394ee2c42688c067024e09f467c4d0f942e185c5fc4d01976e2dea441c801119a220c6808c829a1b060c6774d0b9466342653689e09a0f106c16d8705140534162e289b494930da45248c0a9a0723c46054d0194462fe267fcc83118e2e8c5c64cfd942633de67b8ada99f72e6c4488cc499f32d1c4b28cf791f22b5a67ac88b0fce2fe2679c8c10e1e3202678c45b052233be56b8ad099db23b42e28b4897c32724436887110e62f82675cc6b17462632674c99716a1339e46180e3121d3396465835315a930e64d48c3899c7322c42e8b2c99c3253c4a68c1499bf2bdc25c4cdd9292251c5264cdb912e22745cd89f299b30b9c63f49d78d72275a66bcbc51606152c4ed831116aa33565ba8b6a955f27ac5ef8aa9070a09ec6158aae955327ac5ef83851551334e5898cd193fa262a667cb9b13e53336227874b043a2e945b1866317612cd66348a0f128a27ca4ffc9ff001a10dc59a4a11942227fa665cb03151603745e24cc9949232ba663c67703562cf45e249e38a0a278a662cc6b1629330e4768bfe998329fc4904cbf941e31a444889f2997b21b4438882b14ad27b656689ed16062f9c5aa4cbb8e4a322265cc80111e214f41ff8c0b144a320a51fc4e5147d32de5258c88996b0b6c60549dd8f0a27724eac41713a932ce56888ff15ad32c64cb8c5e995f2f7c4a18385155d32b65878b529957240c48088fd17d62d0c4de89c117792eae46a88d7175616ec5cf4ca991b62354476840293e322745078897128a31a44f949f5833a2cbc2548b5f13e931965278bc09233246456d4b4b912e27cc5a5889d18ca2c544f88b77173612a45af4ca3931a2ddc6514ca7927a24fc5894ca5920223f4501c965168e24664dc8ad6913f227c5cd4b33966624642a785630241246648a891913bd2d2e5018b4a994712a45d14ca187660fdc64fcb2d193b282c5894ba9949e25e449d89e5175216dc64dc4b51915326653b8c6e93eb227444b89f4913f31ac4a28b14992f325c44f889d112e31ac5cd894f129a251458f8b151635325e44f889715ca27cc4a4894716362c7a486caa70e72243257ac8a515062bd2567c979153a2b3a5f1c04f07ca1d0c3fa82fd17c52f8602783e50e86153c01c8be0975325e453e8ba8954728f455182e7093122de45b85e909ea1fea4b3ca1d093a215c4b34c95943e12742e0856e972b241c08387d51729324e50f80a10e6e15ba648c8b7014205843fd4c8f936e111c3c5809091732294223822911712e4e45b84a70c461fea4d8c9b10cc216745c94c8d936e) (ReplayFast.packedGroup 6 0x2a0c4cc8cab1206240447e888919b625dc6158d4b09f62ef469b8c5b124232a422f8c6691b72bbc1ff890f152219ac4e780dd082a236c59e8739159608745d2837104b22d946098aed12b52eae2548ba3167627c260eca6717ce2c0c4e189da91b727c45a988db11aa236460e8ab514422eaa60eca7d023e30741f38d3d164a157409c8a3318661daa510ca2715ce194a60ecc1d1842100c5ef88e111de28845168a6f00422c1261fc86b17ce2c0c2a5831116ea2ddc2548d611abe2dac08f8a4f128e2a0c5668ba3195627c446a88d91632172c414804d187e30ec6108c5900ee093c5c68c2b15de235c0068a1917be289c5108a2d14962ad4582802114de238246bca7d16ea2dac08f88c3149e27c45a988d511ae2f9c5818acd167a1ce45658a9912b21f8469e8c5d164a1ddc5d58b5b0aba0eac5198bc9025e2acc6098aed17622d9a537ca7d14aa2cc45b28a6f16b228cc3498c8e985721ac581854b06222dd45bb84a91ac2357c5d1898d11aa23645668cdb15962cf40068a1917be292c4c88b04959729f408f8bcf1aaa04ba5e6c29108b62f326b6c74b0cee1e245b44a67965e23d448d8b1d13a632f458f886b1666246c58e89d3197a2c7c5978cad15062d5457a89db13da277c57b893b14ce14dc53c893b149e2a0c48d8b1d197a2c7c4ef824f1a8229543ad89771a7e34dc6b64a67975a093c6a08a7d0eb614ec43d8cd714ce32b443e8af50af6172c414804d187631645658c21185624ec4618a4f15062a5c387839d13ae34f46798a2514722d045638abb1aa22adc3db891d15522ee465782911209354609c855d0eb629f44f684171aa225c44bd896502722b1c3538285171631346278bcb16b231d438389e916de296c580829108b62e541aa80810c06199c5048bbb0a7125964b28a3294cf32cc69c8a671112339c5078b0f16a522e63bb890e961724ec52787b711722c2a47acb0f167d321649d8c8494cf0e745078b0f16a534e63bb813518ba34e45f58a6712f626644c989bd13a932ce3f08cb294cf29545948bcb16dd259655a854312ca28444f689eb14ce0f4447a8c5d1a4223cc5f54d5194aa34dc6ab4cb38cee2c6a4ebc8c30e1e2e861ce8c7c990b24745088c8493a72cbc6a348f39332264a69bcd3f0b6d22be5978d46965334fc2db4ba9932226c257bc9c115ed2ece1258a4f12fa2fb45d94d6994e635a25d9ca7917652fb649d800b0b5a2e646458b39896a27e257bcaf71386276c5818be7165e2c3c59f8af71386276c5818be712362c745978b0f16a631a45728cbd163e222450d89df16722fb410b8303175225141fb8d3511a628545948b331272178c1d981a3115e22f44c0897912fa31b45d68a351a6e23cc528891d0c2e00341b38cd707da2f4400789fd14c22ad42a1894313a62e844eb8b9c91e723cc4698bed0dce200418189bd133232cc5b08c7f15ae0b9c5098ba116822e744788a7317fe2c4c39086a7136a2e645568bd0915f2bdc4e189db16062f9c48d8b1d165e2c3c5a98c6915ca32f44ef8ba916720fdc4a28d3516522ccc1d981a30bc624e4596800f13fa2174457885d14ba297c69f48af962629a45328d3e93af2fb44008ad713ae2d82479c303133227ea594caf71386276c5818be712362d3c58f4ba995ee270c4ed8b0317ce246c58e8b2f161e2d4c6348ae5197a277c59c8d4d13e62a0c49d8ba91666178c1258b2915ee270c4ed8b0317ce2cbc5878b5318d22b9459c8ba9166623cc5078bed100222fc457898112fa2eb43878a3518fe26f465948af917e2bdc4e189db16062f9c5978b0f16a631a46a689f315ca2ce45d48b33049623cc5278a0f17da2004457824b15ee270c4ed8b0317ce246c58e8b0f16a631a45728cbd13be24ec5278b1f1aa20d9c66b48af975a1c3c51a8c7d18fe22bc56389af14d6092c57b89c313b62c0c5f3891b163a2c3c5a98c6915ca32f449d8a4f163e33f457b89c313b62c0c5f3891b163a2c3c5a98c6915ca32f44ef85e317da15546a7800f13fa2c4c5e088090aba150c4c48b4119f218444ee4cfd86ce335a594cd4114aa25e44ba89f91a7e2172659ccb306062ca45ce899919f932ce47d8cb29653060c4eb8ad09703092c2f18a4f1366322c5cc812f17a224945894a6b950233e409e801d19dd32163db8d1a935f24ec4d7832f1a9632145358b94975323cc57b89c313b62c0c5f38b2f161e2d4c6348d4d13e6293c5078bed12362c745728cbd163e22244ef88010ba2230c5d48d4114fa1d6c5c08977175a1c3c1ce8d3d18fa339c5a08a39155a07bc06a855d19ae332c4de8cf90a861c1c5198b29171d2e0657b89c313b62c0c5f38b2f161e2d4c6348bed1752230c6a689f3127620045c04d6d825e245c4958b1292eb12d43af89a912e9352e54189a91a952ea65878b5315ee270c4ed8b0317ce246c58e8c6915ca32f41278b1e91e72bdc4e189db16062f9c5978b0f16a631a46a689f312762a0c507891b163a2b9465e89df16722fb41818991135226544d1899913f623cc46e88f7132e2ea42cf8af71386276c5818be7165e2c3c5a98c691a9a27cc49d8a0f12362c745728cbd163e222440085d10606230c6b68af71386276c5818be7165e2c3c5a98c6912362c745728cbd049e2c7a6b6cd41170225ec4bb8b9d175a04d46b34ba99666178c1258ba915ee))))) (q (q (q (ReplayFast.packedGroup 6 0x254e4a98a9f0a960c445ba8b7709522b2c5718ba316752b2e4ed89f117462cea4a9c54b06222dd45bb84a9153e3584435895315962f7c6b289c314fa25e452a85e30a960c445ba89db16962a0c49b8a4f165225d44958c9d187d2ca652a8b291a8935962a5831116ea2a7c5658d651386276a5efca9f0a960c445ba8b7709522c645978bdf15ee299c2a5831116ea2ddc54f8acb1a82200468d886b095235844a98b19159a252c4ed89f117462d4c5c688bf17d625f462e4beb95de28d45f58a4f07da24e42f1891514e635a43538b99187e2f444b58c4e97d72c941738aa318fe2b1c55d8caa9a372d2c4e189da97bf2dac5ef8b4b13b62b8c5d1836717192f7e254894b13b627c45d18367171935062a5831116ea35944e189da920722fc51a870f18f92b2e54f8b19165e21ac2a5831116ea2ddc2548d6116662b2c2a5831116ea2ddc2548a9f1ac221ac599895314ce240c5a589c313b52b2e29d8b6a98eb2d945194903823e2c645978be7159a152c1888b7516ee12a410b894b1506293c49d89db11b2235447e8901120627c45d18ad718ea093c5c68a5514fa2b2c59e800d143235045ef8d390d4e04bc5b28a2d148a346c5cb88e1183612d4139832f17d626dc4918b430e0e318a63ac54b06222dd45bb84a91296276c5d189f1149e047c4618b19165e2f9c5668889042e20042e88af715321f8463a8d1914e615744e780dd049e2e3409c887d1a7228cc3538b8b10ea2f2c5488c849a73235446c8ab50e72289e5138b3c9a83252c63289db156a236446a8a2698eb2a6458c84a9129614dc4ed8aef13e234f45928b529a0b23b44628d04953f2c0c5f38b2f11ea2a7c5818be712362c746a688af197a277c5978cad15ea299c57b8c75175a35046a188c115ea32b44f68801146a0d9c66b8c7d18fe2b1c2dd8abb195535066a089791a72267466b4d438e1e350a63ac97d18ea317466b4a9f96062f9c59788f516062f9c6a688af10d62ccc5978cad15ea27b448d8b1d197a277c5338af7153e2eb4665888915321f8455889ed0ba2339c3bb8caa9563283c5878b529997332c29d8cd69997293c40085d1023e093c6a08a7d1966332c1ce8a0f161e2d4a665ca7d023e2a9c46188891a7a34645a08ccb0aba35a409c86a7171621d45e58a91190b243c3bb8b6e9a33230c06a8d18953f32b457a8a9f127614dc53c8a4f15062c0c5f38b1d154e047c6428ab1049e350452a89771a9634dc4f289e71aae24ac3838021162604bc1428c8d13622db254fc53b19ad299e5338c9716062f9c48d8b1d13a6255665e8b1e99ff2a7451a8cfe94cf299c6a68be71606225c4e189da99cb23b42fd8ce494cf299c5f38b03159a2fa45338be71606270c4ed49538a960c445ba8d5f1696276c4a989551a7732f44ef4be99332240c48088fd17d226544de8d3a94cf299c59788f494cf299c48d8b1d13a632f44ef8b2f15ea2a7c5978cad149e299c125893712362c744e98cbd13be178c5aa8af513b627b450d8af7154e34e46a088bf10fa21ec614896b12fa26045d683ed147a28d46218cad1a72350451a8a3d117e092c49b85e315ea27b45f489db14362a44492823519a22a2c6278a6314e62c2c5a0891d05ce1e144c4832f13aa26544cc8cab154604141f38c27184a0a3c2e28993174d26265398b41146a28f445f8a4f13da286c645812f16462ad440f898919562a8c23786f507a204141f38c3b184a148c5e68b9e98872f4442e800f191635544fe8baf18862adc31c8273123a35a45a082e7152a2a044c8899519562f1c5518b3716f604141f38c3b156a207c6658c250a4626242378bcd18a130a65338b2f15ea246c58e89d3197a277c5aa89db195a34e46a0887b10fa293c12589370bc631745d68a3507da30fc00789fd1ad22d041738c28953f335c4ce897906ce350264dc2731749338e47684c9136926765978cad049624dc2f1899d149e092c49b85e319c6092c64d8a5f12e9338e25a8ce2933b30fc656885d15060d9c6a08a551a7d31d6527824b0bc629e463a8a79149e092c49b85e3193612d46714c75987e003c4fe8af9162624ac5c483671a81326e527824b126e178c4928b13193604ba628c6f5173d313e4938929124a0fb4527824b126e2a0c2f18b1317021a9c097828504e61edc1978b97189a313c6288b7b174a31d41ec881f133a2a7c6468ba9183526764ce8ac29853293c42e8c8b156e003c5d789fd150609cc3db891d152a297c69f4a958f0a22fc5278b1318ca2a544968ab516f62af46148d6298bb293c12585e314f20fb461f85b1001e05cc61889fd15e235a463b8ad89a73092c49b8a830bc629544bc8d4f175734fc42e4cd1949e307431c8cd0995726545b74c3f927227e26abc13914e2355a533ca67187e299c44a88910a960c445ba8a0f16ee12a46558be7160635845d18bab166532ae6a68a66987f35345f38c9716052eae1278aa514fa2e3260ec11f0cee2c8a533ca6717ce2c0c64b8a6717ce2c0c2a5831116ea21ac5bb84a91ac22ccc60e8bab0a762f9c2a5831116ea2ddc2548ba3169619cc4f88b6b187e093c5c6854b06222c0c5668cab10d62dd45bb84a91ac2357c461887b10fa29f408f8a4f128e2a0c4448b1915ee24ec6598d3918ba236c49d8a7d14aa293c581854b06222dd45bb84a9174626344358d611abe) (ReplayFast.packedGroup 6 0x266c5c748af933622ba670c99b19c133764cd8cdc970b2e144a84c479336311a5bbc99b16ed2fbe4cd8bee96a32d444a84a4d9336293260ac99b18292cbe4cd8b2e975b266c5d64c49961e2d4c59a4af78bc62cca475c3d3023e2a0458d4c1b87ee307247cc8f9197d250649e89411835325619a8cce99df253c5f089de9377089c6794c359336253c4a68c3495ff28540ea8cf4992f0ecc64b8afe92df266c67084b107662f444b78c3e93a30f2c1b18cbe996332c44a8490193362dda67dccfb166523f62cf88fd120227444dd89bf19dd324e4a6894716bf2d7c67d4c8791fe2e72667c89f1abe27cc5cd88f9929e253469d48ff91fe23e44de899915b52556415889f12aa357c66748bb990e22ea6aecae5166527563428bda92ab253c4a689549acb35944fd89bd138227526b2c8dd19d127ee4cc89fa9387270c664c8fd120233ba5dfc4250b9e2efa564c617142e27aa4e3cb33197a093c0d389c690e3266c5d1898d19f621c45a28b33049e069c5644ca18346178c65048fb91f623f4664488f8d6225dc447496d918a2b044b6496b8bc625ac6b24cb9919a116c65c4d2b948605646954aa391822a8a5ebca7d12f22f5a5f1c9f717c522864508d5c91ef23dc649488d911a3252696c97d1a59243654b890c95d725e45754b1b8fc22c6a5c0c937170134be1d98d2e9a9f24e46a74b1992fa2c62693c97b1a4d222e478888a91070cd44414cb591d632d266cc8c119b1344e4bb8d12993325dc64c4d5f968a357a6adc5e717f1296652c8a3299f733ec5724ce992a226444ca8ce898c30c4459e49519336254266fc45f1439317e51c813d16c128764068a56959728745654adf826a2b5267bca130c8e17b467b4d3991de34e24e1c9c315be26544cb4b879386152c5c38cdf18bd2e765ce8c6092af270c4ab4bf193862fc25f9c9c317e5305e4e18c169a3b270c56f49fb93f63182688cc6113f634445ce8d1d13952ae642d8ab8950f29fc5438d5a9a73290c12082c51911358e45f8d62944f196c26a8b78963f2f8458f4acd90fa32ea58cc14d1621328e52588e90dba226e06f8c8894af29f44f3491f899e0c2c4d0490b9216247c4fc487382b234a265dc8e9148632ea682c7151a0927d653d856d16212cce5a28b32995b2b945c78b5318d135366a68b2f19592dce48d8b1d13be32f45978d4698c30c0c4ca899b12a231845b94af593ea2bd2438c87110da20ac4398a569a03314c04c488f847e0fec447813f1a01225644a889b1946227a5c7cb0f16ee2bba5c1cb830ea62e3a46acc5f132a265a4c7cb8518be263c4cb48d994ca2c4a524c8f11491348e1258d2293b724dc5418d4f10ba322c01d8c189ac324e41e58263121525761f689391a9e25745934d0d919e27646868c8299b328bc66c49d3910a1ddc2f3890e9773204460c4aaf97722aba435c93907da2f42551ca2f1545325e4c08939034635945d58a5d14ca3282583cb0715b92c0e5878c6c92a327044a8495393fa35a2664c369199125464a8895317ce325c581495392a625344a78951163e32f45978d4692a3254c4a6894f12a2152c1888b7510d62ddc25489d317ce2c0c6b089db197a236446a89f113be2e8c58c8b33076624e45668217151e21f4513887d151e24e41d983ed034634e45f44a2796d60d9c5c681a312f229f46978ca1156a29445134be997a2282c5304acd97ce2c0c5f48acc9633254c2a5831116ea2ddc254895113a62f9c58189db174627c459d8b53129e25346b08cbd13be235446c8b19159a222457b88c3151e093c29d887d10f62e345b58a7d07ee31242e88801042e34e44b08b230d4e04bc5b28b8b172e304c5768bcb16de0fdc5918b6507d20a1462a8af10d4e2e5c5c58a7d12ee223c5888ad3124224bc4b4845f0e0e27343a58c9b1ad927364de89cc96df2bbc5b78b03159a333459e8c6111c12dbe5b7877707fe243c68c8d3d1522273c59280dd027221d2624c95313a62f9c581895113b62fa4566496187ee230c2548a99090625844ae8d1915de273c69e80dd082a2c9409c8c49186e07b41b88bc308a62e92571ca6d1625274e59788f512a62cbc58789d3129e25344578cbd13be2b8c46088bf175a2d2c6364ae393a624e44a98b2f15c62c3c4a7894d115e32f44ef83b316322bdc51f89d312a62cbc571894f129a22bc65e89df16322c0c57a8af7178a274c4a98b2f129e25344578cbd13be2bd41b38cd701e225f449c83b309622f7a5e2cbad178a068c49c83b3154e12c41f68bd1001e27f45308a110c2e0034258893907da0ecc0d18bd1001e27f45308ab507ee307450a8889143628d446989ed195607545fe8c2315c22b9c6ac83e71286347c6044bc586ce2f1251fcc6d14aa25e40e88b4b175a28fc1e58b2d14fa32845328baa947f07444bc8939142a0ecc57a89ed1112068c51f8a7d1942294409c86b1123a2d0430b8b6f145e0b9c0ea8bfa969707444bc8a55076634b25fdcbfb18f935960d18a5f14d232825efca79194229a46964ae392a62cbc4a28d35161e2d4a696c939130603c45d58b2c93a7274c5a78d2c93a7254c59789451a6a2c3c5a94b6987ee03a4356811f0cee307406e86a716ca2e5c1f48ba504e62da24a9c953192e2c0c5f3891b163a2c7c4e98cbc959723bc5ff4a9f918234f2585cd55025e047c5858a63179d)) (q (ReplayFast.packedGroup 6 0x31e45b049d998f227624e7c9cf17cd2dae5b58d3a942726645094c0198023592605cc0b1ac92ffe5ff8d64939726644e548e395f6238a4b6cafb12d926164888984964321dc59049439622250a43fc91110fd320e63c8c82990331e46404c7f98f231fa63ecc7918f927ae58889ea936b2bec4da4ad595f62b524d0cafb1341243e49f890e9337266c4504bad95f6231418586b913412ee64d48bb899ab359469d8b87131e334c1888d2b19a92dce5778b0296cb24fc5b24be797ce34ee69d8b73175a14dc5b98bad1a76120c6a64b7396e62cbc6a38a6316662d3c4578c7912362c745978b731a8e32f44ef8d3b1532297454f8b4114c62ccc4618b4f189231f451a8b03027229544698135190e25ec68e85b7122d22be69a8b0f16a5298e69d81a314c534ee69d88af165e2dc459989390bc624945d98bad165e297445f8a35183a350c69988d518f22ecc5d68a3514ba22fc5978c1d1a8631fc5638d4d149e2fb44578b71166625ac4c08d3b0bc624e457a82630c722f445c08c8b046a29cc5df8b411212358c6814925960629544bc892510ba003c4fe8af9171224ac46c8d3e983b35945888b7317662eb469d88af16e22ccc2f18939165e229c1d983f7132a26f44e089c3161e0c445a98b3515fe0d9c658826317a2003c4fe8a61183a2ad412981ab198e27fc6668cf89233266448c864b173925ae69d88af16e22ccc2f18939124a217400789fd17da0fdc4b588d91a7d2fb642e8a5d117e2ecc5d68a35115e2dc45998939165e35346a18a4f1a66322c31c8d6c924b34ec4578b711666178c49c890b165a12d43af83b3124a35345418a4f191626cc0978c4b14be2c4a5d9cd3b115e2dc459985e3127225f453c8d2d1a9a293c5d98bec9a5b178c49c83b312d634b24a8c97d127229540e88a7712a2249c5968d3f10b92dc65978b711606295463b893b150634ec5278b3718f234ec5978b7116061d6c63b8a4f114a04d45d28a7d0eb6293c52a8977190e347464c4ba5975a2c3c5a98b3517422d0409c8d690d4e2e2c48b897b190d2cde4698bad12ee226c4d48c8b0076306244dca7d0eb63262469c93f128a29745b98b2f1112359c5078b0f16a5326609785b7162624ac64c4b71952622bc4fb4b1792fe26ac58b8b71049131de5b98b2f169e34d45878b5294bb2cbc47a4cc39aca28f44678cc294c7092c6a64d6398f233640c186b91ac52b8e5318ae291b3297446c4d639222358c1e188df1809321e4e08c869a6731e46994c8793322e746438ad7142531263878c48920f31e463e8a3919a52dce4158b7299a7334c48389c119f1334e4de8b469337225c44e889e938726f44e089c29ab7359444087e7142a356a618cc7907fe2d7256cc8f90a6e29e4527893b128a178c5d9897d17db2fb456c8c31187e266c25a892519a530c62d8800f186227f46b48c769a3b2a0c4d489ab1a3926e64dc8ad69a93234c6a44c159292251c60a48e99aca23a42d7889a95f71b9c6b249578f523592588c2171ac921de1c48d6498f320046b24911821e359249fc5d11ac924f649e893f146528a64468a28957f1c544888abe92bf344c4af8c7896e324544898b7114f221dc588848312ad2c664be814d163224e41318afa9a03340459b492992522e925d0c8cd17412b7e1258afc92e329e44b848d191a223b456f4b7f901a29f44a7894d0d222dfc3538b8b1aae29324fbc9f71665262e3f0893b131525864aa889f12c1325651c88cd16ba22c464a4933926624f45e0493397322934498c93112662cb2664cb7709522e8c5a988fb171a2c3c1648cc8999b29145644ad1937a270456b8ad09a072e744cc8a1313822b5a4dfcb7709512b6e5728d5f0aa62e024dcc9b9137e2b6a676cd650dce33b246ec9ab0aa62c5a664cb6b165d27ee66489fa9387270c4fd4cf791ba33da688c8dd1a21343668689fa9233237448c4cf999f227ea683cd0713f5345646e8d1499e333c44fd4adb91ba2b6a5a3cb4713f52b4656889fa9807237460148df91ba237a616c8dd1859301e46e8c0694272374509488d91ba2232602c8dd1809241646e89049407280c4fd49cb91ba272a5aeca39119a320a4f1c50513c61a7c5ae4a4189ca29046814d1d9276306257bc89f15ed32964fd8ca5132a265c68e4bf594aa25dc5fa4c9b896225f46a74c61970e2abc63049fb91ba27ea6b6c9951961273608f8d689173221445c4d3b92362c744578d3a962314dc58848b19162320a4b4ca8101f22782458c8b118fd2b4e4e489de96af28cc0758b5698ab31e44af8b1096df122c4f048f998d22b946af88f89827293c2f1824b178125c60fe897093ef271c0d3824f13ed2d96442863f1171258629d8b3292a329544be898319322b3c57c875f13522fd246ec8dd19d128166b28801140924d649a893118312fc6489891517e130866b28ce911ba34ac4ca899713f6329468e4b1f9056253c4a68b1e9abb31a44e88d5c91f72e8c6b2810f16a62e346b18b24953f35944008a9e974328bc0c88ba0983f307c61088fa91ef048c58b4c41918a23b40be8ad497b704e45ac497192fa2c4247dc00d143223ea5eccbd912e22f6a608cc1111ee31024cdc24b1659247e462891e972328645c84a078906281a44ac99b112935364cd8d4c96e7266c5b9498f931e254246ac8d512a132b64cd8cac971f) (q (ReplayFast.packedGroup 6 0x2ccc31f877719ce2cfc5c78cb9149e2e845688ab50522255a691c97903a224ec53e8a4f1a46092c4958927193d251652a88f9105631a457289451a6a28546ad8cf516661d6c54c8979076624e453e8b2d194221745328d3e974323e43ad8a7d17422c942ae813914661a9c5c58c6f16b225ec55e8c8715f6234247ac8f51192221c63688f9110e20ac1b38b6b0a8623e44158ce91a72334a636cc6d171e23e4415887d156a251469a8a1515fe2e1c1888cd51a76185c4f58a4b131d335639c80f919a9341e2648d0710d723b456a488791f220ac6348ae5110e2dac435888716d623e44158b7709522e8c581893911f223d41d9888716d6232441589451a6a0d9c5478c6d034629846978c97171e1a9c45e8aff17322e1c5e88d6b0622321c55689cf131e17145a44b0386ce27ba435c53b1665221e47c88f5110e282e25883b303462984505886a910f2ddc6348ae51666221c57789f71605232647c882b11ea2ddc4648aef16060d9c5b58baf18d22b943968c1b0d4e04bc5cc896f13ed232647a89451a6a2ebc47c882b142a31a457288c9128a34d45d78c6915ca23e44158ca518d22b9447c882b0a762a3c5998d5d04a60ecc49c8be8994b2dac65283d311f20ecc25883cb10d6003c4fe8a60994b2ccc5408aa49193221c5998d5d076624e44648b6b151e0fdc5e8800f13fa2c8c55a81ab194a185c69d8c210621329621b8ca51a7627ac5258ce8994b0c446528d2b19d1232647c83b3096221ac00789fd1835221e47c882b11ea251469a8a15110e232419a898717f205f44874baf98d22b9447c882b0e96098c5b5853b166523d66348ae511ea2ddc5d78a0f18d22b9447a8b33119226440718b6511f220ac29d8b6b023e21f45ae8881152e32fc5bb89f113ae359c5128a2b14462dcc556817d1966319458886a7172e2f4a5d7caef13ee2c0a4c8c8f516ee12a45d1899113dd2d766348ae511ea2ccc47c882b16ba31a45728a0f11ea2ccc4648b77175e31a457288f5166632fc50788f9122a0b7c26a88eb1962271c31f8c6d171e233448c88b316c92ebe5d78cd296bb14ec5b5499198d22b944fb48c9919a23244c84baf96e631a45728b33175e0e745ae89d9003a2b42459c8b3190131966328c6915ca23d459988c311f220ac65f8a4f141e2ddc254891515322a3c29d89c716d631b45c78ba10e1e2c9452f890698cb23e465f811f18ca150c6694a5f8aba150c5194baf95de27dc58148f591ea32fc47c8baf14be2a046a788f9197e2ebc540824b126e293c4158c2106222b7c5c88c8a95bf23d45d78a8111f232fc52f8adf18420c4412585e3126e293c42e8c3f117a35ac4e78b81173a272c6958ce89a9f2dac6a789c30621353e1258adf0bc624dc6a783ed15be092c2f18937149e26a464589db073e22f46438ced139e037411a8d6b0b622bcc4d28aaa9a9f21746a78d6b117a273c6438ced8e2a33b4682829519a535ae2c0823517a12e060c98ced01be33a261fc937150630fc59c875f189626ca56fc5e315bd2ebe47a8cbf175e32fc12588f90bc6293c5c08cbf126e23e42f1824b1ad6293c5bb84a9105610dc4e183111a7628645e08367144a31b45c78a2f164a35a40978c8b156e27ac55a845716352f0647c882b11ea178c65f8a0f06ce31b45c788c10e1e34cc58d82531ad92e065b583ed0a862e045e0827312512ebe5d78b6b12863084188494391f220ac634894317222b6a4a1c8f910562e444a18b8104c6160464389cf1a0a037c683898e928723e44158c6917222e0456d8aad0b02321c4a189ce95bf2b7c4c08d1d10b9250e4628cec97232adc3db8d3b1722334a5d7c24b11f2293c41583ed16162e0455b832f04e62ebc55a89c3062234ec50c800d128627ac5228b46939b1c546764baf87da178c5e089298d4e2e645cb892910d52c6e1258a4f17822c6c3538b9915fa321c651898e91eb23e45bb84a9174620ac47a8b6b06ce27ba4c8cb8f18d923d665f8a0f09522e8c47a89ef15de28d446388b1132226045cd4991946a231c4588ac715762cfc1f6824b11f2178c49b8a4f1056353c42e800f132226a464589fd175e276c13989cd14be2c945898c13032224b42a18d3316f632c45c28605190e2b346694b9b95f6321a5b9ca3b14722dca4f9cb9b13e53106620894f129a2b4a620ccfb1292251c5694873948e21ca59cc9391671250e50c8942981f12a45d1898c92870da44a14cb58a7a32d2694c2c51a51318631f8ce69a9328f45778d4893c7214456a4afb83061ae45684ba198f22e82468cafb11a1325663c8c9492af255c4f14b5d98f22d72588cbe7162231825c8cb11172122c663c88b092cf2bec52388ed058a259c6208c0e9acf24fc6b348b9927e22e2520ca411ac9247e57d891e99b331e466c4ac996222b2262fcc7918bd26ee63c89ba95ff2bfc6b24acb9596359267bc99919ed29265248d649a5334a46b24d399a72359255ccab91ac92b365668d649a5734ac6b24cbb99763592671cafb19c5328e6518d649a232664688487390e6359267fcc7919fd341657d8d0499cb2bec6724aa398f22a8a4ebcc7913ad240e63c89029a2b266468a4aaf96222aba5a4cafb169133ce63c8cf299cf24fc6734cf599ea3592441c8831ac9343e6878d64997332e46b24cb5996a35925fccbf91ac934ee59e8be696c3) (ReplayFast.packedGroup 6 0x2e666698b9916f623dc688895d0ada3312617c7e5185d23de4e388f7173225c44e38b99186a23dc5cc854316f631c455e8b77095229ec5af89f6986b24cc5b5497192fa24cc4b88b6a94f729ec61a8ce10906001c09785ad13c231cc547896315c531c653d8a9d16ee12a447d8c7116be27da638cce10906130c2d68c7296f72ddc2548ba3167530be3978be292670d9c1e68be292e329ec4b881fd04de150c005885513fa24ca5cccb9919f1267e49c8a550ac20fb44cf85b7056a2cc457c8bb9185e0dc40078b7b18e22c9a683c8c51a0d2e664e388f7194625dc4c18b77095229ec5cc8ac71a222e8c2b6898d167624d459d88c511da04d44da830b19d22b4465a8972926b31046628abd126a2dac06f8ce8973329ec4bb895514aa260c6748b9916ea2dac5748187127a25c25ccc9c716ee12a453d897712aa2d7c5998b9914f625dc4aa8bb697332e645b54cc5918a2b1c4ec897296eb1c1c49a4ae997ae2ba44b84c6b96ea31aa6adcb751ab526fe5ba89bf1989310644c8c4098d331a45ba8cc891f723ec634490196ea24025a2cb45117532b65ba8cac971f2dd45c78b5299ff33fc63448b7968a22da648cb4519212e4e5a28b929a77270c69d49c9913227225bbcb7516ed228e5a2889911452e365c68c68939f270c4e74b6b96ea2daa5f1cb4511322f8a592cb2516a52cee59d8c6897ef2d1444c8bf6973322645a284850a762f8a49aca550ac224e44f38d3f0b6d31c63918c7099472dd46348b7709522e8c5c6494191fe2e724b9c995196133e64de89c119f124f64e185ad127a25cc47f8941173a2a246518d3a927b34fc2d64bb78e0e295453d8983143a150c40685b717162ed45db86a7127a268c49a48f791ee2e644ae8af116ea20ac47b8b9912ba2af447c8b7510562af4674836707862dac53d8a8f0a86315453d800b10aa2e5c4378c4517aa27845bc8b83132a270452d8663125a24bc54684c313d1315662a897f11fe2e7247cc9cb19d20d9c1e188f895e32dd45f98af116ee12a45af897113ed25465ba8c6916ee12a44a848ff9426270447f8ad692bb34441e18ce891f32dac5ce810d162d25a6544896897332dd46348b7709522e644e18b7511ee2af44c188f914aa25dc53b89210b6e2e2c59888f506e22b1c6888d05139e2ee44ae8b6b01be33a25cccba3167525761fd80dd082a2dea5dcc565177123de5ba8c6916ee12a447b895d17322e8c59d495d96ea31a45bb84a912a22dd447b8b770952257447b88bf105629e45638d1111da26841858ce912ce2b424aecb5f13ed2e665ba882b16ee12a41b38b6b17322dd441588bf06ce2dac258897d01e225740b98af114022b1c68889d913ea334a500cc69153a280426188fa97332fc45cc81fd193525465d18b3a94f32dd4634882b153a2ddc254836714f22dac47d84c312a2130c45f800b16562f744e1800b169a22fc4e689cf0bee105406e8d3497bb2f744e1885513fa21bc41582f319d234a455c8a8f144a34ec4c2848b153629625eec9cb173a26ac4bf810d134a2f724a8c48318e5232e46588ed17fd32ce6628b3291ef260c47b893912fa32cc52a895101e22fc44d18c4a91ef31a45ba882b16ee12a447c88f7158e34445d188ed167623144d0830b19d2259c56848f796ea2ddc2548ba311ee31a44e18b3b131a29dc4158889118a27344e78d1312be002c5a68b8b0b5a17dc53b897714aa260c4d289a71a7e048c5478aab125e31ba689cbf319f62bc409a8d131532339c55289f2996731a45ba8b7709522e8c5c648f580162fc44afca7712ee257a47bca7712ee260c6698a55190e26ac0c389210b6e2cc44d48c19049223da543ca55135a20f45438921177216da69ac9a5134e2aaa47ccb7518d22ddc2548ba3171922665ba8898968b2d145bacb751387270c1884a3b947605244c24c39873a30e255fc8ed13422b5455f8c7e912b2ed45f94c39866a333a692c9390aa630e4692495599c216b462a4cb5948e32d24a0cc15126a250460b490f88f6243a449c1d51a1d21b63258ce2961f2c3c5a9489991322ddc254489991322e8c4c64899913221b44498954968b22545a249d991da132456a499f93ce267c6374bf3922624545f94c6b937e31aa51bca370f7a27626adcb7709522e8c4c68c6a938f2f944e38ba309522ddc5ba89c30621271e4c68c6a937f26fc4c6489196be2cca49ec93d17de2fcc4968a4f14652b96383845f13962e725dbc80d143a2edc5c14b5396a631a24dfc9bf1745242e49c85531215345640d8d15173931a66348ae511222ccc4e38d5b11f220ac69a8a8f13860c445ba853b16d623d453c8cb31ad9271e69a8c6915ca224447c8a4f11ea24544e3893b13860c445ba8a0716ee12a45d1898313de29544bb8d3f113534d66348ae511222ccc47c882b11ea34d453c8aa4940f281c47a489191ea224456c8d3493eb27d46b6489191ea23e44488d2d141d23d647a8b7513860c424c5c639131525165218d2891eb23d46348ae511f220ac4a28a7d0eb627445998d5319662a9469a4d5391f220ac6348ae513a22ccc29d8b6a93a323e43ad8a7d14aa274413189791272354c567885d001e24ac4fe88d91a7d356e47c882b1112356c3bb8c61166925166b688f5128a32fc50788f9105622245bb84a918d22b9459f88f5128a32fc69188f8967f)))) (q (q (ReplayFast.packedGroup 6 0x28d44638c7f19d220ac4448acb06ce2dac2548aa119fe2a6445a8cd910062c944c28a75151e21ec55e88e51802150c50f855d16461a9c1428b97189a2e0c49789e892a32e645c748cb916a22244654cd396f6334c4e38b7709522e8c4c68b9912a22c3c5778d111a9233a45408bdb126630bc5bb84a9174626341378879078623944738abd04de2a9c4cd83ed1a661c3c6678d011a76224c50b8617155d34ce699898111fe2e72499c93316d534062a18969043a340243cca81118e28d45bb84a910fe261455c8be310f234ec5658aed10062f3c54c8c7c97b7271c5af8bdb034e2f8a5edcb5f114e2f6a699cabd150209bc1f68939118e28d46998c7d153227e400788d513fa2f54684495196ee12a45d18b3b12a234444158ce906ce2dac25889cb12a234444158ce906ce2dac4448c41118e2ddc5cc8d49159612a447d8abd0a862a0425889151226282c5f88bf3182e2e5c629812f170627844968a6d16ad23ee415836716d6150c5408a9d11f62ae4576855d1a7629445ab49cb93962a1455e83c3173a260446e8c9716562fc2542c36716d62ae46948d3b148e2a145a3495192a233e4478882b18d6344462088c716ee2e646a4888909522a0457d8ce906ce2b2c5b58543023e26f44388a331646294454c8d3b1a1e2c544fb487196ee12a41fb8870937b1a9c5958aed157a26944d189bd138223fc6788d6d13aa2e72576c28518a604bc576836716d6150c477887d118e28d454e898511f6200c5138d331962270c6b28be7191232dc51689c51679229e453824f19f523c662088f118823444415888917fe31046888b77095233fc54c8ba3131a20ac66c8b2519ca2f641b38b6a97ff2e4c5bb84a919fe2a644638a3518fe20ac5ff8a81023e2f645928c8708d6043416f8c9115a12ffe1b38b6a91e325444e58b770952344467f8a99118e28d463f8ba3131a20ac44488b51732352466c8b61164a280c4788a4917fe34ec4018985151e0b2455e8ce514e62dac486810d1739225e44b88ad180a291c6054c91921a292469d4b93918e28d445a8cc31726324404d8c0307862afa5ecc55d0a86047c59186a71656269447f8b9d021a0b7c5ec4ce596ee12a467f8a99118e28d463f882b111222d46728cc31a0a2dac39089cf19c6093c46a8b6919f531065cc8b8e9a232e646888c411946233467c8b7709522e8c4c68b0f15de2dec53f8979158e230434c888b15f2295c0368cef186523364e38b77173231045878aef1a222b1c5af8b7709522e8c4c68b7b119a30e46418a2b19e6243c667817d1105222e4608a991906320467980cf199e222c5684af997162be45da86a7001e24c2620cd1118822e6467c8ac716ee12a453f8b8f17462c844bc81d1167633645928139165a31ba590cb8f10562b1c5bb84a917462cec66c8b2502721d6c2ae8b2116ee12a466c8b250272230453f8cef16b20ad44768d3096432c845988249137e33dc64349bf973a01b4351897b134625cc4d28aff15ba26fc0868b330a762daa590cd4512f630ce47f8b9c91db34144e7882b1112286c66188ed1182229c2fb8c3301ba2dac2fd8b21136a2b54185872101be237c6168c7f180a2fdc51284e5181933be4768abd0e0e2b542fd8b6a98832ddc2548ba3171934466888ca3188233e447f8cee926324c46538bee99df2ddc5cc8b0f15de33bc55e8707030e2dac5ce85fb11ee233c4354cef96f633bc4c68b7709522e8a677c97916ee2e645878aef19de29fc34c8bd70b6e2e2c67086a70b6a2d8c684897299df33bc4608c93137a270447b8ad11a1a222c6798cce9a1b31e46864cef973a23741248b3117ad21b6467886c9a13094c2718d089883310467c4c93819e1ae46404c419a22328c6208b7a96bf271c5bb84a916662d7c6498cee988329fc4e38b7717322c3c57784a918821c1c5b58c7517462632620c8ff16ee29fc2548ba3188122464e38b77095222244428b1f112131064e38b77161e2bbc4c68c4118ea2dac4878135173a25ec693824916622872487c8851182359c6678aa5066a243c5f14c75988207bc24288851ace2f8c5edcaa5199d34465bb84a91a222f6c5cc8cf918ea33a45c788ff118223bc5848b6b14fe248455e818710e62eb2490c979122a244c49085b716622be460b8249001e0ecc46e8d61173a25cc06f864b13b131d65bb84a917462e32688cba316752cb60e889791272245448985b715f2305c00783b303462cb2584c97914fe2c2438383b3112a24825edccf916ee12a45ed8ce911de2e646888b8f18ea23fc5cc8d1114fe20ac6748b8f07f61c1c6988b7709522dbc38383fb14fe16d46628a8896df2dbc4de89c113f6229c38383fb1056230453f8d0b10d22a243534c7596d631d455e818710e623fc5d64c7590560b145bb84a9174626345478a7f1a62229c1fb8c751a762ae452589610a3a2b225edcba316752eb65ce8bad15a131d64b480f914a231d40034d3196ee12a45d1898d17e233ec6988b8b153e2f6a544ccd917162f6e5ed8b2490d32a9c43489bd138233c44b983d313c22a2469d88f716fa162c41d81851146307c4828c3d154a28dc58648f78d7223da5b7cab91a5234ec5168b6e998b16d45958d27173a1ae40c18ad09a171d6c1fb8d0a96df29fc3838b6e9a232ddc2548ba3171923de0c18ad09a172a042a187071a15) (ReplayFast.packedGroup 5 0x34e455c8abd0786321c4ae8b1693530d9c5b54bf5928e25245fa8b77095226a46af8b8f132a2a0c68889ad16d629dc4bb8a551056265c67c8a8716a2250447785fb11d2037c523896d15a125064a08d1d030e28c26afcba3167526a65bb84a917462e325facc47194632b44d48bf4995b34446568d5e935b34445418a7712ee295449d89ad179616dc4d48bb918321d7c44749ad9a2226b449d882b132e2d441628d3f19762cc269fc9771a7d28c62db8a3099f333e46958ce897eb3444541893b13462fd24d6cd11150624ec52a8977135a008451885b71352306269fca8314aa33e469f87070b6e3302452c8a51a21251e4a38d1095072a0c6884949929234465bd8d111306271c45f8a4114762f8c69c8ce89483260c688824119d1260e68889831482007409e8ad0948329044c18c5f16f5290668889831482007409e8ad09483290464a898316ee12a449c8c8317462cea64acd111306325400e813d15a132564c18c95196633a4688882b128a2af45208d2b151e2dac618897b13062ddc2548cd9164a2e8c538898d1a622bfc5bf89729863260c6888c311282290c6744c31818e30c45ce4c95992a2d7a520cb7709522e8c5c64c31803a04f45094cb396ee12a45d18b3a95ff344457f8c311965317e6888c5f118228e45bb84a911622e8c4c68ccf14822b42641c1d112f223046888a3916ee12a466c8c83164a2a64538813915d631bc1d98894992b34445bb84a9192a2e8c4c6498393062dea521cd1114861c9469488d110562d7a4c1cce919462e3c6888d2b16d6260c563889113c6158453b89771282117c1c089a313ce2694583489193062b1c53b8d11138e2ddc254889113c634545988b5f11861ddc6308ba3131a333c55289d308f62f8a4e9c93f13a52cc66958b6b12ee20ac4a28abd14622cc41248941134604344d28adc93c723bc3928cbb118a278a4c1cd111a562dac53b89771306295447a895519be158458c899f19622b144a089ab08be3492562cac50e4a341a66fc9771a2234ac5b58cdf11ea2d7c4618d1111de1c9409a891f11c62b4266fccdf166209246938c8699bf337c4a048f592ee344441588f5128a2e2c55e8a309a2b34544b94a139372284a4cfc13f133d2c5e0868b169a2334446748b77173235246698ac712a212a467f8ba3131a22d45508cf8916b28d44638c7f116222d4667899b115622a44568b45146a231c63f88b519b22d845658803130a2394600888d11323042446c88d180d2d164778acb168a22dc62b8897145211ac472887f18f62612550cb7709522e8c5508b3a9453225c454846b14512a865bb8b991a9234444a88cd3158e)) (q (ReplayFast.packedGroup 4 0x12a45d1898d1162227c4fb4ac7914a34445c68b8f16ee12a45d1898d158e2a64481889f049627da563cac7158225cc5c78b8d10562ddc2548ac715460a441d5845b164a280c5ec836716d525ce4b98a8f1a222a7455d895318d1231e5c688c7171d28d65c68a35171d2a7654e8b8d9a222e3460a885d1946337449d8a4f128e25e41258699167226ca4a3cd11128e25245c78b8d188e2dec6678a051316328c53e870f113a230466e85b513be24044e38885073a275c0718d6716d6320445c8907144a288c51c813510a205f45728ac712d22c425c6cb7709522e346888d2311fd2e365d18b8c91ff23fc4528b8f1056222450d8b7709522e8c59d88c1131a1d6c52a8b9d19862e6c66c8b2512a625cc4dd886d113e1c8459983ff1901254e6888a4f0fc2254c4c54a559a222e3c3ad8a7d149e2ddc2548ba3167629544bd8d1d025e16dc6a2813912562c945898a99153d333e4528b77181e333a4e3cb8f138e31d45bb8c0e9203251c48089c9095233ac5f2498b9a22293c4c54b9b97362e3a4ddcb8f12e62e7432589ba947b28f45c7cd11171e337460a8cad10ba14dc527893b13662fd44be8a8f16712fd65fa8d5b17c92fd64a48947171e277c5fa8be117c6093c5fa4be3834e2f8a5c7cbf5171e20ac4d48d110a6e2c2c69d882b19d2) (q (ReplayFast.packedGroup 3 0x28d44eb8b8e95fb2bf460a885c929322944a489de982b229460a8d10914b28d45c788a5147a231c4158b9d11fa2e6c4588bf7116e28d46888b8f171a2ddc2548b9b19fe2a645ce8cd916c22c945098a491a76294c6aa812f151e35a245bc8b711122b2c6744b9b97462e6a5cecb8d171e2e8c4158b9d11ee2e4c5c78a3d146a231c5c6882b11ee31fc5d18b9d1196200c67483c313092e4e4448b9291ef2e3c5d188f717392e8e5bb84a917462cec56388c7146a2e3c5418d11171a229449d8b7709522e8c4c68cff19b222c454c8b2513ee2a4c4c0890b001e2eac4fe8a6915ee35a24fbc8a5146a231c5c78b8d16ee) (ReplayFast.packedGroup 1 0x2dec6678a3513ae240457d8c8715fa092c6884afd951e2bf2667c8a5199d2406480894895f72bec5c74a35971e28d446388b093af))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80000002000040040040200000000000440000020040400000400000200 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80000002000040040040200000000000440000020040400000400000200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro d mem z inj adj ends l holes seen dbl _s _n orient j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12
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
  have b4 : plus l z d 4 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 4 = true ↔ (∃ i,(z i).2.val=3 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 3 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j1.mpr trivial)
  have b17 : plus l z d 17 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 17 = true ↔ _s 16 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 16 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j3.mp) (eq.mp a))
  have b29 : plus l z d 29 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 29 = true ↔ _s 28 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j2.mp) (eq.mp a))
  have b33 : plus l z d 33 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 33 = true ↔ _s 32 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 32 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j11.mp) (eq.mp a))
  have b38 : plus l z d 38 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 38 = true ↔ _s 37 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j9.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun a => (j7.mp) (eq.mp a))
  have b76 : plus l z d 76 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 76 = true ↔ _s 11 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 11 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j10.mpr trivial)
  have b81 : plus l z d 81 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 81 = true ↔ _s 16 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 16 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j5.mp) (eq.mp a))
  have b87 : plus l z d 87 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 87 = true ↔ _s 22 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j4.mp) (eq.mp a))
  have b93 : plus l z d 93 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 93 = true ↔ _s 28 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j6.mp) (eq.mp a))
  have b102 : plus l z d 102 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 102 = true ↔ _s 37 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j8.mpr trivial)
  have b117 : plus l z d 117 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 117 = true ↔ _s 52 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 52 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j12.mpr trivial)
  exact peel_all [9,34,58,66,77,102,106,153,162,174,186,205,235] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b29,b33,b38,b51,b53,b76,b81,b87,b93,b102,b117]) rfl
