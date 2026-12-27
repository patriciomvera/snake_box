import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 44025258081)) (leaf 101716972740661)) (.fork (.fork (leaf 450892194535) (leaf 911196409186092210183895384112)) (leaf 96214716899343))) (.fork (.fork (.fork (leaf 56728311) (leaf 53328528793617)) (leaf 138005018599603)) (.fork (.fork (leaf 106113677861009) (leaf 4440501)) (leaf 4391255)))) (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 51517563)) (leaf 4243763)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 625)) (leaf 4473301))) (.fork (.fork (.fork (leaf 4563499) (leaf 67627683438643)) (leaf 4407783)) (.fork (.fork (leaf 128106594902153) (leaf 633)) (leaf 66524279119913))))) (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 470624609051)) (leaf 51132727140365)) (.fork (.fork (leaf 136905372803241) (leaf 1084509830141125496230477217846)) (leaf 1153833264669796396540917596242))) (.fork (.fork (.fork (leaf 4227425) (leaf 66524816023605)) (leaf 50333204542)) (.fork (.fork (leaf 139103322218653) (leaf 643)) (leaf 117110136316053)))) (.fork (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 4505987)) (leaf 122606352326811)) (.fork (.fork (leaf 469013799703) (leaf 827006209981051255601953849414)) (leaf 4407803))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 52451565)) (leaf 121510330736837)) (.fork (.fork (leaf 437334549187) (leaf 473711993635)) (leaf 66528306044981))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 10 5 (by decide)),(monoC false 25 9 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 6] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (missingC h 30 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(monoC false 30 11 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 4 8 2 (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 47830433718279)) (leaf 841863304062539150880236142612)) (.fork (.fork (leaf 49796268086) (leaf 62127843434573)) (leaf 4596271))) (.fork (.fork (.fork (leaf 452503003883) (leaf 1143923699357457876775989264462)) (leaf 4391267)) (.fork (.fork (leaf 58384725) (leaf 86322064891931)) (leaf 114912858317003)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 55810695)) (leaf 4227373)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 445120127705)) (leaf 4358451))) (.fork (.fork (.fork (leaf 435992208065) (leaf 131403384971407)) (leaf 136904835801289)) (.fork (.fork (leaf 4325697) (leaf 1105924)) (leaf 4358465))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 95119232573485)) (leaf 4424149)) (.fork (.fork (leaf 1084509830362486425114991837238) (leaf 14844950634499)) (leaf 70926889394241))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 4292929)) (leaf 4260193)) (.fork (.fork (leaf 443643552467) (leaf 4309347)) (leaf 62129722466349)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 4243797)) (leaf 4276567)) (.fork (.fork (leaf 4334095) (leaf 137996964618331)) (leaf 141304224751809))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 26)) (leaf 123709622509769)) (.fork (.fork (leaf 100617059360903) (leaf 841863304062557166928214392852)) (leaf 931005867666333557036501631032))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 41 true (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 119] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 8 16 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 134702322573365)) (leaf 48856629288)) (.fork (.fork (leaf 139105067229307) (leaf 136904835670185)) (leaf 653))) (.fork (.fork (.fork (leaf 154) (leaf 51337317)) (leaf 426730054437)) (.fork (.fork (leaf 99515801968661) (leaf 48158433)) (leaf 85221614641283)))) (.fork (.fork (.fork (.fork (leaf 4276549) (leaf 1242968575345848894931856703606)) (leaf 4309265)) (.fork (.fork (leaf 7194383321030331514884) (leaf 141304224686305)) (leaf 53582199))) (.fork (.fork (.fork (leaf 4325757) (leaf 138004750229731)) (leaf 4530727)) (.fork (.fork (leaf 4522497) (leaf 99517815234611)) (leaf 4555265))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 62129856700463)) (leaf 136905372803273)) (.fork (.fork (leaf 846815668756404478286534066198) (leaf 67626072694811)) (leaf 599))) (.fork (.fork (.fork (leaf 4522401) (leaf 68725987057749)) (leaf 52822711)) (.fork (.fork (leaf 141304358969569) (leaf 22541666164741)) (leaf 4227441)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 133606166782051)) (leaf 5014110)) (.fork (.fork (leaf 124802288099427) (leaf 34636696870927)) (leaf 110510650499207))) (.fork (.fork (.fork (leaf 891386950115555052973120356392) (leaf 881482221023039860632889884708)) (leaf 436126442177)) (.fork (.fork (leaf 76425118900227) (leaf 56924943)) (leaf 138004481728683))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (missingC h 19 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC false 24 9 (by decide))⟩,(incC false 28 57 11 (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(monoC false 7 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 36, 20, 116] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 4522489)) (leaf 4325725)) (.fork (.fork (leaf 112706183635021) (leaf 69827243663455)) (leaf 95111044505643))) (.fork (.fork (.fork (leaf 467537224469) (leaf 118210990497927)) (leaf 58384717)) (.fork (.fork (leaf 117111747322053) (leaf 53331750412305)) (leaf 58384727)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 139104933028021)) (leaf 4522421)) (.fork (.fork (leaf 42334217707533) (leaf 70927023808609)) (leaf 46440415236))) (.fork (.fork (.fork (leaf 4325659) (leaf 95118293082253)) (leaf 114912724066449)) (.fork (.fork (leaf 4588027) (leaf 70926889590881)) (leaf 70927023825007))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 53188935)) (leaf 123710025162959)) (.fork (.fork (leaf 4424177) (leaf 72019286745091)) (leaf 1143928535577245169356555534414))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 4555259)) (leaf 846815667870933741150711365654)) (.fork (.fork (leaf 4211071) (leaf 836910939368709853920291733522)) (leaf 4522493)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 116008879808643)) (leaf 4456887)) (.fork (.fork (leaf 4522423) (leaf 138005018534011)) (leaf 54335955))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 4588003)) (leaf 445254361817)) (.fork (leaf 136901614297269) (leaf 66526963769431))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(endC h 42 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 442032743119)) (leaf 88521223397517)) (.fork (.fork (leaf 58384741) (leaf 4522495)) (leaf 136905372803301))) (.fork (.fork (.fork (leaf 95119231787051) (leaf 131404458745903)) (leaf 68725718556749)) (.fork (.fork (leaf 34636696870935) (leaf 4505991)) (leaf 15976151900248694787)))) (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 5014111)) (leaf 69826572574767)) (.fork (.fork (leaf 56548065) (leaf 53328528744465)) (leaf 1084509830362490931463398277174))) (.fork (.fork (.fork (leaf 58384681) (leaf 136904298930391)) (leaf 35737953542169)) (.fork (.fork (leaf 88521223381137) (leaf 1228113899115955198962762645616)) (leaf 138005152948451))))) (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 4276531)) (leaf 85214231748619)) (.fork (.fork (leaf 35738356211743) (leaf 1138976170440675999679115264076)) (leaf 4555235))) (.fork (.fork (.fork (leaf 727958917284660587363893002246) (leaf 1138976170883411369896697168012)) (leaf 53332690001951)) (.fork (.fork (leaf 112707257344069) (leaf 69827109511223)) (leaf 5021748)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 140203907735759)) (leaf 35737416605737)) (.fork (.fork (leaf 62125695672361) (leaf 577)) (leaf 55433817))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 140203773255855)) (leaf 135802505322675)) (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 138003542139035)) (leaf 136903762043081))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 49 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 3, 51, 83] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 4424081)) (leaf 47830836371463)) (.fork (.fork (leaf 134702591025205) (leaf 4489645)) (leaf 30238650343447))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 4571565)) (leaf 132505178546321)) (.fork (.fork (leaf 95115071037453) (leaf 4366867)) (leaf 55024167)))) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 29140078338053)) (leaf 4309317)) (.fork (.fork (leaf 4276503) (leaf 105015105904783)) (leaf 87421577486363))) (.fork (.fork (.fork (leaf 4407727) (leaf 132506789388489)) (leaf 133605897429091)) (.fork (.fork (leaf 137997098901619) (leaf 127005338427527)) (leaf 58384695))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 4440549)) (leaf 455456154355)) (.fork (.fork (leaf 140202833862871) (leaf 4325753)) (leaf 136901614280857))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 132506252353741)) (leaf 1143928535060736335292688089166)) (.fork (.fork (leaf 4235779) (leaf 54843921)) (leaf 4210983)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 70926889607277)) (leaf 54494462076)) (.fork (.fork (leaf 50812965) (leaf 58384737)) (leaf 4243739))) (.fork (.fork (.fork (leaf 861672762837928402911926779932) (leaf 4358523)) (leaf 138004616012003)) (.fork (leaf 70927023611969) (leaf 127005875364007))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 43] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 57, 113, 121] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(endC h 26 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 21 10 (by decide)),(endC h 47 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38, 62, 14, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 91818415939715)) (leaf 4424105)) (.fork (.fork (leaf 50075595) (leaf 35738356146207)) (leaf 134705544077493))) (.fork (.fork (.fork (leaf 4391291) (leaf 4292961)) (leaf 47235773)) (.fork (.fork (leaf 137997233119323) (leaf 141304358904033)) (leaf 38655893521)))) (.fork (.fork (.fork (.fork (leaf 65425170161703) (leaf 141304358985967)) (leaf 114912858284177)) (.fork (.fork (leaf 4276601) (leaf 16084304263614980227)) (leaf 470758843163))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 4456951)) (leaf 99509896388659)) (.fork (.fork (leaf 4456905) (leaf 132507057823917)) (leaf 56711925))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 792339658304644129070137147424)) (leaf 35738356211759)) (.fork (.fork (leaf 53017886822) (leaf 425119245087)) (leaf 911196409186092209084383756336))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 56695539)) (leaf 57088803)) (.fork (.fork (leaf 68727060930605) (leaf 140203907735783)) (leaf 1064700371882245078263190896686)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 4211027)) (leaf 99517413531813)) (.fork (.fork (leaf 444985893593) (leaf 64328745918563)) (leaf 57269049))) (.fork (.fork (.fork (leaf 43756789853) (leaf 51133264076869)) (leaf 822024830477183337389646970892)) (.fork (.fork (leaf 105015642808479) (leaf 4407779)) (leaf 140200551833775))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 17 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩,(incC false 2 5 1 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(monoC true 22 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(incC false 27 54 10 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 70925010083873)) (leaf 6425)) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 53286355050)) (leaf 250))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 43433863553039)) (leaf 95111849811981)) (.fork (.fork (leaf 14844279480323) (leaf 4211031)) (leaf 68727732084845)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 4440499)) (leaf 139103053652125)) (.fork (.fork (leaf 92918464454791) (leaf 4571575)) (leaf 132505178595473))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 57809787)) (leaf 65427317907539)) (.fork (.fork (leaf 95117218521101) (leaf 871577492225609516479219892256)) (leaf 42414448713))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 851768033450251791294456725528)) (leaf 1228113899115955198964373258352)) (.fork (.fork (leaf 67626206978075) (leaf 114912724066501)) (leaf 4456865))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 135805324288227)) (leaf 50632719)) (.fork (.fork (leaf 53823291506) (leaf 70927023824991)) (leaf 4506087)))) (.fork (.fork (.fork (.fork (leaf 52091073) (leaf 4972590)) (leaf 53778831)) (.fork (.fork (leaf 53795217) (leaf 411695833851)) (leaf 96218610196615))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 4374837)) (leaf 58383297)) (.fork (leaf 4211023) (leaf 55990941))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩,(limitC h false)⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 59] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(monoC false 20 10 (by decide))⟩,⟨⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC false 28 11 (by decide)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(monoC true 6 5 (by decide)),(incC false 18 36 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 4538847)) (leaf 83022322917507)) (.fork (.fork (leaf 4424185) (leaf 57072417)) (leaf 50993211))) (.fork (.fork (.fork (leaf 4399639) (leaf 112706183602245)) (leaf 57645927)) (.fork (.fork (leaf 575) (leaf 34638307581975)) (leaf 4325657)))) (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 901291679798411096616602468428)) (leaf 80823433846787)) (.fork (.fork (leaf 130307497500845) (leaf 92919001325703)) (leaf 807196751205625974773244248070))) (.fork (.fork (.fork (leaf 4260137) (leaf 70926620958809)) (leaf 1084509830362490931464203714614)) (.fork (.fork (leaf 48731943) (leaf 437468783299)) (leaf 4424141))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211063) (leaf 97318524526737)) (leaf 4432411)) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 140202833862863)) (leaf 4596271))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 119310501748873)) (leaf 55253571)) (.fork (.fork (leaf 53330676293663) (leaf 53762445)) (leaf 14844413698051)))) (.fork (.fork (.fork (.fork (leaf 4276519) (leaf 1134023806189564056888371396682)) (leaf 1064700371365736244199323451438)) (.fork (.fork (leaf 851768033450251791294590943256) (leaf 123708011454617)) (leaf 4268551))) (.fork (.fork (.fork (leaf 476933612333) (leaf 4506059)) (leaf 454248047345)) (.fork (.fork (leaf 68727597867061) (leaf 4243805)) (leaf 141303956119745))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(monoC false 22 10 (by decide))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 11] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 51, 3, 99] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 10 4 (by decide)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926084186193) (leaf 4243813)) (leaf 4243835)) (.fork (.fork (leaf 4506083) (leaf 57990033)) (leaf 131407143362735))) (.fork (.fork (.fork (leaf 601) (leaf 4571553)) (leaf 54876693)) (.fork (.fork (leaf 4276565) (leaf 16516641038191779955)) (leaf 57731139264581)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 43354087511)) (leaf 4210967)) (.fork (.fork (leaf 134704738771141) (leaf 127005338443943)) (leaf 1129071441495734758279361364040))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 70927023743041)) (leaf 45631544647683)) (.fork (.fork (leaf 4358441) (leaf 54499815)) (leaf 4374825))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 4243757)) (leaf 52883652708)) (.fork (.fork (leaf 42682916941) (leaf 4227369)) (leaf 132506789159081))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 54712833)) (leaf 69823350956063)) (.fork (.fork (leaf 136905775308983) (leaf 4374849)) (leaf 4342113)))) (.fork (.fork (.fork (.fork (leaf 772530199529286403885239697432) (leaf 95115071168557)) (leaf 50796579)) (.fork (.fork (leaf 96214716899367) (leaf 1247920940039705221737177874552)) (leaf 119311441764553))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 139105067032699)) (leaf 4342043)) (.fork (.fork (leaf 11545476112387) (leaf 4473257)) (leaf 62128917192721))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 57 61 125 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20, 12, 60, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)) (by decide +kernel))⟩,(monoC false 21 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 39192829977)) (leaf 935920755438411884356153589818)) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 56154801)) (leaf 53942691))) (.fork (.fork (.fork (leaf 95115071037477) (leaf 62129722662957)) (leaf 4587977)) (.fork (.fork (leaf 127008828317795) (leaf 12644987756547)) (leaf 472369652513)))) (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 476665144109)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 54663675) (leaf 4292993)) (leaf 4456945))) (.fork (.fork (.fork (leaf 4588005) (leaf 123709085573325)) (leaf 106114751766673)) (.fork (.fork (leaf 136904298930329) (leaf 51129505521691)) (leaf 4440451))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 463107498759)) (leaf 871577492225609516479488393248)) (.fork (.fork (leaf 4440533) (leaf 119311307448473)) (leaf 91819355463811))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 4407683)) (leaf 911196408632676376074215096368)) (.fork (.fork (leaf 4407767) (leaf 4465183)) (leaf 467805692693)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 4243755)) (leaf 54303183)) (.fork (.fork (leaf 70927023349823) (leaf 112706183602251)) (leaf 121510062301261))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 133605898084451)) (leaf 67627683438675)) (.fork (.fork (leaf 138004481728715) (leaf 4276581)) (leaf 56498907))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(monoC true 7 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(monoC true 21 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 58384765)) (leaf 4276533)) (.fork (.fork (leaf 57056031) (leaf 127007486189767)) (leaf 4456953))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 1005271996146404661023355322390)) (leaf 4227413)) (.fork (.fork (leaf 134706081079523) (leaf 58039191)) (leaf 742796666782183246296282071052)))) (.fork (.fork (.fork (.fork (leaf 16512136888808595571) (leaf 472235418401)) (leaf 615)) (.fork (.fork (leaf 623) (leaf 136904835915945)) (leaf 4522465))) (.fork (.fork (.fork (leaf 4456857) (leaf 1238016210762704572061983604852)) (leaf 58384685)) (.fork (.fork (leaf 70927023825015) (leaf 136904835899561)) (leaf 128108608643239))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 57252663)) (leaf 68727329169461)) (.fork (.fork (leaf 22541129293831) (leaf 4358445)) (leaf 53331750412365))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 4391293)) (leaf 4587989)) (.fork (.fork (leaf 127007083520135) (leaf 141304224768237)) (leaf 4235779)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 134702322327605)) (leaf 645)) (.fork (.fork (leaf 647) (leaf 4587987)) (leaf 62128917192781))) (.fork (.fork (.fork (leaf 62129856913489) (leaf 4276489)) (leaf 931005867666333555936184696888)) (.fork (leaf 112711552868493) (leaf 70926889590897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 91, 107, 11] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 122] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 57 61 125 (by decide) true) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 40] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30238650327047) (leaf 4440565)) (leaf 4424129)) (.fork (.fork (leaf 4571561) (leaf 70926621089889)) (leaf 101717107974313))) (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 26941189365801)) (leaf 99509627953173)) (.fork (.fork (leaf 140203907735727) (leaf 35736342732825)) (leaf 55827081)))) (.fork (.fork (.fork (.fork (leaf 411830067963) (leaf 4456911)) (leaf 86322065793051)) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 67627817787491)) (leaf 5218380))) (.fork (.fork (.fork (leaf 4374829) (leaf 4374811)) (leaf 439079592649)) (.fork (.fork (leaf 22541129293829) (leaf 4276569)) (leaf 40133315338245))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 51129237069837)) (leaf 4358505)) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 22541666164743)) (leaf 452368769771))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 13745036271621)) (leaf 139103322218701)) (.fork (.fork (leaf 131403384741935) (leaf 123705863938201)) (leaf 4473223)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 59930430972003)) (leaf 68726792233005)) (.fork (.fork (leaf 461496689413) (leaf 4563499)) (leaf 41877512257))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 466060649233)) (leaf 4210999)) (.fork (.fork (leaf 4227417) (leaf 52631811)) (leaf 51714195))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 27] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC false 18 36 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(monoC false 31 11 (by decide))⟩,(monoC false 26 10 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 95110776053773)) (leaf 4473315)) (.fork (.fork (leaf 40132468775) (leaf 1257824460501553204927940493436)) (leaf 48588161060))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 96210421899279)) (leaf 48934106603603)) (.fork (.fork (leaf 70926889607261) (leaf 69823216607263)) (leaf 4276563)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 66528440148023)) (leaf 55401045)) (.fork (.fork (leaf 4473317) (leaf 140204578889967)) (leaf 14844816416771))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 101717107974297)) (leaf 4260161)) (.fork (.fork (leaf 58384693) (leaf 53332287348761)) (leaf 141304224768245))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 41743278143)) (leaf 635)) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 70926084087889)) (leaf 671))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 58384687)) (leaf 58006419)) (.fork (.fork (leaf 4489725) (leaf 132506252353737)) (leaf 475322802985)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 50467438656)) (leaf 4407703)) (.fork (.fork (leaf 4391239) (leaf 97318390292525)) (leaf 56351433))) (.fork (.fork (.fork (leaf 99513654485029) (leaf 50064736314)) (leaf 140200686117039)) (.fork (leaf 16079734143533146123) (leaf 37933755179011))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (missingC h 17 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 25 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [40, 48, 56, 64] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(endC h 22 true (by decide))⟩,(monoC true 29 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 121506840682651)) (leaf 130)) (.fork (.fork (leaf 4571585) (leaf 727958917284696616160911966214)) (leaf 579))) (.fork (.fork (.fork (leaf 50198970428) (leaf 34638307647519)) (leaf 464718308107)) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 4473303)) (leaf 4538755)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 54628696190)) (leaf 72019286728707)) (.fork (.fork (leaf 58384665) (leaf 673482905652448238364382052364)) (leaf 106114751766697))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 478275953455)) (leaf 955748349207967563039883952259)) (.fork (.fork (leaf 464449839883) (leaf 56515293)) (leaf 4276579))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 136905775554793)) (leaf 473846227747)) (.fork (.fork (leaf 55614063) (leaf 4211019)) (leaf 96218475782191))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 4211043)) (leaf 70926620958785)) (.fork (.fork (leaf 4325729) (leaf 464584073995)) (leaf 26941189365777)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 58384719)) (leaf 4301323)) (.fork (.fork (leaf 100617059377319) (leaf 55040553)) (leaf 1064700371882249584611865968782))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 1049828770395719859609753681960)) (leaf 4456879)) (.fork (.fork (leaf 931005867408065628105368862776) (leaf 95115071037483)) (leaf 54483429))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩,(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [8] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 29 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 6 (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide)) (by decide +kernel))⟩,(incC true 28 56 10 (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(monoC true 10 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 64328208916533)) (leaf 70926084153425)) (.fork (.fork (leaf 70926889525313) (leaf 118209782145159)) (leaf 139105067163771))) (.fork (.fork (.fork (leaf 16404050496141025379) (leaf 70925010329689)) (leaf 70926889607285)) (.fork (.fork (leaf 53332689936415) (leaf 118211393151111)) (leaf 50735906884)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 99513654517813)) (leaf 114912724033613)) (.fork (.fork (leaf 53330676293661) (leaf 85221748859011)) (leaf 831958574674898568059919368264))) (.fork (.fork (.fork (leaf 54352341) (leaf 39058595863)) (leaf 1158785629363639204299945443412)) (.fork (.fork (leaf 4276535) (leaf 33538661785629)) (leaf 53401953))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 26941055115281)) (leaf 106114751783085)) (.fork (.fork (leaf 4325683) (leaf 454113813233)) (leaf 74225826193411))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 92919001391241)) (leaf 62129454227497)) (.fork (.fork (leaf 641) (leaf 118207768879239)) (leaf 55777923)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 4407687)) (leaf 4506061)) (.fork (.fork (leaf 4587981) (leaf 117110136348821)) (leaf 4342019))) (.fork (.fork (.fork (leaf 129207851573347) (leaf 52642485)) (leaf 66526426882133)) (.fork (leaf 99517816021045) (leaf 106115288703145))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 57 49 113 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (missingC h 33 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 56, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(monoC true 4 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(monoC true 17 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 35738221977645)) (leaf 4522457)) (.fork (.fork (leaf 4374827) (leaf 112705378295821)) (leaf 70927023743073))) (.fork (.fork (.fork (leaf 47514288148) (leaf 911196409186092210184164016176)) (leaf 123705863938193)) (.fork (.fork (leaf 57662313) (leaf 5021876)) (leaf 70927023808625)))) (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 120406925860891)) (leaf 123709622493385)) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 767577834835439091427274276902)) (leaf 69827243728959))) (.fork (.fork (.fork (leaf 54696447) (leaf 53332555735117)) (leaf 43432789811215)) (.fork (.fork (leaf 439213826761) (leaf 110512261243017)) (leaf 53746059))))) (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 13745036271623)) (leaf 1223161534459014884902752075886)) (.fork (.fork (leaf 136901614280873) (leaf 66524279136309)) (leaf 4325755))) (.fork (.fork (.fork (leaf 673) (leaf 140202699579599)) (leaf 98416693764227)) (.fork (.fork (leaf 53008689) (leaf 66524279119897)) (leaf 452771472107)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 17044242358287)) (leaf 39033266823171)) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 139104664461493)) (leaf 4309293))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 708149458509379421723259224078)) (leaf 51944013910)) (.fork (.fork (leaf 121509793800269) (leaf 103916265447477)) (leaf 1228113899115955196763739390064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 9 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 10 (by decide)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 5 11 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(monoC true 6 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 4456897)) (leaf 140204713140347)) (.fork (.fork (leaf 55531042021381) (leaf 140204444672215)) (leaf 52231030431771))) (.fork (.fork (.fork (leaf 69825498701911) (leaf 136905775440055)) (leaf 129208120270947)) (.fork (.fork (leaf 44) (leaf 68726792429613)) (leaf 132507191861423)))) (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 4473271)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 4292909) (leaf 53331750395921)) (leaf 136903762026697))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 48934106603545)) (leaf 906244044492244896076461097006)) (.fork (.fork (leaf 129207986053219) (leaf 4407695)) (leaf 133606032564323))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 65427317923927)) (leaf 69827243729007)) (.fork (.fork (leaf 53332690051161) (leaf 46574649350)) (leaf 85218258313243))) (.fork (.fork (.fork (leaf 42817151055) (leaf 127008962797667)) (leaf 45501833335)) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 47380054034)) (leaf 460288582399)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 140204578791547)) (leaf 141304358985975)) (.fork (.fork (leaf 141304358985951) (leaf 408742683381)) (leaf 35737416605713))) (.fork (.fork (.fork (leaf 400822870753) (leaf 841863304062557166928214507588)) (leaf 4358529)) (.fork (.fork (leaf 58399683) (leaf 4555257)) (leaf 405521064685))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 55 [53, 51, 63, 39, 23, 119] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(incC false 16 33 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC false 11 23 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 31 11 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(incC false 14 29 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 49393565744) (leaf 4227421)) (leaf 55073325)) (.fork (.fork (leaf 95111044505613) (leaf 88520954912905)) (leaf 111610833232003))) (.fork (.fork (.fork (leaf 53332555800661) (leaf 85218258280459)) (leaf 52229017165851)) (.fork (.fork (leaf 64328477483107) (leaf 112707257475149)) (leaf 136905641074869)))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 125906229502117)) (leaf 80814775779332)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 62126769446957)) (leaf 1138976170883411369896696709196))) (.fork (.fork (.fork (leaf 51809779796) (leaf 4522393)) (leaf 123705863954577)) (.fork (.fork (leaf 99509359501333) (leaf 119311441666201)) (leaf 136903761928345))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 817101480593356630685620125706)) (leaf 101716973658265)) (.fork (.fork (leaf 96210421899303) (leaf 4374835)) (leaf 123709890928845))) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 123709622395033)) (leaf 35736342749201)) (.fork (.fork (leaf 35737416622125) (leaf 99509896421429)) (leaf 88521357615255)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 54893079)) (leaf 96217938911367)) (.fork (.fork (leaf 42686259806) (leaf 4407755)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 48722395174)) (leaf 53330676293649)) (.fork (.fork (leaf 18143888236565) (leaf 4489665)) (leaf 4571545))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 23 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 0 (by decide)) (by decide +kernel))⟩,(monoC true 13 6 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (missingC h 18 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276585) (leaf 4456873)) (leaf 593)) (.fork (.fork (leaf 4407791) (leaf 50616333)) (leaf 4391251))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 53689057392)) (leaf 98)) (.fork (.fork (leaf 50601672770) (leaf 140204310323383)) (leaf 172)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 123708011454621)) (leaf 69825364418591)) (.fork (.fork (leaf 4571573) (leaf 15971647750865510403)) (leaf 792339655980340863884071403552))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 441898509007)) (leaf 407131874031)) (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 85218258296859)) (leaf 50452473))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 4334095)) (leaf 437603017411)) (.fork (.fork (leaf 57465681) (leaf 4440571)) (leaf 4391287))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 1158785629216065251710269030484)) (leaf 4440573)) (.fork (.fork (leaf 693292364427837485998026178580) (leaf 58384705)) (leaf 122610110881943)))) (.fork (.fork (.fork (.fork (leaf 38118957065) (leaf 452637237995)) (leaf 70925010313305)) (.fork (.fork (leaf 70925010313297) (leaf 97318389293101)) (leaf 4506063))) (.fork (.fork (.fork (leaf 4440523) (leaf 85222151577731)) (leaf 114912858317001)) (.fork (leaf 655) (leaf 135804653068439))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(monoC false 20 9 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(incC false 15 30 8 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(monoC false 19 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩,(incC true 4 8 4 (by decide +kernel))⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 64] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 64] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 75] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 926053502972490749277473914934)) (leaf 56908557)) (.fork (.fork (leaf 122) (leaf 1163730740281207899548793618518)) (leaf 55958169))) (.fork (.fork (.fork (leaf 123709085524113) (leaf 141304358969585)) (leaf 569)) (.fork (.fork (leaf 47421063) (leaf 53025075)) (leaf 136904835915977)))) (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 54319569)) (leaf 132507057627309)) (.fork (.fork (leaf 4374801) (leaf 130306155323469)) (leaf 53332690051153))) (.fork (.fork (.fork (leaf 4489723) (leaf 51697809)) (leaf 114912455172233)) (.fork (.fork (leaf 57613155) (leaf 57432909)) (leaf 106113677893785))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 136904298930389)) (leaf 4506055)) (.fork (.fork (leaf 49108821) (leaf 4489713)) (leaf 4571537))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 4555249)) (leaf 40669405231)) (.fork (.fork (leaf 57105189) (leaf 138005287166179)) (leaf 139103053717709)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 141300197744801)) (leaf 4538839)) (.fork (.fork (leaf 4210971) (leaf 99509359386645)) (leaf 24740957888517))) (.fork (.fork (.fork (leaf 118211661586583) (leaf 88521223397525)) (leaf 629)) (.fork (.fork (leaf 4506031) (leaf 109410601984131)) (leaf 80823165411331))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 51, 27, 123] (by decide)) (by decide +kernel))⟩,(monoC true 23 8 (by decide))⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(monoC false 3 1 (by decide)),(monoC true 2 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(monoC false 26 9 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 7 (by decide)),(monoC true 26 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 12 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 128] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 451160662759)) (leaf 55530505150469)) (.fork (.fork (leaf 4342109) (leaf 846815668756377456688769843222)) (leaf 1109271653573455062324326301760))) (.fork (.fork (.fork (leaf 52828443) (leaf 4465183)) (leaf 137997233119347)) (.fork (.fork (leaf 4522451) (leaf 46173003905)) (leaf 4309291)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 4538829)) (leaf 4424165)) (.fork (.fork (leaf 51407077454) (leaf 53332287348821)) (leaf 463241732871))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 55974555)) (leaf 46843117578)) (.fork (.fork (leaf 4309329) (leaf 7129)) (leaf 65426781003799))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 55417431)) (leaf 4342029)) (.fork (.fork (leaf 53565813) (leaf 406997639919)) (leaf 871577492225609516479488393296))) (.fork (.fork (.fork (leaf 4506097) (leaf 137997233135739)) (leaf 136905775440087)) (.fork (.fork (leaf 53332690018391) (leaf 737863646672391243276268879882)) (leaf 62128917192783)))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 124808731320451)) (leaf 136905372803303)) (.fork (.fork (leaf 4276505) (leaf 72018481422339)) (leaf 123709622067353))) (.fork (.fork (.fork (leaf 38790127635) (leaf 124807791796355)) (leaf 461765157637)) (.fork (leaf 70926621089897) (leaf 478410187567))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [41, 59, 11] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(incC false 15 30 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292957) (leaf 390084141765)) (leaf 58384761)) (.fork (.fork (leaf 47832447049751) (leaf 443375084243)) (leaf 653673446877058986333161201670))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 679)) (leaf 132507192058031)) (.fork (.fork (leaf 408608449269) (leaf 62125695688749)) (leaf 99513654550581)))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 1124119076801887445271303995462)) (leaf 141303956300021)) (.fork (.fork (leaf 136905775554777) (leaf 461630923525)) (leaf 40133315338247))) (.fork (.fork (.fork (leaf 42145980485) (leaf 127004935774343)) (leaf 136904298930377)) (.fork (.fork (leaf 120406926319643) (leaf 87421711769627)) (leaf 46732801155093))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 4260217)) (leaf 141302345244833)) (.fork (.fork (leaf 135805190037703) (leaf 16516702610843853027)) (leaf 112707257376845))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 4456895)) (leaf 105015105675311)) (.fork (.fork (leaf 56187573) (leaf 120406926254107)) (leaf 141304358969537)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 1247918824308831417896466317432)) (leaf 58186665)) (.fork (.fork (leaf 4489679) (leaf 133606435217507)) (leaf 39033669476355))) (.fork (.fork (.fork (leaf 4407775) (leaf 4473337)) (leaf 469282267927)) (.fork (.fork (leaf 132505178595533) (leaf 4456849)) (leaf 133))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 2 (by decide)) (by decide +kernel)),(incC false 4 9 2 (by decide +kernel))⟩,(endC h 59 true (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12, 20, 36, 68] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(incC false 16 33 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 113 117 125 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 1138976170883411369896294056012)) (leaf 4342047)) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 127008828350631)) (leaf 841863303177095435342177665044))) (.fork (.fork (.fork (leaf 119310502125765) (leaf 1084492905179650891422031331382)) (leaf 4440531)) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 4555261)) (leaf 125907840344261)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 38521659407)) (leaf 434515632827)) (.fork (.fork (leaf 53205321) (leaf 649)) (leaf 4301323))) (.fork (.fork (.fork (leaf 4325695) (leaf 861672761804897222335639683100)) (leaf 4522491)) (.fork (.fork (leaf 631) (leaf 657)) (leaf 110512261177481))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 141304224751857)) (leaf 57449295)) (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 4555237)) (leaf 473980461859))) (.fork (.fork (.fork (leaf 16512198461460668643) (leaf 42280214599)) (leaf 127008023060679)) (.fork (.fork (leaf 4473319) (leaf 135805726941411)) (leaf 1005262323854377006304043515926)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 123709890863261)) (leaf 29140078370853)) (.fork (.fork (leaf 55528894341157) (leaf 125908377215173)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 48453926946) (leaf 109411541508227)) (leaf 105015105904687)) (.fork (leaf 473577759523) (leaf 4309263))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩,(monoC true 26 8 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 113 117 125 (by decide) true) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 112711552966797)) (leaf 4210975)) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 66526963769429)) (leaf 85214231765019))) (.fork (.fork (.fork (leaf 54860307) (leaf 467671458581)) (leaf 4407731)) (.fork (.fork (leaf 4530727) (leaf 121510330736797)) (leaf 891386950410734484999266435112)))) (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 56335047)) (leaf 1129071441495703231432567619656)) (.fork (.fork (leaf 120407060602907) (leaf 53221707)) (leaf 455590388467))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 141303956250849)) (leaf 639)) (.fork (.fork (leaf 4588017) (leaf 66528305913909)) (leaf 69827109511255))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522485) (leaf 4391257)) (leaf 70926889525345)) (.fork (.fork (leaf 44964896879) (leaf 438945358537)) (leaf 49930502200))) (.fork (.fork (.fork (leaf 54139323) (leaf 53614971)) (leaf 134702322458677)) (.fork (.fork (leaf 911196409186092210184164016208) (leaf 4440525)) (leaf 69825498701855)))) (.fork (.fork (.fork (.fork (leaf 49289067) (leaf 112705109844037)) (leaf 141304358772929)) (.fork (.fork (leaf 141304224751841) (leaf 861672762837914890463374573596)) (leaf 4506085))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 51132727140421)) (leaf 663578176264681548157429039108)) (.fork (.fork (leaf 4227405) (leaf 585)) (leaf 757673105447744466510940487698))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 12 4 (by decide)),(incC true 24 49 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60, 36, 20, 116] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(incC true 16 32 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (missingC h 27 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(monoC true 5 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC false 13 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38, 62, 14, 110] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 6 [5, 8, 2, 14, 38, 70] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 1193447346517305449837751713954)) (leaf 50059209)) (.fork (.fork (leaf 4538769) (leaf 76424849481731)) (leaf 56892171))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 475188568873)) (leaf 4210987)) (.fork (.fork (leaf 140204578660475) (leaf 106115557138605)) (leaf 48185458718)))) (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 1183547452611514839356069363806)) (leaf 51138609226)) (.fork (.fork (leaf 4243837) (leaf 58219437)) (leaf 139104127393965))) (.fork (.fork (.fork (leaf 57285435) (leaf 16084238292916330507)) (leaf 4407743)) (.fork (.fork (leaf 123709085556881) (leaf 931005867666333557036501762104)) (leaf 132505178579089))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325721) (leaf 4227453)) (leaf 100615985488007)) (.fork (.fork (leaf 31339772813353) (leaf 123709085556937)) (leaf 56138415))) (.fork (.fork (.fork (leaf 53598585) (leaf 4309289)) (leaf 443509318355)) (.fork (.fork (leaf 58022805) (leaf 125909316690019)) (leaf 681)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 4473299)) (leaf 127008023044231)) (.fork (.fork (leaf 4391295) (leaf 1049843277800703140339202981928)) (leaf 51533949))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 119311441764563)) (leaf 66527500640329)) (.fork (.fork (leaf 96218744217647) (leaf 58384767)) (leaf 4522487))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,(monoC false 17 8 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩,(carry (missingC h 36 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(monoC false 25 10 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 134702322065461)) (leaf 4497955)) (.fork (.fork (leaf 4292987) (leaf 45099130993)) (leaf 926053502972486242928262037558))) (.fork (.fork (.fork (leaf 4407763) (leaf 460154348287)) (leaf 4391279)) (.fork (.fork (leaf 4292907) (leaf 1064700371882249584611597336622)) (leaf 4522419)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 96218744414351)) (leaf 54532587)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 4292891)) (leaf 106113677910169))) (.fork (.fork (.fork (leaf 55450203) (leaf 931005867666333557035696324664)) (leaf 53332555767885)) (.fork (.fork (leaf 4432411) (leaf 1129071441495734758279226654792)) (leaf 4473289))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 4342033)) (leaf 665)) (.fork (.fork (leaf 69827243728991) (leaf 107212249784323)) (leaf 112713566560333))) (.fork (.fork (.fork (leaf 4538837) (leaf 4424137)) (leaf 47978187)) (.fork (.fork (leaf 51353703) (leaf 4506057)) (leaf 8246941245443)))) (.fork (.fork (.fork (.fork (leaf 4276551) (leaf 132506252353681)) (leaf 4407759)) (.fork (.fork (leaf 113811198697607) (leaf 56875785)) (leaf 4391281))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 451026428647)) (leaf 396124676821)) (.fork (.fork (leaf 4538777) (leaf 55531042086981)) (leaf 4227345))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 51, 43, 27, 123] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)) (by decide +kernel))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,(monoC false 6 2 (by decide))⟩,⟨⟨(monoC false 24 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(incC false 8 17 3 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119307817394327) (leaf 437737251523)) (leaf 138003407855771)) (.fork (.fork (leaf 66526426882073) (leaf 66528037642341)) (leaf 1049843277800734667185996464168))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 455858856691)) (leaf 140204578857083)) (.fork (.fork (leaf 99516339658901) (leaf 4268551)) (leaf 4538835)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 22541666230281)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 767577834835412069279418597398) (leaf 4538775)) (leaf 54680061))) (.fork (.fork (.fork (leaf 56367819) (leaf 1030033819615609698665949691936)) (leaf 130304007577645)) (.fork (.fork (leaf 52212482138) (leaf 106115288703129)) (leaf 100615582834823))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 1064700371882249584611865968686)) (leaf 4342093)) (.fork (.fork (leaf 132503030849709) (leaf 4292989)) (leaf 140204444672231))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 50436087)) (leaf 69827243532351)) (.fork (.fork (leaf 66527500738601) (leaf 1158785629363652716749034913876)) (leaf 53957525620)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 69825498701903)) (leaf 1183547452611514839355532492894)) (.fork (.fork (leaf 4276537) (leaf 68727732084829)) (leaf 1242968575382764907674482425974))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 40266702889)) (leaf 62128917192777)) (.fork (leaf 53959077) (leaf 136904835899593))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 108] (by decide)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(monoC false 19 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (missingC h 57 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 27 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 57826173)) (leaf 4227429)) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 16408554645524209763)) (leaf 53332287299617))) (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 70926084087873)) (leaf 4497955)) (.fork (.fork (leaf 464852542219) (leaf 4260209)) (leaf 43488321625)))) (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 403910255337)) (leaf 56531679)) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 469148033815)) (leaf 31339772813337))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 4391277)) (leaf 1138976170883411369896697167948)) (.fork (.fork (leaf 132503030833297) (leaf 141303419248833)) (leaf 68725987057741))))) (.fork (.fork (.fork (.fork (.fork (leaf 70927023824959) (leaf 1129071441200555326253214793800)) (leaf 48933703852101)) (.fork (.fork (leaf 4424109) (leaf 97318390276241)) (leaf 4260105))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 132504104607917)) (leaf 965653078595662189055595044870)) (.fork (.fork (leaf 66526426865689) (leaf 57629541)) (leaf 53002939)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 47782756376)) (leaf 139100905971885)) (.fork (.fork (leaf 106115691372719) (leaf 52271319)) (leaf 767577834835439091427274276886))) (.fork (.fork (.fork (leaf 50976825) (leaf 47830836387863)) (leaf 110512261111943)) (.fork (.fork (leaf 141303956250817) (leaf 112705378295877)) (leaf 18143888236557))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 57 49 113 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(incC false 13 27 6 (by decide +kernel))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(monoC false 29 11 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 22 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 51157071) (leaf 139105066262651)) (leaf 101716973494325)) (.fork (.fork (leaf 138003407790235) (leaf 4522453)) (leaf 55056939))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 945862961526514563876414799934)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 688339998553290462583100424198) (leaf 443777786579)) (leaf 1247920940039705221737177612408)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 827006209981051255601953849358)) (leaf 24740152582149)) (.fork (.fork (leaf 453979579121) (leaf 96211495673871)) (leaf 125909315919971))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 43891023967)) (leaf 4276521)) (.fork (.fork (leaf 130303739076653) (leaf 1262776220732490710621275799678)) (leaf 1158778375661147563935220793428))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 767577834835439091427274178582)) (leaf 35737953558581)) (.fork (.fork (leaf 397735486167) (leaf 58384671)) (leaf 69823350956087))) (.fork (.fork (.fork (leaf 470893077275) (leaf 72019286777859)) (leaf 4555181)) (.fork (.fork (leaf 96214716899371) (leaf 137997098901595)) (leaf 66528440164439)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 128108474425541)) (leaf 668530540958600925356459376646)) (.fork (.fork (leaf 132506789404841) (leaf 4342101)) (leaf 5218911))) (.fork (.fork (.fork (leaf 4571523) (leaf 802244385921482852506127581188)) (leaf 985462536780692576485103419406)) (.fork (leaf 132506789388457) (leaf 131403384971311))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC false 23 9 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(incC false 9 18 4 (by decide +kernel)),(endC h 14 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 2, 98] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 466194883345)) (leaf 4555177)) (.fork (.fork (leaf 4391269) (leaf 1143928535577249675704961974350)) (leaf 99513654485013))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 96216999387271)) (leaf 46732801122309)) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 950815326183454880137059500096)) (leaf 52228882915351)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 132506789404873)) (leaf 138004481663099)) (.fork (.fork (leaf 130303739125805) (leaf 2163392811492445440261135065858036871672676356)) (leaf 67626341195803))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 7147429601283)) (leaf 425253479199)) (.fork (.fork (leaf 29138736029701) (leaf 4260113)) (leaf 47245819920))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 58384657)) (leaf 1059748007188411278803332268172)) (.fork (.fork (leaf 17043571204103) (leaf 87421577420827)) (leaf 4210991))) (.fork (.fork (.fork (leaf 455724622579) (leaf 46977351692)) (leaf 56171187)) (.fork (.fork (leaf 45636067449) (leaf 29139004465157)) (leaf 698225385127853240133640929290)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 226)) (leaf 105015105904807)) (.fork (.fork (leaf 58203051) (leaf 4358443)) (leaf 851768033450220264447797690392))) (.fork (.fork (.fork (leaf 53926305) (leaf 58384753)) (leaf 141304224555201)) (.fork (.fork (leaf 405386830573) (leaf 140204577906811)) (leaf 114912858316945))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56, 48, 32, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩,(incC false 27 54 11 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (missingC h 5 (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(endC h 55 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(incC false 14 29 6 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 1228113899115955198964373520496)) (leaf 47797941)) (.fork (.fork (leaf 51173457) (leaf 55630449)) (leaf 95115071070253))) (.fork (.fork (.fork (leaf 460020114175) (leaf 42951385169)) (leaf 124808194449539)) (.fork (.fork (leaf 65424633258023) (leaf 4555239)) (leaf 130307497681093)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 1168690358751333830316596068440)) (leaf 4309361)) (.fork (.fork (leaf 4358513) (leaf 30239724216359)) (leaf 72018749874179))) (.fork (.fork (.fork (leaf 4587983) (leaf 762606125262424593148619816980)) (leaf 4358525)) (.fork (.fork (leaf 110511187435657) (leaf 53975463)) (leaf 130305886822477))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 950815326183454880137596502112)) (leaf 1267728283084202655529647472768)) (.fork (.fork (leaf 107211712913411) (leaf 42334217674757)) (leaf 4440493))) (.fork (.fork (.fork (leaf 4227393) (leaf 53385567)) (leaf 53554823278)) (.fork (.fork (leaf 31339638497305) (leaf 4292877)) (leaf 43085619283)))) (.fork (.fork (.fork (.fork (leaf 4260207) (leaf 432904823479)) (leaf 827006209981051255601953816590)) (.fork (.fork (leaf 136905641205941) (leaf 23641312026627)) (leaf 96218744414255))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 35736342749209)) (leaf 140204578889919)) (.fork (leaf 583) (leaf 871577492225609515379708264480))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩,(monoC false 5 2 (by decide))⟩,⟨⟨(monoC false 23 10 (by decide)),(monoC true 16 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 124, 76, 44] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(carry (missingC h 54 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 0 2 (by decide)) (by decide +kernel))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x373c4fe812b11fe02745318bef0b55382e6ea8bab05be07143f58de49c1338047048615168a1a444d98de7170a0aec04e8d1b0b55382670089b3185a381e68b87269c031e0c1358e0592fe0aec5858e031c0a2fac5f78e009c0b38141a1887112fe0f0415d8b63013a33b42d54e05825615444fe8dcf17d2298c6738ce90b562d8c3a783c110e1380e5f68bf11c032e846e78a631bff23fc4fe4dfd98ae2daa6fdc36708ba14126fcc5db120d37de50286d9151e241c6f84df5897616aa6f9c1a70ab21d542ed8df188ca359c12c4def857a01f26f6cb031bd137ae3a48de9911213426f3cde7185634645b14de79a2e1c9a6f2cdab1b62378e2748cb51139378665b8cbb1bbf13a46d4889c9bbb37746ba8a389bbb0de465b8a391b5a13a26edc2591ade28e26eccb351baf2a9c6eacbab07c5374e07c8dd1959e270421c8bcc9b9f1f6c3584dcd8bfe18e26e5c1c70c71372655686389b8f0b8c31c4dc5913218e26e1c4e30c71370602686389b7f2dd431c4dbd8f5a18e26ddc2a10c7136e631c849f041536de31c8af1041536d631c8327041536ce31c88e3041536c631c8537041536be31c89e5041536b631c863d041536ae31c8211041536a631c84230415369e31c850111bd369631c80e911bd368e31c8b4b11bd368631c878911bd367e35387329b3b0a143994d9b89161cca6ccc0730e65365e5cc87329b2b237c3e886389b27237c1ea86389b23237c4c886389b1f237c2f486389b1b28ec46f4d8b84b6237a6c4c05311bd361e5bd88de9b0b1ed446f4d8392f2237a6c0c73f11bd35fe19a88de9afb23bc46f4d7b904e237a6bcc8df13aa14ca6bbc8df03fa14ca6bac8df15b614ca6b9c8df062a14ca6b8c8df11a214ca6b7c8df0a4614ca6b6c8df16ce14ca6b5c8df0f4614ca6b4c8df074614ca6b3c8df12c614ca6b2c639045e04426b1c639086e04426b0c639004204426afc639179204426aec8df11d610726adc8df0a7e10726acc8df023610726abc8df13d610726aacb270e65354e1c787329aa3253c3994d4f8b2a1cca6a6c1710e65352e52787329a931a743994d4784ee1cca6a2c8450e65350e23e87329a8301943994d3f88be1cca69ec73300960c8a69dc733075e0c8a69cc7330b6e0c8a69bc733053e0c8a69ac73310c20c8a699c73315da0c8a698c4c1022134be3a981109a5b009c0884d2b903a0442694c4090221349e4e581109a4b04445ad89e09a4704441cd89e09a43044452f89e09a3f044435489e09a3b044414389e09a37044424689e09a33044403a89e09a2f04445cd89e09a2b0444478841c9a2704442a1841c9a23044408f841c9a1f04444f9841c9a1b201c3994d0b87ea1cca684c9b10e65341e20e86130221341620e81dd0221340e20e8abd0221340620e8711022133fe094841c99fb27ec20e4cfb8caa107267cc023083933de5e5841c99eb206420e4cf3880a1072678c41d14ae0002677c41d04fe0002676c41d090a0002675c41d00da0002674c41d0f960002673c41d07a20002672c5770415338e0ac820a99c328c41054cdf8d06082a66ec2570415336e231820a99b3013c1054cd796f2082a66ac7b10415334e1da820a99a3022c1054ccf95ee082a666c7390415332e196820a999323a41054cc78a7a082a662c20b17be18e2661c20b105e18e2660c415041532fe1058ae10c7132f610583190c7132ee105852b0c7132e61058b6f0c7132de10583a90c7132d6105896b0c7132ce10589810a6532c610585d50a6532be10581a50a6532b61058a8d0a6532ae2668322995302cc1914ca796460c8a652c7610645328e1ac8322994324541914c9f95b214ca64ec7250a65326e1898532993323342994c978a6616a446f4c958a661abc46f4c93851e14ca648c53305a2237a647c20b02e62782646c20b14a22782645c20b0d3e2782644c20b04f22782643cbbd064532160d7832299072a4c1914c818dc60c8a63fc2c9064531f643e832298f713241914c7996360c8a63bc75d064531d61a9832298e724341914c71864602243994c6f86462bcc3994c6d8e6a0c8a635c32306521cca634c32311ca1cca633c3230a721cca632c323022a1cca631c3230c7e1cca630c32304261cca62fc32300121cca62ec32317ba1cca62dc323105a1cca62cc3230c621cca62bc32302121cca62ac4fb0645314e31189e098a307c44f04c4f95a22782626c71f13c1312e18489e09893230c4f04c478a262782622c0fb13c1310e42689e098832e544f04c3f8f9e278261ec3d313c130ee4f08883022130e64f080b1022130de4f08b21022130d63af89e09867278448981109863278409c8110985f27843318110985b27842248110985727840188110985327845d98110984f27843038110984b27842d28000984727840be8000984327845308000983f27843568000983b0c8c1dc8732983706641914c1994fe0c8a60bc6cb064530561588322982712bc1914c1180022bfc4f04c0f80021d144f04c0d80020ce44f04c0b8db60002604c4c30001301e0538000980b2c540004c038eae0002600c02b00012ffe3f6800097fb0f940004bfb933e00025fcc001144e10725fbc0010cfa10725fac24d00012fce000896f08392fc60008a7108392fbe00086bf08392fb6000849d08392fae000808708392fa60008aeb0839) (ReplayFast.packedGroup 6 0x1eba7cdc8d312c93e665a286150ace2a847cbc08113da060c479862f0a493e56292818301013e4e22281a89f2336bc6dc84e91bf728e46ea8dfb0d313d2e7a582d89f1f34546ae8d631b4a08527c6cee510f13e2e0988ad69f13222c08386b717493e1e48386269bbb09cc0b78ddd0a093e160498b971ede21a27c1cd9108853e0677885549eff1ca47becb69052a1f7426a8e009ef32e845314ddb9ef6377428282731bb60de42ed89071ef13dee6ba8a389ef332442328d6914713dde77d856711162e9435b810715ba0484435825d0d0e1b242a288f3082618bc469852512ca060c24b8081037a1bc459783610086202427c8b4502ce1a446f38a871bea2d8c5c282bb1e6e0cca7baca1513553dce652868c9ee318841064f6f92560e627b6c41714953dae2c8816a9e73342c79c4f699e5e1a527b3ce83040d3d961678f6393da088447989d69eb73d6c5f48a630aa238242b3888b174a1adc0838add024227b27b0ccc309453d7e5008c63068d3d767428d6d081a208c1cb8b5512aa19fc73d8d011a0a34fa67ac63719ea0c7a7adcdcf13fa04ac704856711162e9435b810715ba04844f64f599e1e2d8a7abcb450c2a159c7aac88b13da2e9409086b715ba041a7a9cbeb17d227b40908add020e1adc5d2888b0ace382471185510da6298c7a8c74f1e9f339c2d54f4d85b23d2e5d286b7020e2b747a4c12113d93d1e48f82b90df2342c74283ef0f4e3cd41034f1b9e362f927a2cee10662295473f818e9e6b107c79a81fe9e873cc45254f4181be111420c4f3f9de22a443918b889c073a944ee4df597e637d47014f3d9cd60d1448784949bcf1ef42398691168a20246f34f3b8df2277279cc7a703fd3cde6758cef1c193cd656682269e673b740a68b890e460aaa798c41717c93cbe4958b469e5b20a4795c44509ad3ca63468de89e4f18843254f258f4e2522791c8f91bd13c861cc8f1f9256095278ec7971e37105c00c4f1997ca3c5e20b8bd29e2b33c46778b6317e6380c2d584bb1bce2a1c4048f110f793c4e5c28b629e232d143484f0f970a0aea700c1fb1436077c7004f0d9ada35cc785c46504b22a3c0984ddd947235d46d68db31bba3bf444e8cb519763c226eec80f0ada0b7c37d836708ba3772784c4e906f23754783c36708b93c1677e889c9bf335b46b98df89e070b7c1b3845d0a0a11ec34c8b4f14722f046d68f018ada1bec2744eff84ba036c4d58a15110e2e745ae86270db2386c2ac840b0a3a123c376855f0ff222840af83329dfb2eac3f54dd59baa07126ebcdd701953bee4d98e009c0b291c7024ef98fb62a7a6f4c2d31bd13bde05f8b2a9deb1d9c1af4ef39236158a778c143142d3bbe33682469ddb115c01f4eeb97762002774c3f3135d3b9e30881d89dcb2aec3874ee385ea2292770c4f501c53b7e5a0877e9dbb0df449f4edb8b0e058a76cc46d00b13b5e5c087b89dab0eec4bd4ed38b96066a768ca810d993b3e15a886c9d9b12d404b4ecb824a27da764c65104593b1e219801c9d8b2f1c40a4ec387fe26f2760c61d03d53afe56487189d7b0c1445d4ebb8a1603ca75cc6191bd93ade0f28dec9d6b2b0c6f64eb38e2637b2758c2ff1bd93abe4588dec9d5b37b426787329d5737b405d87329aab35546f64ea98cd237b2753c2431bd93a962298dec9d4700ec6f64ea1976e37b274fc7fd1bd93a761f88dec9d3726b46f64e998c1a37b274bc1d51bd93a5619d8dec9d2737b447a8dea9d2337b42a38dea9d1f37b41148dea9d1b37b42178dea9d1737b45e18dea9d1337b44088dea9d0f37b41fe8dea9d0b37b444987329d0737b426c87329d032bf46f64e7f8e8237b273ec3371bd939ee3ed859d083939e641e8dea9cef11d46f54e7580ba37aa739cb871bd539c63e08dea9cdf0f146f54e6d9bd601041914c87990e37aa735cdeb10060c8a734cb431bd5399e3c08dea9ccb0dfc6f54e63928237aa730c5891bd5397e0b28dea9cbb290c6f54e5b8d1e37aa72cc2671bd5395e2378dea9cab37b440b8dea9ca737b42008dea9ca326fc6f54e4f9bd6187c6f64e4d9bd607b46f64e4b9bd62b2c6f64e499bd61c6c6f64e479bd622f46f64e459bda14346f54e439bd603d46f64e419bd62d4c6f64e3f9bd60e4c6f64e3d9bd616646f64e3b9bd62e446f64e399bd60bec1914e379bd622a41914c5598aa37aa71acdeb062237b2719c51f1bd538c65af8dea9c5f1e6c6f54e2d873e37aa715cb410efe0432714c77d0c16199c1668a550325389e49b83329bb337646ea8bab009219ec1b3837905be07143f58de09c47380430a89b3168a1a445c28de69c4b35dc51c87990c4e386c6bc8d731ada1a642828e251baa2eac6ec8d791ae60b7c0e28e170fd60edc6f0851d06f2102c33d8559060605bc7114e2586ce012422e830306f205bc6488df988ca37e412c4e238bb6096270dca051ae6386a710c2f5114a35646ae8a0a9c3f0b0412c4e1d940a386e54782589c2f37545d58cbd19720b7c0e287eb1bbd38666188e19185e345c68d8e170e4d386668c8b629c2f383440482bb168a1a445c24e159b9e27f45d08c33186201ec2498a630b562d8c47f8473150e12ea709cc2f09f2010c7034e11980e0a5a707c6d90d321414648804908ba0c0c1bc816f1ae2176c12c4e0d961638345f48beb14c616ac04e85509c1b)) (q (ReplayFast.packedGroup 6 0x3bf436082df072e0d9c127845d1a7e22d480d50a9985a381c0a3888b174a1adc0838add024227b2853c05b0ba206846fa847316c5429636c85590816040414481b706b600e43868a3f126e228419987f91c36157c31386ed0f32123a851ceff14fa3d6c0fd50a1825615444fe8a6317d2373a84fcc91213b3f2484dcdfb1e0937866f08de4a13321cc24850978d0e0aba70bc56d1912323465c8cbd1c2e377c3b6832101aa39cc107509591e60d843178f959f2a1bc267bced7172e33dc3524e07968a20247034efb9df6381a7fdce850e76024a6fccdf91ff6386a849cca3088e04ba783ccbf1c2e3c1c1bc509184ba1b22847cceb1eb607ea846c0851c8e265a6f1cdb51b5e375616f8dd51dfa378a845cf7f13d937be6438ed118ea398c2ae8deea11314bc7478ae4988f3b447358c4718a61aca840ced11cd64202843ce1116a20a42842cef11b360c340568b88a1073bc46cd830d16322e22840c9ff1cc21aca83fcec5180a0dca83eca7d11d941ee82a8192a0f301bc1ba8258a0ef0b7c3b6507583a6266c57350738ab240546b78258a0e3355c6ac8280a0df0e5c5ec8d7aa0db3b0c49a506b837a2cba834ced11aaa116c3154fab882e276a713c3b71f6e0a240db835b00721c3451f8e27114238947d54dfb9b5236c46d984e91bf60de2833c49120cb21cc1d04f6d9eda276a6fccd791bf20de2831ced11aaa17b4056830d0c562e24830cf6b001d417e2b38efb0e4d417652a8e7f083220cc001841f072e2d541838acd022e09544c980fd1d2602dc1408edf03963e3a7fec0350e762e5a6f9cc911be5383e7078ffca0b73dec65a8fc8a0b31aec192501f83a6407a7c8cdb9147236dc34c8f910a093c0e65b8f029f7f14947df8410a0af111406f4f919b6a3e4465a8cb7113a0de477e8fcb88ba0b7c1b34f919f963e427f7ca05151e21d412c8d6f1ae228e41bc8fef1081415673b8be09c3f387c11a504d8bf24132828cce719de4142829cce919e241468048f5a9edf3dbc5a3504f8ada136c826c6fb133a378a786cd77147235e46b98235101e141434c8f0ca0973b641414f0d9e1a0de45e08259169e412642082c0a08f221c09f504584ba29f41578f5b0d0e33ac199504386d2002c6605041940a189a791c68d1e4540fe7598f44a07b355c6ac884ea037366c4995011810640427bdcde50a0a11ec34c8b4f1ef628e480d8378a0773b842105039992237cc20587990a3a189c1db8fcb1bed40de7708be09fdb281470e88751ade3fb281acbc101d940ce6498cc10f3a1aec10b50318c420872817c5c511d940466a08e830e4619948088060a05b386c3134fb19f620cca815cef3112140a6376891705553f167e28a389f4f18946a38fa6a04f27b4479862ea04b03542748dd50ed93e9e51a889f1f4e01ba811cf2b0f09408606d89ab142a2a6c7cf81930d020cc428780e71bb9407e1ba806ea03b1a0420b80e6a0372f046d990198ada227480bc99d09b537962fc82df06ce203c22e856d06f2136c37d899d1bc93ff62ac8e0b0db211946b48d6b1ff93fc67e486d90ab2102c3cc851d0c4e0edc5028ff110e937762c78d3d02d13f967708fe49eff19347bf4f7d84023df27dacfb5005137666ec87149c030b647004df39bba37ca7dbcfb7061d382e7058754a02b37742ed501386f224cc22e88b4a0233d0c18f4ddf8bf2377a7f3cfe714493c366488f0c9bf337746488df8a01f2d3c5e08378a01b097436485450826234c4b284970be23d2c7cc836110d61a4434383331e6e3c3c78a4ff39fe62e5a805c0030b2220c2804c333200f1a1c43550059b4236941d950039d5a367c75b8a2d1e8a0db4800c4170d013ffe2c8800299af3bac3ff8cd704893ff61bc8a391ff711747e24ff996aa09547cf4ff79fbe3e7a7fac489025d3fce28a8f7115cd3fc66d78db71b7213a41bc8a390df621042b68fef97822d3a7d8c48f1f613fb64208a389fd72d5412a8f449fd317ac48b4fe7913a267444a4fe5995a32c40024fe381fa3f860c0841e9fbf3b7c7c74f4b9e9638027eec54b0dde09926edc4170f2d3f2e65d8daf1b6a36e4274889d1f9628e2781c95915ae32446f88cbb1e06189c5ae83b71b5e36d46dc84e9113a28e44ce8841112a2d3c51289b89be308d443a82c1026237c2781cde10ada203c28285f9192237dc78186991bb537862fc84db0df626746f04fdb8ada377e26d86fb133a377a7eccb8b058209627ebced910a53e1657d8f849fab105c58e4fc99e060de46d58f7b0d323f242744fd3916a24ca7e8c12f12653f3e1b088089f2336dc7c883789e9b17ac2af4f859d0a3ae44d48f849eaf38047ab8e051e9a233a7e6c30716ad3f2e77e86991f931bec282856d101d3f1e42088749f8b141434c4f499e922b727e1cead14593d367018f4d0821380e7418e029f8311141aa4fbf830602045504deb9d9a37aa7decee302a53eee5ae8b9c9bdb33746728deb896e21bc6f581751bd93ee677182509f6f2f447dac34b1c17069c6eecddd060637660248dd91c160d9a7cfc0db13563e7c50a4fb39dda1c1a7d8c6ed02be157c7d7c7f911413eb627c83f706c23e5e7cb86f09f571fe42478fa98dda157a7d3c0611f4b3db43cb4fa39c3a27340284dd788ba375c06a4fa1959a252a7cfca9b03260cc47494f9d8c421f4a749cb771d26) (q (ReplayFast.packedGroup 6 0x1a346ee8de91a1a3b7447c826d18e234dc69c8d3b1fea1bec2748cb5196e254480d889d06f23c4c63c899d08ba03544ef85051be21a647854f4b9f32227465a8f4b09d21a346ee86fb1bd2343476e88f904da31c47fa4f259ab6355c7924f999af23bf47a986fb09d232dc65190129feb17e477e89df113a32ec1bc845d116a3fd2789cd5d1aae064c7408eb30b793fd64998c791fe93d4e26d8d5d1aae3bf44ce86fb106a13a47368f611caa39dc0c98e810b793d2e786856d1aee28e46b98e1f1082345c6bc8cf119de32d465d84e906f227b437d845d0bf222d457489330dea07ec7bb87270e8e3b1c01e4e1d92022a8c01e4de7a11e21ac02b877d0c16199c05c87d51a3a383c1db839d1aee28e46ea83671bf22734028862716ba2e744438a151356036c1668ad71e1a15b46bc8dbb0d820e5c2308d171aba355c6788cef0f1e260c2cb84e903261bec74985f91dfa3b94574889d13da07ec7bb87270e8e3b1c5dc4ddf9ab6355c6868fed9b3609b2707cd17197213a4847886b00ae1df4305866701721f5465e89ed113a383c77e8ad70df615b47864e0f9a3a346c68c8959073a2e741db8887185e07ec50a87271356036c7bb50739db619c26f9c5591be641cc7078a389dff1d0c209509d997e32f465c909c9bcb3b3454150b19dee21fa84acd031a0a1b727abce6b028a31d4149500d99d60ccc343886b1d8a07ec8068f57150a10427f7c1fb0ace18545a28e050f16233a77dcc751cd6269424489030526419683284be9efb04847be4f8f9dbe279c7c74e139a16366c6a987a703fe0f24856cfa1044d37c665187f5146e1962781cb850da53fee5338ffb10d224ac39d839919ed41166a08d45198a27b482280db135628544438b9d12b22b5c7818f7b214a07ec0cb87430826234c4b28497037a2cbc6f88c2f186230cc8568e131df615b40b385671e1a3fbc19986270f3242542478e150dda157c3fc88a102be42c43648ce719d223cc2d58b630c5e1d3c292818301021bc455083610822381c3488b850da60e343cf4df1a08a036c4d58a15110e2e747818df103f633147bd8de513da350c6a08d471a8a36d41db8b5d1dfe189c3648fed1fde23cc45a856d0c5e24cc6ef8525030602046f38ba11c3a08f44768a7d1e963d4c208838d0f3d387682280db135628544438b9d1e0633147bd8df11b6a0edc5ae86271c3a351c6f28fed116a24cc7f7856d1bbe27b477f86c911e618bc29281830102379c5d48ba103f61bc41b08f131cda32842fc82df03ee1db45028a8f1c72350c6a08d4518de3e6482280db135628544438b9d1e0637c46628f7b1b6a0edc6a38de516ba189c7f688b512663fbc2b68ddf13da3bfc36488f30c5e14940c180811bce2e846a281fb1a8637dc4768a7d1ea60e343cf4f9988222a847cc8f4b0ace381453e8e2311da1e7c85d8c131c3601f40bf85ad07420da459b82e10a4e219424884bf18da37f4496836f153a240c75d894d0f1a3b747768a37119e03541ca83750cee41e40ae8957088a160270dce61169a233a6fbcd47208a036c4d58a15110e2e747818de5198a3dec6da83b716ba189c7f688b5126637c42be81fb1dfe1b244f688f30c5e14940c180810de20d847f7856d1bbe379c5d08f131cea39b46508e39192a350c6378e5f1bed379e0fd86f106c23c4c77f86c91f5a059c6f38a871cea39b46508b5d0c4e386c71c8c951a86350463790a1214638244768567047a2a842088e5f0afa37dc70c8bf100f637d270cce5f1a8231bc70c8e1100f6124c77c4df797f62ffc4e8840f104a2f541b48b3709ba149c2d682a31bed38666a18c6f14ca06142d78c3f06d22cdc26e852710ca25846fbcc6d1bfa05541494f03997e3c0a6f8d04501b626ac50a8887173a36d46628f7b1be20edc5ae8df70c4d3c4e5f58bf317f230b45d08e071c1a1a4415d8d191e253d4659b886518d9388e7048e2321421b4c7a84c3f94ca16bc1b484dd05962584149807d188a30fc61a4f738d7616ba6f8d04501b626ac50a8887173a256456b8db3147236c41bc90ad0ada2f045a788411be137f647c8dfd1bd23dcc636504593da097436488f30c5e14940c180810de207ec1b08f7f1a8635046a38d4518de36d46d98cc5208a403470c88ed082215b46f090ad1bbe0edc51c905319d62e84199868710d63d4c1c6879ea0a7414c828825d0d923eb40b38de7150e37d45b1900d0822397c62a8e6b1eb6383443582bb214e015c3438b850f3e1df419986912166182c6b9866701721f541ce8ad71c3e210445a8933047a328c03e85ad166e219485585ab071a2e847068fad02ce429c3cf8dcf13fa12ec47f827514c538664f6825d0d9223cc3178525030602043788db506c238646a0900d082235146758ba106661a1c4358f53071a1e7a70ccf5b1c3221ac1db80570d0e1df4199860b0cce02e43ea839d1e1a2b5a85ececd0d9d42ee2a98efaa17325645ce50b7910e285285acc55052d42ce2a98e069baf375c1bc4f7581b6221c7ba50b19c3227b41b086f10102060c292862f11e61b240af8332a12b1e6424786ed0abe1fe44508db517ee0ccc0af81fb0d923d6c435868701b626ac50a8887173a2d741db8e19212a27b2857cedb1ab2356c1b150ad997232f46ef4f259b363c92855cc0d182231b280dccb706f2330c65a889d1b76) (ReplayFast.packedGroup 6 0x3b8c50550f19dc604d2877cee3047543b676b8486a1d73b5c5cb50e99dae0a02873ced700dd439676b86a497ef2fdc2a750e39dea2e9a870cecd056d437e766819ca1bb3bd439750db9dea043a86ccec7136d435e7758bb8a1ab3b141b950d39dd60912868ceeb0cd5433e7758454a19b3b8410750cb9dea0f72864cef50fc1431e72a89b4a18b3b6c27f50c39de204ba860cef10cb142fe77b847ea1573bac3ff50b39dd600f2828cef11205414e64a89d09c333afc54e50a39872270a83cccc5125d37f676d8ac09c373b6c45750bb9d0a024a711ced7109d37de77880609e173aec30d4df19d7e07fa80dccc5175d3bf67358efc9feb358477488a69eaf3b447ab4e179dc2385a85acecb216940f676b903ca0e33b5c8384ded9d9a37b2701cecb1c05401677090049d273b8474950899dea42227b0ce6d1ec1423677a908c9fa33b844f18e4f0c753d7e7788f5e9fe340e47f84de99e1a124a7cccf991bd2237c52d86389bd337a41058b250c7137a6299813d11bd3e667cc8de90a66283c46f4de9841602d431c4f9991be05ec31c4f539de20f22843cc551cca421a6efc19315362852799c5910de53bf6768807d05aa1aca703cdf50d22381c1b081fa9bcf3b3449d4f159d9a161279dce831d960ae479d50a79b36292278bcf1713b53dde20b88a29f5b286463a90809e1f0b1c1a88f4a9e9f170c50a8855110d3de673d844512a92fbe76d814aa1431d3c1a1855121422fbc5f58f78a1433d3c850506b91a6259424b906a9bc706dc6f9c2891f6f3edc080840b1be60d9c6f185591e1e1b627bfcf7f13d941ee205851c9c3f1f546fcc0b91c4f199c845c60b0efa401e80384ad211542960cb8dcf9b9e429484e8e269e1f42741db4dcf9f224292803c05710d611a48034f5b9eb621ac3438cf1066538260fd8ce91c113d6e0fd8ce91eb5401e84783329bc3203c6f0856c99df33bc8038dce99df33bc1994ce783f6339c704d0a10ace38226e7c1fb19ce3d6a6ffcdff1b9d40e665b8cbf207142a66ea90a90d2137566ea8f0f17f22fac8264dd597e63c345b1504d97423832786cf0d209a044454c841ca09b41344f089a7022141360008ab308393c36786904d00021c2420e504d93c20fb40884f0d822206cc20e4e0f9dea0c726facf37057633c467787bd170a2a1c6fa8b629e973d2c4598f4b211e21ac02b877d0c16199c05c87d51a3a383c1db839d15ae3c342b6904d106a277c5b9885f1aee28e46ea83671bf2189c5ae8b9d110e28544d580db04ba29f4364813f059a35cc70f88411af236ec360839704e211843c28d171e6e0aec6788cef11da41ec847825d14fa23b43648f0d0ada35dc51c8d731c3e210468b8f37057633c467789ed11e618bc292818303f602047d68f770de2059c3938361214e3c545c2858d1bce3bf477b8f329dfb23ec786856d1dfa1bec2748d5d1aae377c6558f530a12064c2418e929bcf35e477e86fb09d232dc1bc845d116a39ac6ae8d57126608f46518c831bce3e646f485090326120c7494de99266356c6ab868d1bba37a476e899511f23f4442882aaa0f7227465d837913da117447988b50c5e14940c181fb01023eb47bb86f102ce1c9c1b090a71e2a2e142c6907b211e29f44768ef7134a3ccc499507ba0f639845a688cea0f715947358ec710b13c4e67590a11c12159c0fd50139ce60d3c2fa4f3391f6377c7788ec7169a140c467879f190230548408c4f1a8e2a746cd8f329bcf3b9c0938f611cee064a7a5cd2b1e95413682684da9e530d1464084951432314c47c8e1d1e513d2e847886b00ae1df4305866701721f5468e8e0f076e0e746bb8a391baa0d9c6fc89cd00a22b5c786856d1ae6387c4208d791e96379c7a5908f10d6015c3be860b0cce02e43ea8d1d1c1e0edc1ce8d77147237541b38df9139a01443138b5d173a221c50a89ab01b6097453e86c9059a2b5c786876d0ada35e46dd86c1072e11843c28f37057633c46778ddf2026423c12e8a7d0d923c342b684db1a2e3cdc15d8cf119de3bf44ce86fb064213a43c78661176227b447680d511e63c4c3178ee10a4a03ac3c5818303f602047d68f770de2059c3938361214e30ac6168f150f3e2e142c688cf026638bc83d801510860a42809c89d196a2ac41f484e913da035447686fb11e63c4c2fc862f0b2e2ba42928ec701d61e2c0c181fb01023eb4378816706c2429c78a879f170a2a8c2c68cd70266233a6f3cde71976180c8094de7913a3bf437d84e9196e111c8094f4ba11e21ac02b877d0c16199c05c87d51a3a383c1db839d1aee28e46ea83671bf22734028862716ba2e744438a151356036c1668ad71e1a15b46bc8dbb0d820e5c23087851e96377c6f38ff504ba1b24786856d1a2e3cdc6788cef196a13a44f686fb0bf22ba40fd8fad1eee059c39390a70e8e38743cf8d091e493fd644e8efd1ea61bec65584e89e97423c43580570efa182c33380b90faa347470783b7073a35dc51c8dd506ce37e44e680510c4e2d745ce8887142a26ac06d82cd15ae3c342b68d731c3e21046bc8dbb0d820e5c23087851ab6355c7a5908f10d6015c3be860b0cce02e43ea8d1d1c1e0edc1ce8d77147237541b38df9139a01443138b5d173a0b3456b8f0d0eda15b426d8d731ada387c4208d791b761b041cb84610f0a3aac6ad8d571bce)))) (q (q (ReplayFast.packedGroup 6 0x4a2e6d18ef30ded40ae6d1902a9dab3b546ac889aa5133bbc2d14e1198aa3b2c7084f3d99063b4479e5287981e3af427752859daa1a12941ced313dd3f5e6478fd6a503323c825527f995e3bcc405527d99123b9c4dd527b99123b9c0f4527999123b9c5635277995e3bcc30b52759d9e0302939cec318420cba938ce6b1da22162937ce6b1da201f2936ce6b1da21252935ce6b1da20a4a934ce6b1da21aca933cec91439358e76481489dbf3b7c6b18640a4cb3b446aa862aa4c73b3c1464f839dde3e0a930cee91ac213da92fcebd1a0617ba92ece831d9627727b3cecb1ecd496e7418ecb15cd33d67658e8319e949667658e83063d35967658e830c6d3ce66a98ebf1e713b666ad8ed91aca231292bcedf184a2dc292ac07b0b56298c3de91389c5730947154dff9742298c5858dfea4a731c44c78884a17732540c08a7b2175494664a85910d8e42ea927cc95082e0ab485d524d992a24ac43490baa497325425590baa49332540ca90baa48f047432387e3111d4916009824b03c5490e4e9838504dd490631685d71621374e2bf87cd1ba6167a852c9ed044242943a1882a9efb27b47be82209dff27b48528efe9f3710447cd84970be138062088e01020e1ada7e7c1fb1f9e1c9a82fd05f03f541ae83581faa47f07ec1b083f6a47b07ec2b38614a06b0de481a89329f973f2c1bc523b86f20fec1c54e0b88ca014448389cca0f711941db8e0b20f5425e23280511c16207a7c3cf8708c93e2e7c584649bf30edc2e18df916ba01da7dac3b700a23ed428e4df3876e156483d4fbb9f760eda70fce1f073a0eda7f4c193055637cc7f4508b83260aac8458a9b027d389e71382cd03253d360c98df31e99378e6f187630555411e155904721153dfe19988ed212e3dfa7d7c3331f5e057a91cc727028e202291bc0430e4d48d627480d50df6249a7f3cfe709d1405e06a889d202e249a83bd07701a93ede7db86ab0b8548ce42a85c2a463040c40d8557087d412651c904904b1376651c89331bb21a627e3cfc7147148be51c8063014948b65478258a02b405412c522b80a2156440f522980a228144e64dcf92be0c2c28c502f9b9e40ba649c87316c2324a636c8730d8631b2913c8730755489643984a8a44721cc3fd522190e612fa90fc87300bd48764398966a4371aec3ce8c929ca31aec21a8e50a4331aec14c52178d7600ca90ac6bb1719484e35d872ca4231aec06b520f8d760242906c6bb0779482e35d80c4a4131aec17552078d760aa2902c6bb13e936ee0c089711b75480e0c08b3f02b935ee0c086491af534fe0c0856f1a7d48060c08790a3ff06045f151fd8b221de40ae51fb8b2208946bd4bf78b222c245fb4e7b8b22230473d51f98b2227128fbc591089547d62c883caa3e7164427e51f1882e0dec0ae51ef882e10b46bd51ed882e1d345fb51eb882e03dc73d51e9882e239a8f3c10513f239428f2c105031a31b261ac105131a30d28f1c10516c9478608287a4a3bf04141454cc1965227a466051dd965229d46364f61965216fc7b051db9652178a8eccb290899475e59482bea3ab2ca43d051d396520e9274ac64505663a528e8c645125234fa8e7c64503de39ea8e6c6451249472e3228ab8a39311143608dbaa38f11142c0815ca38b111447e8bf6a387111411951c1888a076a8dfc445022d46f62228ad2a37711142d351b9888a13b28dbc445174541e63ba837120f146d63ba895d1925428e3ba8407214546ce3ba82cb186946c63ba8044a35f1dd459c51ad8eea0fe28d5c77514b946a63ba84a4a34f1dd446c51a58eea17328d1c7750cbd46863ba8768a33f1b142128cc0a33b1b1400f8e50a3371b143748c34a3331b141538f60a32f1b145e251958d8a23828c9c8cf05f20e0a8c8c8cf09f21632702c8cf168a3812850cb630f3e11cc0d04f0396c61e7c78190a0a31f24ac5398dbaa31b24ac00b8d7aa31724ac5808e94a31324ac33f8d3ea30f24ac3ca8e7aa30b24ac29d5183925607ca8c0c2e720f145fe5f39078a2fb25d47b0517b94ee3d828bcc1911ec145de4338f60a2eb20d47b05173823233028b8c217198145be3218cc0a2db1484649516b875a39428b4c2a318d9459e2508c6ca2cb16d463651638876428a8b0ca6f2145457e54b8c34a2bb06c461a515b8bca30d280dca09203545660c58dbaa2af0ec46dd51558b7636ea8a9c0d902b945464f88d7aa29f12c474a514d945234fa8a5c71d1cf545264dc8b4ea28f2e2c43a5145846a2b5a8a1c9ab01b545060a383f6a27f13e40b3513d839e139289dca3312ed38065d28e00a26f174489b5139950e44de25d8dfea26b3b5c3858ef5073218d40378d8b15c940467659010a10f3b2c8434e1d9dd638727feced71ff9404e77a9012a10b351c84251339d9a398412486290d9d424e7789092a0ab3b8482a51319dc628aa897cee30ae144b67708004a2573b9445f51299de22e22893cef1107d449677887c2a2473bc423c51219dee09ea88fceeb00fd447676d8362a2373b6c2b451199db6248288bcedb143d445660e85c6a227394c07251119dba1af2887cee50dbd443677b8b1ea2173b9416251099dca06aa883cecd148144167668260a2073b3434451019dea17d287fcee10b7943f677a88daa1f73b844b950f99dc2063a87bcee1076543d676280b6a1e7) (ReplayFast.packedGroup 6 0x38dc73590091a3a3a0c7658d410df230dc68b905f0aa628640b0926d16e605fc1d085ad23aa17e46f091a7213246543b28e191d7625345ff8bfd1dba381473e8ea5201a20cc20c8f711ffe14544c993331326154c7918161143249b41d090991d7638642d69197232a05fc8d3896116e639ac804927920ae460c73e85531e46058450c926d0742426475d8e190b5a465c8ca817f2356478c7558e6b1a3a33bc7238e571efa1edc87a8ee51a52373c918924120f21edc7738f2f23063b748cb8cef26463c8c6388cd1231249ec6ca85fb0fca379c88192531b4e362c64a918ca6473d4462b91891b1e056c09d9322a0f347141f3855b05ae0d348c48de7220631c46c78e891b4e3d4476c90790eee37442885079a0f2323c608904aa0f30dbc1299079248615fc52c898aa487490c6619245110224440175245a48a463c89e91a5166644ec8c68d81094e2be42134d819b02150439e831b14d5469608e83df018d49e693c89931cfa46ac8d28eab1e4640248548d1d19de330c65a8cb719a2333c7bd92811ea2394436c82531c764ae46f9914f264a3b9407090f5169a3b0c5be922b214637ac4318df8a64b3c8c7a882531cfa465c8ca91a7264a3b0c10d9257207643d48038da11d563d4462b8d292312363c6bf918d1ba638a427392329ba736847918f5104a60dbc62b91831cfa3aac8e28d290ab60b5c1a68dcf2312374c9188d8f1afe491c3738357047d491e9208ed9231a491c30282e8a48f490c92385790f65491e92291b5248e129c0468218a48f491c95493291dda0a948a9829b218d4ca62a0873d15c616ca992d1a7234a428c6f5868b24fa40ec2dc9256a4f349ec93c80e10d16428c9928cad1cf246d2992ce51207632cc95c821b24ad4cce7cc9333196a3dec36c9325200e37cc77290551c523eec5c99233265a4ca2992d0f5169a3b0c67e8b7d21464c946f98fbb246615249155325a1d20cc497f8e26a6671be46a08ecb201a3ffc4c98ea5232a402468e8fc920861b649998cc50df23504765900d1ffe264c4198ea51cfa46947918d1d18ae094c992932b21ea3b0c3db90a31bda3df2999cf5126664cac64f91b4a66739f487a8b4d1d862df48518747096648ac6fc53319e920e347005321a642380a997d00f1f8d4bfe73b92fea65b15248674f99a00e46547358cad192232cc7cc8fe5233a3f1472b86d91efa1edc87a8e291f7641047c38d6724594cae8038ee5206e38a47dd93272653254c91553278e8e433a992cea51cfa3aac6a08e831a3a39548c58da71a5246246c78d9f231d4c8e76c8ddca0f33c8c1b791a724f649e4345903b214632c492b87ab20f2410a990d1c508314c7e7888f491f1248f298ecf232556028c7a8531b994a459298cccab20854c5e6a093159d4e33d2989cd451d4e3cea988cbed17e24c3e5d092549c3f347470f530d946e4a72985cb7319561e3c2e991751c8e49ba984ce7925394c1e2239174a09f17e48275305992248b47c553039e0232ec7825301a02a48aa97fd12d20aa14b492b5141a2824bf67a48f88a5f7450c7cb52f996e617e48f18f0120ee00b4737917c9dbf369476f5147a5ee32fc65e8cb9228e3f1c91d8dad1b663f9a97bd2c9197e32f465c9149201e36ac6d88fe6a5eb3bfc7538ea91f364bce61792eea5e3322464590d310724342977ce051a2e3f3a976cc8f191232942ec52eb985e345c82f4f9784ba40243648f9725994ba66fa918ca5cf3f4c7e592dda5ba3c22972d2d5185e48dc70291911f9e37d4971cf951f5e4b4a970ccbd19724b7e83b902525bb36a478252db8aba243c6eb8fd2a5b340bc8138f95185e3c44781cd171f9d4b5e3c58d171c0a3bfc6188c2f1a324b5c7ca9027205e03ac83592d11e054b5e6178fce99db3c0c676879f0f7a0682676cce919da383296aceff20d54b4e3649026a5a348dc8c852cf9d3e4972966cc2f1c0d4b2e6198c311bd23be61488ef8a59332f465c85f91fb54b1e9638c2f1a2e3f3a963cc311e224b1668d8d191eb2413282ecc2f18623c0c7e78f109a9f35246a78fbf19ce3824850904c9dc33b5c770905c9fe73b5c7418ff2a26f01ec2d58a6316c61e7c17c8947106e44da794ced11dd63ca27d3cef11dae3e9a77ccba100f63be27fdcd9d192a3fea961cef120213e1664a8d971f093d1e75f8ecb1e8d44e603d85ab14c62d8c2399138a58301ec2d58a630f3e016c89b52bf9cd63b4422c86b2a0c73bc46a39062a03f173c76b901e9e7f36646a38f3ea0a738e4439801120a54af662b88730e562daa95dce390d762f5482952b99c761aec42487c69f87330c0c08b3b1f854ade71d810514a61f1a95acc57020a080c5b552b39c762ca435087c6a563315c5948adf16d54abe6d384450a0e03ba956ce3b0eea01a43e352ab98ae1dd42938b6aa55338e4362882520a54a9e71d86c509021f1a952cc570d8a23545b552a3998624ac2b98fc2a18f3684495880d218d4a866d3892b117203ba94fce39043e414a94ece390412414a94dce3b04fa1f1a94ccc57062e2daa94bccc306da3f0a94accc3019a3f0a949ccc30ee23f0a948cda1008e431a947cda70e2e03ba809ce692025420e4b48d4721053cd66a58ecb1d4e342c7418ebf0f7616c45088f35063d41d67418ecb0b9e41d2801ccc30e96400a836cd1120d94a366888ec30ef5)) (q (ReplayFast.packedGroup 6 0x491c69d825d199e3e549468e08a48f46448c9923f246e3cdc7ca8e0926761ad499eca67267a039c6ed9246a67b320468e8e25091e356c6ab89491bba367c60a8f4b1c32313c2c1926d20523bdc522911e9c43356c6ab8d9b12d22522946ce61228642dc77f8d771f8a3474712848f1dca35646ae8d5b1aae299c99d8a2f1f3e0d3c4d19233251a320c63d8dd91f36366c33289491ede439279bccf11e6e33ac960d0a117da2fc45f992c0a51b1ad46f08b73101e3bf49378ef7223e09a47a58f051b3e41dc8d2ceaf2525333e6788f3719d648fc703913f185630b4850894d108644e299dca67265134ee84790f18d9243c483e508b9a3a423c6fa8fbb264a42dc8a1825d0d9241f4878913d026646447ead23f204e3e52878cdf519e235dc79b8fc5204e37847ca885f16e648fc703913f232230ac7d690a11e46320460a9081189e38626bfcd291a4e34ac68e92451af233c46b98d771e6e35b4459878b01d635fc84e8fc51bc2217c8788fd526563eec85b914304ba1b248138f95247e381c89f8c2b214236047918c15211642747dd8d771f8a378442f8ee51aba355c4d18d3aa11737e48458ea31a3a42748788fd526563eec85b914304ba1b248138f951c0e48fc89f8d771f8a378442f8f3719e230ac8508d811a863c8c60a8ee526763abc7a5875b24ce333c007533b9a2e33ac99d8f4b0dc2367c7e1929725262adc26588051f564ca48d285f306ca49849468e20a117422c84e8fbb1aee3f146f0885f1dca35746ab834f1a75422e6eb90c599224ce680a8e0a9a774c947498a2f199f4ca42f98187199d3f566bb8fc51bc2217c407909d1a3a38947728d7919e235746ab8f3702662eb405593371bae3f547498eb3145e34ec91990b72286097499486c9204e3e5491f8e07227e30ac8508d811e4617cc0c38c15199d3f566bb8fc51af202ac6eb8ea31f962eb40998de110be3474712848f1dca33c479b8ddf1c4e450c919825d0d92409c7ca923f1c0e44fc61590a11b023c8c6a18fd51a863a8c6bb8fc51bc235e472a8eaf1e963c243ad878f1956499c983800f267237627ead33b1e963c143708d9f0e8e4a5c94992a31faa3eac9948823218a46942f9818724ca13cc779908b1bb23b3c038917e999f333c823533b9a863a8c511875b1c1e3c5c9335339830e4ca299bcd1d1ae635746ab8d6d192232dc65d901525be3e1c9928df91ef73dec74950f1a13a34746fa8d731ada464491f8f95204e1b2412e9143216e3eec99593351bea464491f8f95204e1b2412e91431dfe41ac68b9237177e464c68e8e25091e3b946ae8d5721e2377c74990c7145d4cd66488deda02a3e1a995cd732601431e79b8cf1185642846e99328a1e335e46bb8fc51f9637d48c8923f1f2a409c364825d228642dc79b8eff20d62efc8c98cf11a2e48dc61590a11bc22ba468e8e25091e3b940898aab140e48cc6eb8dd3265202bc41890c51d5e3d2c7848a230eb643c48448ee908a242cc2238dd8a18b3a8c6bb8fc51bc22ba48d28a231e963c14370874721b642cc22886031bb1374e8a18c2d185635dc7e28de111ba33c46758dd3182a304c791913902c217cc0c390291bb2302419e885121894ca67e692479d7641c26e9cd771f8a378442f85f3030e40a4667cccf1bb135fe68e8e25091e3ea468b8df5205a44f49828d7f1af24914825900f1a3a38942478fa91a2e3b948478d5d1aae3a4c6e98f9725ca450c5d680ab216e4b847bd92329ba73b946ab8d5d1d2628bc68e8df51f7642dc8a1825d0d92409c7ca923f1c0e44fc8c88bad015637e47bd8f37185633c48508fcd23e635e4922904b201e356c6ab8dd720ee17e442f8d811e4630546e98a8b1d7641c26e9c9490be6061c8238ccf1fa535fe992813325ca46447dd923f216e3e54848d1432122409a992ce25091e423c7138ddf25f74bec7dd4f7b9d6634ea667c583190a38626c0cc2d185633c46758e95182644ee42191389d2b31dc0b08e18a60b49146b98d6d260934ee2308fc102ae47fc80085751d5633c475191a506ca288c7a586e1252e34ec74a51a59d4643c47078dc70dc23d2a89ed2451ae648b49145245a11e42e470f90b725f5490e6ae8d57255f3adc87f4e3f9cc23b2416e8f63049218a486f8e3f21a93a5674a8e3b255d412e8a28d731aee41226e8c2dd1ac949466ce808f24a143c66ae8d5921e1494e6b38f86a6474b546188c2f258a345c91b5039a07237ec36c5079a13a1b62920cc7f190638247df5231974201ec6f491ce9b9f1e3c3309174a4f33a9c6b25333969a4642933c5ed24c942c668d8d191cf54b168c892c4a2232a946b24fb39ae2405290dce531d423a6c70490a518ea317622c926a9c1340bc8134ce79e26339c7049186a44f436c7b68f52a3b7351c3918df6a3b31c8c89451a1934a08f484d525785722a148c88ceca21740dc896910b0a5a0f348d39256a4f7304c640855310be3c8c0b08bff1c322dcc50c926d1cbe395c7318e471cd6332c93d8813045610c400d91a123b2476c9138c5d24364a7421e8fb2a44f489c791896d1c6e2fa48b28025222242c40bc92670471442e81b912d0a5a442a998c65314ce0cc48748e9312623f7a803cd1720bd38a67149006a63f33bc80490a91efe4c7c9888f5b1eb2383482693311e923e22998d009266248f49758f231826) (q (ReplayFast.packedGroup 6 0x3c8c9ac8f952346217c5b988dd15d24d7422c81c9155e409c8528e190d923a6c6098ebb04ba450c85b8fbb191632246478e152166386c13a855d20523e6c84c92e0a48f41f470492d904ba3e548a18e07216e3eec816932b1f8a378442f92471dca26142798f6f1aee3f146f0885f1ab2356c6ab93611aee3f146f08321185a30ac7898d791ab235746ab825f05222ffc75d8bfd071a3efc6e98ea51a8243a428a83991ee23c7c92c8f9f14223f946eb53619c32305475d9360a48f3dbc75d92471d7635dc7e28de115d235646ae8d5718a205848598f230b2e3e7c6e99364a48f386460a9360a11735fc68e8e25091e3ea468b92d51afe34a46958d1d211e422c923902d260a3eec85b914304ba1b2483e933f1e6e3f5489f508b9afe3474712848f1a56345c772908f1aba355c86c81510cf23c7c749908b205a4cac9b881331f3e097487853719dfe41ac5df8d1d1c4a123c68b8ee51bea46448c9923f246e3e5481386c9218e09729b3cfcd21c942067928dd8a6d7450c7728d791aba355c6ed90011d26377c503936b1bad4b6e68e909d204e1b2412e9143216e3eec995934b23462dcc77f906b1a2e37d49378e61232248dc9a6934ea6ef3b948478df51e2635dc966923f1c0e46446158c2d26ee4b34772813301564dbc6168c2b248a412c8478f131af235746ab92db1e263e248478d771f8a203c6f08b73210235dc7e28de116e606246168c2b1c4a123c7898d591aba355c8a190b71bbe3eec7498a2f1f9a4d9c2c587bb21ca3bb48438fbf1c123eb49a753678b6241c2840c25d0d9241f47308fad21023bf4937934f04923bdc4878661264a35147b18dd925be16c46cd8e9d26cd4b6e81693051f764c9480790b71d26450c517825d1f9a1b2483e90271cc24da49b68eed210e3efc508866520ee4b6c2fc8b7324dd4dde89e932b1f8a3eec6f090b70312450c12e86c920fa409c73085b1213e37649b980e71bb64db477686651f7e31ec843509f9aee44f47e28de116e649146b98d6d19063bf4937823d213e4054705536f9c4a123c8478d791aee35746ad8d5726de40b47e293751bae4ddc9b683991e5e3c7c7498ddf2286097483e8c831bb216c49b8536fa59a423c7898d591aba355c7dd9325216e3a4c8a18a2f04ba3f34364907d204e31ec7df85b126dd4dde7898d77142211449208dd8a6eb35cc6b69334a6e7356c6ab93719b3625229b7c7bb21d14db66ac8d5721da162c872536b9ab2355c3dd8a1121d94da60c48f7326b6258493753679d66114491353659e4243a27b7cebb1aee32146ec8d9b1ab2356c6ab8dd321d23dbc4a453619ba637747b790e89e5330b460a8c811cd63ca46168c2b182a32047358c4f18a2097c936829102fe0e848ea8e37255631b43b293629e5338643eb8857173e477c8ea80bd24de3ca47218b1326394d8e58990b29807320468e8f952346217c5748e1918064d8c81386c904ba450c85b8fbb1916322485953639f2a243c2ae866107d24b7c75493631d763bfc68e9245209635e46ab9143216e3eec7838e151fa60e347cd8a11030e4d84875536384ba1b2481353619a9a4d7e7f19258a13317cc16e8a111fe54d767ca8eff248a412c6bc8d5b1aae49a49368e531cc6395c72f890f0cc20fa47cd92df1a824d7485b8fbb1e0e429484c8fd2a6bb450c12e86c9204d42666cd824104da37447f088aaa347491482592f726854d666bc92452096403c64092cd1c0e30ac616935902c228649ad926d02fe0e842d689612346426490a8e9518d6316c6098291180e1a6c602823921463384131836b2086466473b8e6f221d4d6e2fc866107d23f6a9aacd791aee3f147e58de116e6217c6408f131c32313c2c18ebb24d249b48238e531cbe46849aa4fed9af235dc7e28fcb1bc2277c5748b73213a320477f8f95204e1b2412e9143216e3eec9a5926f24da4c2c7298e631cbe3c246fd8f9b1e0a339467190b31b3e2c4c9a990c31bb1486e6bc8d771f8a3f2c6f089df16e642746408eff1bea3c446ad8d571e464d647e78f95204e1b2412e9143216e3eec9a5926f24da486c72b8e5f028a07248528f9b1e0a0b746a08dfb1d76497484988331bb23cbc7f6535996e6217c6408cf119d630ac6168e9514320584609926d2272458649e8c0522c14d5e6bb8fc51bc22dcc42f8c811e26386462785831d7649a479e90471ca6397c9aacdd91f7e366c96153539e12375c43d8eaf04824d46951863521b54d269a5902d1ae635b42b28c5321661e3c9a4534fa69640b45748b731e4635cc6b6926d0aca314c859878f213e40547c3534ba05a35cc6b6934aa69b4d0c5b98c751a3a35cc6b68a19204e49b4364825d228642dc7dd902d26564d2e33083e92693427c80a8f86a68f2efc77f906aa68b345c7d692371dfe41aa9a1cd1d1aee37847e29027205a1b247bacfbb1eea097296ad245209637d461792d525b24b9497b923710be44fc79b8c812682304c4218e14a68338644a68c031c294cfe7b4933f204e44fc7ca923e9ed3345c6fa8f111f9e409c7ca533f990235e4922904b201e37d48138f95247e4644730933f10be1f5c42b8de123aa3bf49379019208608f47e98e211ed2420a99fcc2d185633c46758d811e46305470c894d180644e2923cd171dca37d46bb8fc51dfe3784835885f16e62efc69d825d2286) (ReplayFast.packedGroup 6 0x464c61790270d9209748a190b71f7640b49ba932b1f8a04cc5d680ab1ef6375a808d3331afe404479b5091a60a4dd49be90b72121357e922904b1af235646ad8d5f1ac24d0c9c38fd30f0a1c8c795911ca0233b94922908f1bea35cc6bb8d6d1a56349c808909d1f8a4e2c4078c9126ea40549be90b722860974364907d204e22cc3c58f951c1648fc8c88133175a02ac99b538b9a56347476e8ee5211e37d46ac8d57271635dc7e2909d1a3a34ac76e9143216e3eec8789143216e3474712848f1a563b747728df51af235746ab8aa3029a4cac8148b4d11664ca47048a2f0d6a3e54749923f1bbe46441a789a31bae3c3c91950f1a70e039c6ed8ee51ab2355c878538b84ba1b2483e902711661e2c7ca923f23224e2c9c680e71bb643c2808cd2b1dba3b948478d591aae40448168eff20d63474712848f1a56345c76e8ee51bea35746ad9143216e3eec61792d9246e22cc3c59191227a2a8c9c8501184ba41f4459913d15464e349c0d38101cd4e460999020a727376c8724f7b9a3a38942478d5d1aae42dc6ef8f7b24654e2e6bb8fc5213a3b747728d791ab235746ab81c115463764995937d265228bc4188e931c4e0d3c4d18dd71bf23a8c1e7845121ca422486d839914463abc8c753339afe49146b98d771ada4ccc648930526ea40547e2937d1bc242dc5b9914304ba1b248138f95247e44fc79b8e0727122d349c58e0aa6674de4999913f247e345c7ca9237185e4e4c68e9379227e345c91b8c2f247e3e5481386c904ba450c85b8fbb205a38942478eff1a5234ac5df8ed11afe3b746bb9391190631ec6ec8f9b1b364dcc17e91cd202234ac694913f247e2d349469192a0234cac86c86751d4a404481453919af235dc68e9379227e345c91b8c2f247e3e5481386c904ba450c85b8fbb205a3f147e591a316e635fc9c8932b03ae0384936926f0cb61594723917521354e4e7919391269940465c19010a72334749bc913f1a2e48dc617923f1f2a409c364825d228642dc7dd902d1a5234ac5df8b4d251a464a9c7c23d21154e066ed90f19d7643a2999cf371afe3b747728df51ab2355c69593331a3a38942478fa91a56345c79b8d7f1dba3b948a190b71d7641c41cc80fd12ae3cbc7d08f2b270e0704551814d20523cfc89e902d169a3eec9c192e4a6670974364933319023b747898d77204e3e547039389234207046ec8ebb26fe3efc7528d4d21e14cce8138f95247e381c6158c2d1d7643a41cc8f2f271a2a8c89e938126654e366ad8d571bb93c3e7878471223d46866bb8fc51bc22dcc6bc8fcb1e26356c6ab8f23248e28646ee8ef7234249a44558dd91cc6397c7d08d471b36375c7df82411ea54e2e55181d7248e3c8a9c4ce07185a30ac91f8df52702464279fcd591aee356c9be8dd926561c8c79f911d148a3d2a9c3cd5b1aae37729c2d1a124dd4e0e6198c31270325344218290a6ff30b46158cf119d609d41c69138a6fb42747c88fbaa6f735e46bb8fc51f963aec64092452096403c7ca8daf16e6398445b8efd24de3e6c78291a11bf637640168d4d0cca375c7539358a6f33bfc83550f18cca4d6289dc94d22754dc66078cf119d630ac12f9138a6cb1c8c88d53618c06111c50692dea133283486053599ab2355c9af90ec9b5f49148258d771bc24bdc7e29027205a1b2412e9143216e3eec6d78db5209d300e6528f809fdb3f2c65a8f051caa39bc6eb890b1d4e0904913521b8a12458673b91749fe749148258c831fa6342c9b94e15949a2d441485349a4de31ec8138fbea69f3f34228936ca68736d46d793679f964dae9b58f08a103409483b936b996a3c12843cc73210d491e63a8a1924d94dde33083e921173c147804d7fa48a412c6bc8d1d1a2e34ac6948d7f2116140c1c493771f2a38248d18ae9248e3e5477f8d1d1c4a123c6bb909d1f8a409c364825d228642dc7dd932b26ea4b6c63d8f9b26d6320c0739080a48f40b4982913d201e491c712848f1f523b94922904b1af235646ae8d57228642dc7dd8c8b19123c1c97290b3026602ac487932525c23f4c749852908a24d9c517524784ba1b24813508b9afe3474712848f1a5234ac772908f1bea35646bb8d5b1aae422c5a692471dfe41ac68b8d1d1af235cc6bb8d6d247e3e547049237185e4d3481393431e461b245b98ae904ba450c85b8fbb205a4cac7e2934b269e318c6418c7b1bb23e6c6cd8ea5269249c47238e631b9e4cd49a95247a27e3cdc9238ec51a3a3b94922904b1e263e246bc8d57190238546408d171a3a3b947898f891af235dc6ab909d1f8a37845b98ff31aee3f146f08b73213a320468e924519e235cc6758d6d192240547c38e0b1f7642dc8a1825d0d92409c7ca8e07185630b49ab8c1518263c8c89c8a1902c245849364ff39f963fcc6bc8d771f8a3f2c6f08b7310be3204772921b182a38647f68e07189e49b433083e921353fce9958fbb216e450c12e86c9204e3e547038c2b185a4d5460a8c131e460a4450c926924da3aec13a8e531cc6395c8d08fbf1bae3d8c6ec8451030e0b747f94e15a05a4c1489e900f1c2a305460192cd1c0e4d647dd90b72286097436490271e52157433083e926b64b7c42f8b731d52386462785831d7649a48238e571cbe3d8c84c8fbe9c2b35e4922904b201e32047628eff1a3a38942478ee51aae))))) (q (q (q (ReplayFast.packedGroup 6 0x40b47c88e25091e4dd481386c904ba450c6bb8fc51bc20c8414e8d791ab6355c6108c25183e43547238e691cb6375c85285a10d4637446ef8833219a3cbc4a8909904d94e2e7108c0d19e14d7e332935f20794d0e8138e090d920974842cd4722864e1c8148d9b11561c8c7d09129210a06b47a5534f9a8e423c789907d1c1209748a193872052366c45587231f4237dc332937f1f7d3fb616e90a4a6a749647bdcfe31c45358663c90929c9f35dc8168fc51bc2106c14e93751af23bb43328a111bb2375c7348a0d21aa393c8804f759a8640b49ba8d771f8a37845748d791ab6355c626862921a6435c8528ef719963a5c1678f0924ca367c00791f304d94c9662692d19c9e435299ed0b71aee40b47e28de115d235e49ba8fcb1f22389479f50999b3e3c229b6ce9f1aee40b47e28de113be4dd46bc936d26b231ac7768665142242626c0cdf5247e381c6c09190a6f73bb42d086652133375c84c8dd89c4338646078cf0a0ab3784190829d1842309460f90d51c8e39a46eb86a31bbe165c8665329a05a35dc9b68c851bb2061c9c09372a6db35dc8168fc51bc20a7442f93751dfe35e470c8ebb1086253445b8c0f05223e6c6108c1f1a923a7c9ac90d5142239a46eb4f3f9e7e1d1c2a48f05246637ec3e4878f1bae2ec48554f3f9aee40b47e28de115d23e44712848f1af24dd47e590d321ae1e3c2cb8dfb1bbe3c143518ab11bad44ee8c88cf199e233ac89d53858b420f3c7a94ff3835a3d4a667d33b1bea2d344598e091f2a48fc6679190a03709046e8533b9a2e4cec995934b1aee40b47e28de115d22dcc7c88e25091e4dd46bc8fcb1afe4de46958d2920363b747f98edd269635dc8168fc51bc22dcc9ba8eff1af23f2c6408aa30fca4e14937926d1e4637646eb8e531cae397c92381451a8e381c7828f951f36242c18690a504823cfa7f9cf37227e48fc91b8f95248e409c79186c90dea19d44c1825d1bb24c9c867914326e63c1477490290f0a0c347f94f3fa24a3d0c6e8501ba6564d2c6bb902d1f8a37845748d7926ea3f2c84e93792156435c80d8f37227e48fc91b8f95269a1d1c79193459e0a1e3c6fd501b9dd24d2c6bb902d1f8a37844ef8b7326ea3bfc6bc8fcb26f237d4640938524de49b46eb8e571cbe39847678ce518a63c1491b8e071bf646447ca8f9b2616429479182dd029e07246a090931bb23aec485830d1c063ffc80d533ba05a35dc7e28de116e635fc9bc8bbf1a5634a45a690111f2a409c364825d22864cec9a28edd22862d34695902d1aee3f146f08b731af24dd47e58d7f19024e146eb8f3f270e4db476e9380a68b3cdc8c993451e464db41188bcf1dba40b47c88e25091e35dc7e28de106424dd46bc8d5d1ab6355c9949381145e25247cf8d9f1c5e4154784533b9f2a409c364825d22864db481693751aee3f146f08b731af23f2c9bc8bbf2676464c7308a672702388299dd02d26ea3e5481386c904ba450c6bb8fc51bc22dcc42f8eff26f237d479b933b0d6a4dec99e92d09fe73cac8574f3f9dba450c85b8eeb1f2238942478d591aee355c0e0814d1bb240a4228859b21ca03f44ab8fa11e563cfa9b6d0b71aee40b47e28de116e60a747c88e25091e35e49ba8fcb26f22efc2cd85e10906375c9198ddf1cc64e146408f37227e464c91b89cf1c5e43529c2ce631dfa49bc782802d1bf54d169bc8bbf227e4d148c94e219c4237646419384a02348fc9c49010a6673eec9a3d02726df42dc9b786c89abf1e642478edd228642dc7dd937d227a2a8c59887e51abe40a29b7d14304b9404689f8f36a04335646ab8ebb21d14e066ac8d57270135fe6bf9245211e35cc6bb8d6d1a3a34ac6949021197e32449829375202a3eec7e290b71bc2450c5b9825d0d92409c7ca923f227e4044281838901d6382c83e81d726dd408668e908f1bea40848169347204240b46bc92452096403c6948d2b1a2e34746bf8edd2666140c1c4913d03ae4db4712848f1f523b94922904b1af235746ab8f0725ee4b945b98e61026649bc7f99324a6db3eec85b914304ba1b249b690271f294d1e9a3901101d641f496c8f74a03b39848c8536d83ae450c12e86c926da37845b990271f2a4dba9b6cedd1dca49148258df51aba355c91f936f23222dcc09980ab0bf24c9483b8e93145e47cc7e6938d26da1bd42288fd29fe73fcc80e8e92a0433474712848f1a5635fc76e8ee5211e37d46bc8d771aba356c6ab909d1f8a40846bb8fc51bc22dcc6948d2b1a2e34746bf8edd1dca37d46bc8d5d1aae4ccc28183891ac2097436490271f2a48fc70391911cc23eb47918d451ef608c432d8e611aee3f146f08b731dba3b947898d7903ae02ac37a93491bae37647538d9b26a63fb48ba4f7ba656427c9be8dd926e6039c6ed900126da3a4c2288f7b1c4d40869a390110a060e24075907d1c1209747ca9143247e42dc8c88fbb265604cc05590211bbe375c37a8e931bb24d3c5174f7b869e375a6b0cd771f8a37845b9909d1c4a123c76e8ee526f237d46ae8d5b228642dc7dd932b03ae35846bb8edd1ab2356c37a86751bb23dec8144d619e464084923813325a13dee9b9872301861e14795911aa6df3b447728df5247e4644730813301564dbc9375347a27e48fc7ca8ee51af235dc68e8d171a56349c9a38eff1c1241ac459878b246e) (ReplayFast.packedGroup 6 0x2ba49b88fbb215d33c68c98df5247e381c8c88c2b185a33c2857d0b7228609743649026a5ab464c6fa923f1c0e46446158c2d19e1447668b8ccf23263cdc9bc8df51a3a447469592d51dba333c9a78daf23263cdc3cc848f1afe49148258d79169a42bc84891a326de2ba489e8b310fca409c364825d2286357c9c390291916322478388ab219e3f4c7d09010a15f3b747919245209635e47ca8e07210a4e343c280e711563cac8e08ddb1f4242bc76e938d11563e847918c77248a35cc6bb8d6d1f8a46846f08c9116e64054705924716621f9477b904719d63762857d305227a403c59887e5208e42bc5b99021248e1e4c1f4855d0cc24b7a857cde11fa6351c6cd8723215e44a46e393472041447688e8f951b0248dc7b491910d9209748a190b727063eea88ecdf5247e381c8c88c2b185a33c2808cef719d547666cd91d8a68f2e4c7fa4ceb8e46351c6cd9128a5ab345c667934f0f32123c7d48d1d25aa34a46958d1d1b5e333c6bf8b4d19d6468c9b78ae9227a4bc47dd9346a5ab4b547dd90b7228609743648f691b023e548084ceb9e46464c922904b1af235646bb8d5b1aae3e547039085216e450c12e86c919d637847e29305227a403c9ad924723aa1d9486b8ee90e8e0cf480c9047139217cc88e90231bb933ae7918a191e6e05846168c2b18ee3c4c7c48d5b1aae33ac42f896d16e63a549348ebb26fe316c6098e571f7e0a447b18d41180e0b7411c8e031dde20cc20c8f2f236e3e4c6ee826d0be634dc6cf925f1e961f6436e4daf9a2e36ba9c4c597206d36be66791931e6e36bc0e08aa31dba4e249b7913d26f237d468e8b4d1b0248dc7b491910d9209748a190b727063eea9c4d1931f2a381c7898d7727122d3475d937f227a3efc9af8dd89b0334746c0535f9d4a35349af4daf9b5e450c12e86c9204e333c8c98f37267e37d47ca923f1c0e1e2c6158c2d19e246429abd001248536be66791931e6e4cfc89d8d7f248a412c6bc90b726fa42149828f95201e36bc57493711a3a3eea9b8cc8b1912434a89dd19322764df4459913ca27742dc8a1825d0d9237d48138f95247e381c3c58c2b185a44ea99fcccf23263cdc60a8d7f211e4d3c99f9371248a412c6bc937d260a403c8428f951b5e2ba49788d1d1f754dc685b914304ba3e5c3649371216e450c12e86c9204e3e549ab8e06a6e34c149b890271f294cfe66791931e6e3054667933f1f2a4dbc89e9355199e1e642478fa9169a4b5468e8fbaa6ab42dc8a1825d0d92409a99fcccf23263cdc9668e071a3a34ac6948fbb216e450c12e86c9204e4cfc85b914304ba3cdc9228d731ada4d5469d8c91169a4ce299fd305227a2d3499f53719af24914825900f182a381c9b8935b1e523a548339246a6e330b46408e6b182a217c5748e191d2a31449b88f2921a638dc1f48661162645cc95a9164a10b4b3468e8fbaa69f423c6fa907d25b209748a190b71a3a3eea9b7d37d26de409a8c9d379227e48fc68e8d171f2a48dc6c0cc2f26654cee9328f191ba1333e68b8ccf26564cec8168f911c4a123c6bb8d2b1b023b748c98aa316621f946ec93431f2a48fc703913f1a5637d46158c2d269e1e2c842825d0d92409c7ca923f19e246428c9cedd1a564cec77f8d7f26f22efc79b913f247e48dc7ca8c2b185a38243c59193207a40b479b913f247e30b46158edd1dfe35646bb8d570dea37646a88ebb1c2a3e6c74f866526a540f69c38d4305fa039c7b88ddb1d76385481e8f9b1c9e4b3c3148fec9b0334a46958ccf26564cec6bf9379177e360489f923f246e3e54704878b232640b49ba8f95204e1b2412e9143185a30ac7c88e25091e35dc7e28de113be3bfc6bc8d5b1aae3dd481693751f2a409c364825d228630b46158d771f8a378420d8ae9053a3bfc6bc933d1d7638547cd8d491d3e4d647768665142237646eb8e69141a435c99291009eeb3c8c6a18f751d7638547cd8e9f1c9e49644198f2f1bba09b42f981871b3e40a46ec8f0910a235826c0cd291a56333c995933b205a35dc7e28de110be4dd477f8d7f26f237d479b8d811e6e34a46958ccf26564cec8168f911c4a123c6bb8fc51bc2217c9ba8eff1afe4de46fa8d79182a3dbc7ca90271c121b243c5825d22864ca481693751f2a409c364825d228642dc7c88e251aee3f146f08ae91af23f2c79f902d1f2238942478f371ba635dc7e28de115d24dd46bc8d5d1ab6355c8639381145e4dcc4a48f9f1bb2367c2cb8f09088e42aa994d23723224ca482a8e2118de31f46428f9b1bb23a7c6cd8665030e4dcc83188ab1e963e847f94f6f9bea48fc7038c2b185a44ec6bb8fc51bc234a46958f911c4a123c5748d7f211e1e2c83e825d228642dc7b78b9314aa48cc6ef85490b2e434a7b7cd771f8a378442f8c151f2238942478ae91ab235746ab8f6f1c323aec6288dd321d2434c1cc85971ff136067918c771b023c8c63b8d2b1f2238942478d771f8a37844ef885f211e3c4c6bc878b20fa382412e8f951c0e3a546358ebb26fe374c7df93871d4a350417e80e71ee2376c92c937b20e136066c08f951c12350c9b6902d1f22389424793751f2a409c364825d1a863cdc7918c771aee3f146f089df10be3bfc6bc8e9518d63aec9bf8dd31f364e1c74f82fd27023dc49bd9258a6db48dc8c88ebb116e3e6c74f936d2716)) (q (ReplayFast.packedGroup 6 0x4daa7b4cfcb0eb61b849b54d8191ee3c128d1c6a321c94b366cc913d9d5e4a8a982c78f22e935de3c78cab176239bc8ba534f9cde4d3a84fcfcb15222c649b5534f8fea45d26bccfcb098e177c9b54df59f9a43a288ecc3722394de60788ca322e935fe3018447211536be05681ad079e420288ed11d1b5e35fc9bc9245209637d46bc8d1d1a2e34ac6948503071203ac9a7909f1e4631d46a28d77260a44f480792cd1f2a468c6c08b7315d248dc7b4935d23221b240a28e6104ba49bc8a18ef7121e157433090b725be3eec78392f11fa63b748538d9b11563e842288f52a59b35e4922904b223a36bc1c480eb269e427c7918d77260a403c281913d1a8a31d47358d291a56347475f8d7f1bea4b3491f8e07232236047308fad26d22dcc0bf83a112c247546f0935b2412392c7918daf214e1e9c0738ddb210d392e7e98e4b1dba1dac9c6908f05fa030c75d902c9c971d949108f232156435c626874721aa410c7258bfd19a2424c9be8c0d08d64452816cf271be14df61b78c6c9aef37d46bb8fc526fa378485b8b732286097436490271ed23e547d6923f2321427e88e8daf1a5234ac68e9245209635e484f902d0dea19d476e8d591f2a423c7928fd31e0e4cca6acd02d1dba427c33a911d1b5e34a46958d591ab6355c84290471d763514061911b1be1423e3cc848f211e411c81492faa23720a45ed8f2b1e5e446c4a489c91b3e3d2a792cf2520464d92816d09f223a34746bf902d1f2a468c57493711f7642dc8a1825d0d92409a816cd79248a412c8169305201e427c88e8daf01d64d3c1c48d7f1c0e421485b914304ba1b2471f935b07d2243c3308f1325cd38fe6fa923f2322398470392cd1c7e4b6c937927121ae318c2b28c4b02821d9448c904324121e3c9688f609c7f05fc8ea876521ae42ac3a3878f208540b684f911d1b5e03ac9a783891bea35dc7e2937d101e378485b8b732286097436490271f2a48fc70391911cc23c4c6ec8c83121e49ba789cdaf071203ac9a78d451a5234ac6bf87a71b363c9417e88ab23e63dc47d08f131dee0fa42ae866122524b7c18691a51e95427e88e8daf01d64d3c1c485031a5234ac6bf92451bea35cc6bb8d6d227a3f149be8de1216e450c12e86c9204e3e5491f8e072322398484f8d451bb21e9c6cd8f2505fa22ac8f98f711f423c4c8628d791f963bdc894830d1e963c1481692929e273c4c8138df51f2a48fc8c88b731cc21ea414e8f89269249c471f82491ec63a643328d64a05b07347578dd6a23b44746bb902d1f8a37845b9909d1b5e4de46fa8d170a0603ac99593751e464d14704934b18ea4d34937923720394d166d793751a8a3c8c281932b01d634a469593451dba44748168f911c4a123c6bb8fc51bc22dcc0c4908f1bea3e5491f8e0723223eb483e825d22864e1c17e8f271bf63b749c380e71bb6421c7914dfb9bb21dac81480c31d7637c29b2cd591ab6030c9b2509b99063762843cc2d18563c4c6ac8d571d76388c7768665210e3efa9bacdaf0a064cac0758d291a2e4d1476e911d205a3e44712848f1aee3f146f08ae916e64dd477f8d7f26f237d437a86751306376484d90271c121b249a5825d219e450c81492db1bf648dc8c88e6124de31ec7cd87bb1e59426e8168d77268a36bc281932b0dea37644c1867501d63b7488e8f911c4a123c7e28de115d22dcc6bf908f1bea3e5491f8e072322426c6d78d291d763cb284dd0292286097483e934b1cc2426a6fdc9831aee3f146f08ae9219e2dcc6bc8fcb264e314c78292710cb637ec7238dcea5b737d491f8e072322314c7309270a137433c62992709e5b354c6ac8d5b01861c8c6f88f2d22354d169a28f23223a40b46d7850301d6426c7ca8e0918ea4b6a84dcdaf0a064cac07593451e4644748168f911c4a123c6bb8fc51bc2277c5748b731af24dd47e58d7f211e37d491f8e0723223eb483e825d2286426c6d78503265634a46958eab1a8a40b47c88e25091e35dc7e293751afe35e46ac8d5b1e4a1e9c6cd82fd0f0a22ac7958e911dd20cf49ab90289d233e846f08ae921a6435c6658ef71e123f0c8948e910fde474284dcdd9213636bc281932b1a5635dc8168fc51bc22ba46bc93751f9635fc6ac8d5b1aae030c3ef8ddd0f0a3cac88c911b1dd2272486b86031e09426e63c909b2051490e63a8e6124dd429e6858d5b1aae1e9c853509b867a214486b90930c06426a9abc0c322314d166d780eb223a35dc8168fc51bc22ba47c88e25091e4dd46d78d7f1af234ac6938d290a064cac9a290271c121b2496d934b04ba320c85591431bb21e3c2cb8f251e12377c9ab80e6a68b36bc281932b1a4e34ac88e8d77205a3f146f08ae91f2238942478d7926ea3f2c6bf908f1bea3c4c7ca923f1c0e46446158c2d268a3bdc9a5907d04ba450c92190d319ae0cf478290291bf63aec70a844717623efc6ec8dd71a963a9c12088c90d7249647a19124a4873bdc8168f911c4a123c6bc93751aee3f147e5878f0b2e37ec7848ddf1e0a3adc921860302ae37646cc8fc2a23b0e246d75345a1ae42ac3a393449b5f36bc88e8ed1199e464c79b8799091e34ac459878b22763b746788f9521224dbc89e8b310fca357c922904b1af23c1c9a18fd29abf357c12e86c9204d44ee88e878b1a3a333c8c98f371afe44ec96a8f952346) (q (ReplayFast.packedGroup 6 0x1e642478fa91f5e1b2492f8d5f17d633ac7dd90271f2a4bcc8db92db17fa2ffc75d848f1f523ebc36490271f2a4bcc9758f89191232345f49143216e42e47918c77071a3efc7528d410df249743c5841920fa46a4772895314aa377c7e8832115de46546e391d50ac248a497885d316624d3481490f31ec546a637c8d41091e3ea47d786c9204e3e549798ea524ba3ffc4c9841920ae20cc78f91851ee233a49758f89197a32246178c8d191642dc85c8f23169a3b1c8d48f2316e60c849a6934b1ec6391c3db912d1d0e43d28d4cdc7245234ec6ef8edf1f1614d457791a9235e46c48ea934d26963f049398e6324662aac93f8fbca5b70e2486252bf88b24b6c95f50f38f6e47127e0d1c11f822df449890f3238a43bc6988dcb24c134ee73f833121ea2df47ef8d2b1d253e2e8968e551cf23e2c6ce873b006a4922743ce7f1bbd4d2e79192bf24d23d8c76787b726963a1c87a5355932643d299fcfdf21ed349637c925c9a471e642478fa926be3eec6918d25209a35b492f8faf0d913d667d786c89adb35b45f98f58a6bf4b1c7ca90271f5e1b226afd193228642dc67590b91e461e642478fa917d63ebc364894d16a2497c8628d5f1a3a3eea6afcd450d9232e465e92eb204e3e247df91b70df2247c9c68e531d3e357c83e513b8da2342c51e913a9fb33f9c7ec525f9a3a3eec61790271f2a3c0a6afc5b11a8a247c68586d11be200647988c751abe3cec22c8e991ec546de68d8d191ada383262dc6f925a94dfe6b38f8a9ffb173c7fe901f25d13c0e7818f10a707032479253479dca3c7c8c29143216e123c9198fdf1346377c3298f9e9b8f4bdc8a390219aea3cda675cd731a3a3eea8c9cc3723254e3668585b10f764e346f852d59d3e4b528d0c1551ea14d165d49344a0233c748744fc99bc217e423d8fc51f9245246d68db319763f9a82dc5f920b533c66568cb31ca1464e8049192a5ab4b5496750afa4ba4b561c08d64a687366c8c451939a2e42a48c98f5b19de333c6b6904d26864b546778f5b2152333c6b68e0d123e413468e8d731f7642bc6778f5b2152333c6b68b51209942be79686f905723a0c7918c751a8a38b48548ccf262234347558d731c3e2ffc2d88f351be220a45ed80191e3e37ec798925d1ece3a3474c8eed03a600d47be906f1b563cdc8a490af1c5a35cc70f88fb160e389c678905f1e923e22857cec70a064d340bf91b318ea4d344b092091e6e45246d58e610c5233c486a8e271dca401296ac0eb1efd4d0e4a690c4a663120c9984d5f8df23a0c6858d450b621b446f88bdb0032089c7988f351e763d9c7458dfb03a6199401a8d7b1b5636c479b8f0522923c0491a8fe7101e2dcc7e9813724d54dbe7e68e22a12320ec13685f31db133c673089ff1f5a18a45b983a112c217e46f092091f8a435436c8133069e382c91a8ca71cf2414a89dc5b1126237c48f680189e6f35c48249144a32745048c990092152333c1c490c4a1473c0401690769c5329541988cf6a273367439d90baa283402497ed2fd1c09464e68b91931a2e45043c591389bf33dac1785193984e40246e74bf782b60b5c5fb534b8f6e4d2a8a0d13f2012450289cd139201242a47bf8f2318ee3d6c677931f23263aec5d0838d17fe2ff47968df90aa6373a6fcceab1cfa3a0c7528d410df23a447ff92391dee35cc7b883872236264c68688331bf610645d08c13199e387c8a28d1d1f7642a47918c771e923e2482f8161143237e47918f491f12417c50c8e7d1742304c63b885f16e60c8474a934d24d23df472387b721ea47147728e29208e40dc81d8b31196249ea6fcc5f91bf23aac73e8e831d4a350437c8e911ffe48e47b885151a1a20cc6fd84191a3a3d6c76e90a31b3a367c974915703ee0dd40e9901f238e19dc52a8b3325224a848a750a39dba33bc7418d410df23a4441984191e923e2482f8d0d1d5634ac7918a191e5637ec797918323121a4c1f387ef1db2056c8e291171d861edc77490a31efa05fc9a64df99d2a1f5c42b8b9f235646b48ea919525024d34934922f1efa391c73187b721ea47147728e2917261e4c823903b1bf241dc04a8cb11e4a40d28c9ce0d199e35b2950ce3b254148e66d08da7229d446e6cd911aa38b056c16b91c4a27340248548f5b0f1a1a6c5d0925522723c446158f491f1248e2667cf1125fb4bf491e4e159a82446654293578df2380a748ca851c05373e7aa905e9e5b3d247004dfb9b2a363c8c45387974244e2712cd9b07b63d4a80ec1cd20314d3672b92bea6970f846f34fd9a4763f629a2c37523894dd66568cb322d54cae0e68f04a5a3366c7a94c63a4d24b6e41c926a9adb4c447ac50c5a62233b26b9cf5525d54476763911ca48b49146b98d6d21893c4e654929ca5cf25f492c4e3f99524c229b2c78f1cde2ec48cc50239bbe450a7a5ce6d22c94bee30184472085446e0c386651ea5421630184892185355e65290c29ab7475c42b53339c8639048b251619bc245847844f259272214470d501b9a8e3e247298e631cae397c83b8f6320363efa6acccab22f94df6730926899a32c64548904ea05b2c64847ca9121154e3678d925ca10f0cf442880dd1c353f6e2fc823d134a3f6a725c5f9190649bc77e823d1fb54b767e583e90cc24b72703cc7b1cbe3bf2853ce6f26f14d767e581ad015a) (ReplayFast.packedGroup 6 0x641138f271e6248045a88fbf0df23cd479d8f671d1e199485f9294a6c735b47064e4f9be2419e00c8f271e623d9c0e990669fb34bdc8108cbf197a32e48a28d6f1b5a3f627b7d2fd07123dba824cd951b2202a2678cd951b2213127b7cf6f2281405e48f8d451a163a0c15c86f9058617747c9918910522a2c6f84f6fa5fa33bc7ad90f31ada38348048f6f123e35147558d0b202e35845a88f2ca02f4bf480480eb1efe398473585031a563b1c8798f6f1c5a35cc70f8cef1eb635b47068e3717d637848c99017192e33c482492991c9e320c63d93631fa5393e7358c191c6e45a46528fd316a24d8a80bd0171c3e451484e92fd232639845a88f2d245e0ae448f8d451a16393c64193190df20ae46a28d0b1c3e378479b8fd30f4e4d643328f66a6333d1c81a904f1b3e16c46f8935917b6089c79d931324023a3c85f92a2a02f417c7a48f889ac336446ca8e830df237ec2ee84c4a6c73cb47a3c6f90572247c6a28d0b0f4e3d1c79c935910523d9c177906e9c9f387c8a2922f057239ac48f8c191c6e2fac72793631ac2405c937817f2632426a727ce6b1a8a306471b8beb1bc21b649148e4f1f8e406477e909b194a32a47e98f471c154d8e7358c191c6e2fac77e874707d2475484d87650cb64d8a80bd23b20323afc77b890f0aba40d480b82411c2535867358c191c6e2fac6d58f3722923f9c6b08cab2653426c9374e4fa452393c9974f6f9fba464a6b0c3e90cc23f9a992cca50dea430a9accf3100324cf648f8df09c9f35c47d14f759ade3e8a61dd2392319371e0e18e99215d3fb67d68f5520bd41ce0ad9072a5fb4bf48a190b71a464bf48a190b719d642e48c98799091e3ea45f58faf0d92497c8628fed25ee4b246e39021236e253468686c9204e4bac6178f951f9e381473e8eab197e32246468c8b1876306471b90b7217245140cf838d1f7e1e2c7418ea50df2350483e8b4d1c0639ac640922910663dc47ff92db1546174c8c28f1f1bf60e1c4c98c57245e2ffc5fe8f7515de46548ee85611c9d3dd67c58ddf14aa34ea7f6d2fd228642dc68e8fbaa6ff4dfc5df4e4f994a42cc81a8ef72235416682c8918a6a70fa43309042a36b152455590d2a5fb34746778f5b21e635b482690091ae63eec5f590c525fa464c60c8e371c1a37847558e7d1a1a3aec1c68bff17fa3cb47418ea50df21e2c6a08e911efe20cc7ff92db1bf6264c91c8c571d8e49848238c811cd63d247c4905f1f821f5c42b8b9f23ba32a45898f99236940f628a90e7203e419e01a91509e532a8c70c53399ffe41d467a803523f549866a086f91d223dc428a8419106617cc8e280371ff934c66a0925ca01b313c6e7509b82fe0e849558c6ca5b720cc96d90a89d0f31dc50c90ef8aa649a2879d009199d4bf65f5900925fa3e444a690c4a15320cc7988fff1bf648e48ac50ffa1f243fc3728fde9f234024667509d9a2e42747c88fbb216e450c8048f491f1248f478890a921e643bc84e8f911f7642dc8a18e872012426c7968f491f1248f482f8fc916e6217c8c98cef1eb63c446b6904d18323834879900d1fba464a806cd410df21e2c8068f7f0832154c6408f931f82411c16b89c9162e3b3c3ec92691cae3df2877c38921893f060a685831c31426e84e8f911f7642dc8a190091e923e2491e90f31e2242a484d8f491f1242747c88fbb216e450c6778f5b247a3c446b6838d2099426e1c490c4a4673e846fb4e879a2e42747c88fbb216e450c8048f4919de3d6c7c4923d1e2235b482690a91d0e35146a090c5071a3cb2743d09d1f223eec85b914320123d247c4923d1a1a43cc73e8eab20be464c6778f5b1e2235b48268c191c6e38348548fc910be3a1c84e8f911f7642dc8a18cef1eb635b4826838d07124312743cf2d1d063a9454286f90f1640347bf88331e623ffc7358dfb2472463c6cf914d0712315c8628ec719024594652865b1bb238642c192c3208d4c0e65b9302a4ff00b4845505b8aa63a527e4cfc9196e416a879d09d1f223eec85b914321e636cc6d890091e923e2491e8e051f8a378468b829d216e450c6778f5b247a3c446b6904d1c5a383480490a920be343493f8f2d1a821be42e7894d218a247c2d88df1271a2f6c00c8e531d3e3a646ed8f7f1efa3ff44ff86291dca4352879d0f3213a3e447dd90b7228640247a48f89247a38147438d17213a3e447dd90b7228633bc7ad90091e923e2491e8f111ada383482690a920be3aac686923316e649fc7968e831a821be42e7894d218a247c2d8938d1be23a7c74c8bdb00323dfc7be8dfb1e6227fc1248f6726fa199484d4e87a13a3e447dd90b7228640247a48f891d0e36546c88d8f1a2e3f027c7cbdb1e3e20a48df90ff1f1e43e293fd0b7228633bc7ad8d6d16a24132919d04f19863f227e0d0b7228633bc7ad923d1e2235b470690091d5634347e090b7228633bc7ad8d6d16a241327e0cf2d1d06350437c85cf231220cc2ee895b18b6497443b8e9924c53a1e4078fc4a1e73f748c9503398ee413c4ef87e51afe43047af8ca3194212248194e599cb243ca9a5c6951ea53c9676e81870be63f4c7929028a05b32f465c902ca1e72afc85a51a9a3c602f26afcd9b0a3637da9bfceff20d541268a28c9120923f1c9bf5193a326450c85b8d231a3a357a96dcd9f2311357e8c99143216e)))) (q (q (ReplayFast.packedGroup 6 0x3dd66e58ff4a327355474f8d4318b63ffc74192391a1a20cc6fd8f710df2347469b8d9d25b646340fb8dc323254b266ea90c5259237544a690c4a593210c9874fd999de3d6c7ec5035a3661f5a912d22508613cb69268634a5a7493c073537fa3fe03f27bdc3750b9e4b540e98f7a9e4b1f5c8d6885f1bc217cc792833d2051464e0e9837522a54c467d493111f52464c6db8f111f524dfc5a88ba1149a22dc6f4913718564b4a988cfaf0d923f548c88dd5218a46446ea93111f523ebc3648f2ca65f32449974f2da04e3e5491f838d258936de61692e3a5c63c0a7accf491f5e41f28a2cf592289427667e922fa1da29e487351459f9e409c7ca52d39f9e3e547d792d2a327375445b90c499d7425c9158f839ace405290dccab2435411e8b28253216940762fc90a320ee36a480e525fa0ee39cc78090a30a12356273bce771ab1360633a8ae91dee36bc6bb90d71b023c029c7cc831dfa4e3c9374fbb9dca04cc7cf4c5d9cae3172885cfe52215348e485904e9b6b398c77e926f005a410a810cd17204236d46918fbb18661e642478fa91f5e1b2492f904725ca3e0c3cc848f1f5240846da8d231f764d7c7d78ceb0d9230cc92f9027236e402482392e525d60e347df878b20fa32047358ea517fa2ffc75d91432326306471b8db3217245149178db11e0e32fc6448c8d213a2d346db8fdd232536de8e186f91a8236dc74893391ee2264c1958a2f1e5a40d47e992c91f8e3dd41908fe71f1634ec6ef4f83871243127cccdb11b660c346fb89a9113e463295fce57257d3cb66198ca525da0f1c23b92ab23b9411e75d8d230f32123c7d490211b6a3eec9af8faf0d9230cc92f9027236e4bac6d88db3129a2d448628fbf1a12352c48f90469a47345c69151c39b36061c3328d4d19ea3dc41c3911b1b8a37da747cf491c013d567aa8e049a47348c85b914320123e445f58e8f218a34246778f5b1ada38348e18d45123e3aec8108d231b6236cc5a890471e59470e1c491409b9f09246e750478df2393a747d021216e450c6919193129a450485b9143201233bc7ad8f911ada38341c68f2d0f163dfc7528bfd17fe3aec60c8db11b663a3c42f8b731fba1be46a08e032672106417890471f2605347638c811c323af480692691cae3df43ec87b72206372458b4e8fa16e450c8048ea519de3d6c7c88d6d1c1a1e2c7bf8c811cfa306471b8beb1b6236cc7478fdd1a824ce44c991c31bc239ac75287d710ae2e7c8ef92ab23ba32ac5898d73198a36d47cc9172a387411c7e0905f1e923e22823d0b7228633bc7ad8d6d1c1a36c46d99261208d3a3e2a9905f1e923e226dbcaa303823f4c7ba50599a821be42f68c5b1d3e10647988f9317a62c5c6e292649fcf3b947f3905925e14d660d68fd2a6333ad492652fd92d23d4a914cecf24d13dd67ba8fc7245143ce738929ea043345c8104f559eaa48f2802c6f9200940868108d239a4642dc8a18cef1eb641348798d6c9fdb32a48b2534d98ea4d32810d02117d63fb43cc848f1f523ebc364925f25fa0e2486252fda3264bf43cc848f1f523ebc7f68ceb20124084364925f263234747528beb236e2a14741914319d642e460c8e3706421e642478fbb191a32247558e7d1a1a1e2c83e86f91a8239ac640925d10663dc47ff92db230a3c7c6fd8515132648e462b8f0722ca32941a48bfd1fce3ff469d81871bbe3f4c7e38f8aa6334c6436492eb204e0e347df53199a3a3eea810d0212326427497e8799091e3ea47d78fed19d64c646858beb0d92497c8db90b926b2352c15c8db70572352c7638d0b053a32e465e92e501d63c147558d2b0a0638b483e8e61123e1be42d88f351ac24e346f88e8f1d3220a45ed8019044e3e4c8dd91c31e6248049318f67202e2c5c33281d3006a34dc7c190bf1f464ba47e191c51e6e3b0c8a490d5015648d26dbcfbb1b6e36e448f86f91c9d382e76193449c9f16c472753598f32123c7d493590d924bac972902716a23efa9accd1d1f754c665f586c924be1e6424790c5263234747dd53199f522534972527fa102398c9378efd24fd4a566398e5f143249a27f3cc89191a3b9452a8fd11bbd48ee7b18f88a0433f748c94e278d463acc87b4feda16e450c7f69141071242dc8a18fed22823e445f590c52012343473e8eab19de3d6c7c88d6d1c1a34748c98c191c6e4bf45b9885f1d8e1e2c6958f7f1cd632041c68f2d1d062a147528d410df23a4441984191ffe4b6c8548dfb247234dc62b91650cb6386475e900d24d249b472b8ef71efa4a8c3db8eb5268a41ba802c19f1a82471420c8e909fdb42dc8a18f9117d64bf484e894d218a3fb407590b722863dfc73085b11f2240246a28cef1eb635b470686d11a12247c6f880191e622f6c78f8829238646ec7c98e2d1d5635cc70f829d1d8e34ac693850316a23cb437c8d611b8e3d9c931866503a600d458b8fa3231a3e0c8e28ec321aa3b9409990051c4d3fb685b91431f22402497e8beb129a43145b980eb1fda3dfa97ed2fd1a4642dc8a18cef1eb643cc7eccd6d20993dbe7658e5f26914bf697e838917d63dbc8a190b70f32123c7d48faf0d92497c8db92fd1fb2450c85b90b90d9203ac97290271a56140c2d890209fb334747dd5021997a32e497b9021197e3f648a2922f24763f9c6cf891f1a8a4bac68586d11be2) (q (ReplayFast.packedGroup 6 0x4bdc9d88f25091e3ea47d786c9204e3e5472f8c7b1aba4eac9da922b26064da29dbc2c71d5e3aa41ca8d82a54f4ec46f08d671f894ed688e81891bc24ef45d08e5f27764eac7b989611a3634648f58a4b1d8e381c725901921063f4a9d9d11d1bc24bdc9d88f25091e3ea46db8dd4a76337849dd93ab1b5a36cc82753ad9e062fca9dec1891bc24eec9de8c25275a06246f085f9275e4eac80c8db31aba4ec491593b31fa64ed495390a31f8a13ac9db52a7831237849d593ad275e17e478092f717da2fac72f8c7b18aa3dcc4b0921d030a39ac9358c5d14324a9c8ae8e31233a33348d053bd97d631ec62a81891ee64bdc5328e6b1e464a6460c91691956410c72f8c7b1ee625847638efca777309464893b9a1e2494e6ae92531f894ede5b68dc8a76706249d693af0bf237849d58f0123c23f6c9d9916ca7632fb45f58e5f18f6062497b921d26d20d1415e915ca76b062497b8bed17d648749da911d03124eb49d785f91bc24eac78090191b664ec47e293b3214613ac97b8f25091e3ea47d786c9204e3e5491f8f7312c20e347d691911e1e43141ba859b16da342478e53b5986e45729d9cca717da2fac72f8c5503124bdc8d053b1a3c245b29d5d3ab201d4ebe6d48dab2032403a9d6ce5f18f63dcc4b08ec71df94eae6ba8d711f894ea644f85cf1336353488d93a79e863d9a9d2ccb91aee378479253a39912323c2ec53a19a3a4e7e65c8cbd21154e7628d8ba923e14e6e7728a0719ee0cc47a653999baa2fcc63e83771cce38441c69386a67b1b4499e5397a3063cbc6c98948a1ff28bc19590fea65f322c64490d0a13342646b78d71272a4cbc6488dd725c23c928d1c33123454e566128d711ade359c7c3907b1e0e357271dcd431ade35c428d918f1b3206b48914dffa18a35b41c682751bfd4bfe5d4837523f9468663a8ed1234149865429260987f319c6308c3e9df73b447788efa9ef7266c6a48f7a9fcb3f9465c92fe9c273afc7788e12a3b3351c1ed91d8a6173204330930aa26f37a45d09136a57f31d495f52e79d4a352c97353879bd24e1a8dbcc33236d4ade65992b6a51f38ec94752b998464ae2953ccb3254d4ace65992b2a53732cc94d52ad98464ab2946cd132541364e6c98d071db138ae6588c8d1c55376684c8dd924593f1684c8fc524594e466ec86d89abb3f1436c501ba04e406a78ecd451e393b867628ee09be721ec6f95017a02e3c8a6b0cd411ac14e166a893849f4f020c7d34fa39d623e8a6afcd471abd4e366a5938c9f8330547e050878ed6421a842cc7921093e1676b8f84a0e3350462d511b9a9a446a853ca0d214d4de62239378a2233504888530799464c1a79dcd4b1e75317663a8c5c9cef142473b535da6ba203a96acd4925a94b3643d92cca58b41c496252d79da24b5a967cd49259d41c68388bf2a61f37549874f0f9baa46da6e4d11d0f26242c6d88db31b9234e46cb830d224a1a54525918d1f563c3a6e4d11d1d521e4c4858db11b6637b46e4906f1a8e3572787c677211137264858271040a449c6e490889bdb242c5ac8677224e3db4844506ba0d644fa6f3cd111a26379a7c1cff91f0641ea6b5cc251ad635c46f650f1984a35a46b78dec9f673fe436c8fb3202a3c246b78fc4a66f17e497b8ff0a1334104612d11d204130863329236a717398c0e68f56a6db0d140d1937ba0d64642838d191185641ae68b906a9ba3350474c8dd09f37398c9355237970648d27f6ce391fd942de0e090c0a6cf366c0c38f529c3f30446069164a6d73f2c485887b26d5431e65490c69be73abc6cc9226a3433dcc4b081851cd630fc8d0926a9a3b34746488df31f6640546b793671c3d3d2e68e8df31c3e40e47a58de09e4b347470f4fc79e4a3f1a96dcd1d25b542a668e90a89f6b347461783451f6941e668e87991f6a41e4915507b9a3a41ea7e9cfd31f8d4bde97b8fc6a26f42dc89b506ba0d648da77fceff1f3536ee68e8dbaa2ab34748aa51599a3a45628abcd1d22ad472668e91c8a31f34748c74ff99a3a37ca807d00f1f8d4c0e1a28f02a6b33f1c6f09359209d4d769ae81ad015a4c0a7f9ccb719764b7a831c9ff1e05388660f8c2322d538fe5eb8e3ea49b1cec92652519d72494297ecd9b25f941564199258a6e725a4915534f99464d3a9c0c2cf24c9431e738837708564a7272ccc731cb13cb679690da9abb3ac46cb92269ba7248c38590889e7f10ac71985971cf240da6dccf1b1be13c76368891f21ce3c746f852359d4a49629c4ce33002a39cc5039388a2933a9c83a4f378e0612248284d839c1e360c86d4fc385ba3c527d1c6091d52436a921c1a3248542fe6a282b90df23d9a986cca11ce24c3292acc7306ee3962800ceb11096494441890daa4cf350c93351e9a3d24004749cfdf1d2543166ea90c49f2f3c447ac8f892479387e6f98fc50db133b6615923d1e2203ac676504ba45635c480a50b999de3d6c7068d6d2012333a922cc91248a33ac8104fc788f63f1c6b790b92096408491690409f8f42e482590211f8e410285bcbbf20d73bfc83550b9a17242dc8a18e1f1ae73e5c6b94bf397e22fb45d08bf324a934ee6ce8d691a1a346c8c18f2f107609b43908ed89f1734dc6a18c5b1e622f4c74f8e831a1a34746aa92db2326499a7f3cd551a863a0c6868dfb1e5e460c68d8d2b2121) (ReplayFast.packedGroup 6 0x48fc03c8f6d184a06246f093bb27564684662904f243a3f6c7e98d992762357453292f726a648ac77b85f91ee625849c590771d5e18d41a092a29edb436c1ca91911eda140c8624f6d9b3236ac7028f6d247a0d0474a8fbf227a3b746a6934aa43b31d48d081451ee62584763926ca34306246f093bb25ee3dcc4b08a652086468490e8ccb186e497c7639246a43b468463a81891bc24eec97b8a6520864eac7b98961243a30dc92f8a19187a45e47638c25223a06246da8c651bc24eec9d590191ee6258497b8a65234230dc92f93bd1c624ec4792848f1f523ebc364902725363e5491f8d5d248e4d4c9159109223a30940c493b11bc2357453293bb25ee497c7b989612342491c9a9922b18ea28649348db5275640649de8e311e4a123c7d48faf0d92409c6d88f6d072a3f1488e8c651216378497b93b11e4a123c7d48faf0d924eec9d585f90cee2d6484488310c6a3ffc7b58c411a72449446b901b247a339c788930317414426884911d184a06249d88de11aba29949dd92f71ee625848d0924726a648ac63a8a1924d236d463293ab2032242c792848f1f523ebc36480790bf20e54822830d1f8a19dc84488311ffe3dac80d9125247a3b7446b8f111d2a4312884d1911c0a48f47878fbf1a9a33d47b88387210545e67e98fdb194645e27d1cf1121894c0e60990c49edb44747ca923f23223814962923d18263c3c7df8f47218931969d88de109d63f1291dd23b247931066a39122987b391c663926a9b6b468463a81891bc24eec97b8a6520864eac7b989610bf247840c28e6b203a41dc62e8e631cde36d4956926b188a497c61e8c41233a31948be525fa23a06246f092f727623c942478fa91f5e1b248138f95276629949d691b2a343309471881891bc24eec97b8a6520864eac9d793b11e4a123c6ae93b31ee617e48f08e6b1e464a6465591a12286497c61281891bc24eec97b8a65276235747b6930326a6166c9155303831237849dd92f714ca410c79191a122863db49d88f25091e478473b86a31bbd497e80e907724be398c7378ddf260635649158ee7120a028c7d191090bce4a7c8b65109984a06246f092f727623c9424791431bbe35749158fa30906487453480672212299c1988ee30ede47a48718a4b1dda39347c38d9d1d7242ec39b81571fed393677681891bc24eec9d58f731c7228dc8b48fd318de366c6688f529f47120c0c48de127624eec9d5921d14d247847b991011f8a45b47768a371c723f4c8b481870662366c6688c6f1ea6292c6ed91e90af643927b6d11d031237849de8e3127764bdc9d88f25091e3ea47d786c9204e4a6c53290431e4632ac7ca923f27664eac8f08ed11eda3c448c8923d1f7e35047d18fd31fb6393405193ad187d3db688e81891bc24bdc79193b11e4a123c7d48faf0d92409c7b68c1926e53db60c48de127764bdc53290431e4632ac7b993b3253206147358f6d18de3d4471b93729edb44740c48de1277a38c494d93bb275640646d893b11eda39347e98d9b121609041869123070e1a545258f711f56444486d8eb1231930fe61f8e4722f9393661291a1228606246f093bb25ee29948218f2319563dcc9d99299275640649d88d5d1e4a123c8f081851cd6320c7ed8f511cee393471c8ddf26063e1c9158bb506a240027b6c1891bc24eec97b8a6520863c8c6558f7327664a6471893bd030a39ac7df923d1c0a3e8c7e98c831ea238dc9b9cba11e1d3e8e6128f23031237849dd92f714ca410c9d59019276235746cd890b061a3e8c7c38e751f8a4c0c9b993b49f4718247d18f6d22454a6e7548ea718473814971cfbf2479468688e81891bc24eec97b8a6520863c8c6558f7327664a647188e6b2012333c7aa8fd91c6e30648b48c8107124312718cc25031237849dd92f714ca410c9d88d5d1c62468473a92a71f0d468661b911d03124ecc6f092f727623c942478fa91ee6258490e91a11f5a4b8a8d0cc25223a06246f08f7312c239849dd93ab1c963f4c97b8a65208640649d88d5d27663c9424781851cd63c8c981922b234249a49388c5f203a308c8d9929b1c5e38b45d090b92286377c4259368a53706146118969031237846cd93b1243a467494d862923a644740c48de125ee4ec4792848f243a1c14772884b21aa38bc7168ddf1742450c85c51d3a76a3f12718d11d03124ecc6f092f727623c942478fa9243a27fc58692e3a2ba4b8c5f94c23983e308c8ce53ad98564eb28d0ce6b030a39848d08e3103124ecc6f093bb25ee474c8f08a6522da38e48ce8c1f2366312c629824917ea30940c493b11bc235749dd92f714ca410c791930324563dcc4b08e612756392c7e99019236240742cd81891bc225a46cd93b1276a3f128d8d11d184a06246f093bb17d22e8485c914314ca3dcc4b08e612756392c7e993b11aba4bdc8218f23260648ac80c8f25091e487453491b1235e469c2fc91e11cee38ac6ef8ccd223a3b946f093bb17d22e8485c914325ee4ec479293ab0bf233444b4865326d241dc11b8f4f04d2447c85886b4999b3024241912f26d241dc93b90c897eb1bf45fa51a183124ecc97b921d14ca308c94d8249236538c671b8e2d23394c0e65581891bc24eec9d591e126b61e3c8be536992d2366c9d88de11f8a4ed62758deca77b4ef45d08f0f223a30940c48de12776))) (q (ReplayFast.packedGroup 6 0x3e2482f8ccf1b6a123c6869143199a2e8479193b11aba4eac9d992f70bf23f147c38d7106ea2ea49e78ccd199e2e848828ccd17422fb45fa5105a18a0e245a88f54a79f3a3c6a08c3f0b9e3d9c7b88f31279a431463b8c13279e3d545a6922b220a4f4474a87d710ae46ac8eb92811f8e40f48f787931fa641dc65092fb277e43029e8cde11dba1f948f78fd2a79f33345d08ccf129a43129e6d11d199a173c6a093b1123e393a990cd41150a4c8278dcf1b217d4f2e2e78f669df7051477d523ba23a36d42478fa91f5e1b247308e572476381298ccd9f0e764c626f9c1871b360c346fb4c179e4631d47358ccd174205540e490511c6e2fb49d992f70ea22c3c8d98c171ea1348e6f093bb1a464eaa981d3032201372688e8c651bc24eec6da848f1f523ebc36490272756381494d87931b9237cc8274ffb8b363fea9e4c1871bc24ec47b58d5f1f894f1e6f093bb275617e47d893c520ee31947e984891942180c82853c581562ac473891009ebb3a147ae53c39bc24eec9d5875b0dc2413a926cd9d1d6249329e0d3b11bc22ad47e250619a860c34933906122453d764118f5d1a27343c689918aa3e73dc48a951f9a3f247cc136883b0e42364a8e9c1871abd333688e8db5091e3ea47d786c9204e33349a591d31066346c68c91869d73367475c9248a77f28dc7d84ccda23a36d42478fa91f5e1b248138f95182238c45fa911d1b6a123c7d48faf0d92409c7ca923f227e346c68c8e0d26fa0e24960529fa3ca4a7a8d7c57d1f6146c61138fa10b6237849d88d5f1f892fd688e8db5091e3ea47d786c9204e3e5491f913f27660e3413a93869c6344746da848f1f523ebc36490271f2a48fc89f93b3149a38c2629cbff270d3bee6508efaa3a730fc6a091d3154a3aec7b351d39bc24ec47e2524fa23a493a9b4d23d20033c447874c3fa76237847fbc1d31f8942ee1778fc49c9b30949d88de11aba4eec9d58ef726b640747ed922b1fa6351c6cd896918ca3d4a8f4d2c11c194ab61a29246a33b4ab48ce4ee3a552216a8b6cde127764eac2fc8eed18ca41dc88093039ce23ec2884d0c119423ec28f7ca4b276237846af8fc4a49f346c68c91cea52f31747b14d2390f6348a9accef11bc24eec9d580ad26b1441648090069b6b4ec46da4d1f86ee35aa690d11d1a42347c7bc90571b4e368c1ec83e108ce441292fcd711aea37627c1d2531f054ee69dc8c24a4a730948788f0724a53ec661290f11bc24a9c6ae8f86997f447465f8c91204e3e0c7d84e3196a24e1a6dacde125ee3c92665d23d1e2238144a690c4a6973efc91e8f111e1d4b1691f92c4a6fb46447874c119856306a7d8cfb10d91403e40793bb201d4c069808c249d833c1c9de907aa66b4cd46124bf1a23a3eba783c80f197232f47838dab1b62422a9dec80f202a3fe47838dab1b624e82635cfd327223c1c7fc521da23a40246678fd8a66f32ec66291dd9bc2413c9d54cb5a4da44746718565196a3c8c73591dd16e60e846f093b3266e48847e9848f194a430c7d48a031f5e426c3648e37204e3e548b451dd99c619bc2b28e6b1c0e3bf472191dd186e44744ef8cbd1e4648747918c6b1832280c8618fd322d23e5481393bd0d91487690e8ca520a2459470f8eed2562456c5f68bf11d822e8403d916922963e5477f8fe11ba2429290ecc25197a3c8c7e98e4b272248746ec86c91ace409c7c38f951fda45a460892b117da456a8eed11d1c8632d465e8f231bc24ecc99b8fd3091e32947d48faf0d92409c7ca8c37275a30d48ae915b0dae4af48618a0323b940ae5f68beb197a0d1415e915a99b33f4c7259390a6a7447441984192312415c6828de7230d306e7818f0e9edb3c8c4828bcf21654ef690e8e4b997632d46d68d751e11487688e8cbd27223fe42478fa91f5d45a65d08f031e1d4a6694c9168a34339ac0c481851ee637844b093bb27564ecc8d0921d1e464a647638e4b223a309476381891bc24eec9d591a1198a413c6cf92f727623c942478fa91f5e1b2481393bd1aba3dcc4b08a651eda306c77b9353203a33649158eaf0a9a40ac4b492a326fa1a549a54c1b831237849dd93ab0bf2306c6128f6d1d8e487479191a103124ec46f08d5d1ee62584665922b1b6a394c718911d031237849dd93ab198a413c43d8eaf1b3e36ac9d88c6f24be12f436a92cd252e1a5431a924f224643746c391eea4bf31bc0c48de127764eac662904f10f63abc7b989191ea637cc34a8ee525463b9c9938c3724bd38c69368565186e497a6dad1a11d8e3dcc4b092710aca30dc92f4c1ba0ee3b1c8d08f7312c2398c9388565186e497a725cfd319063f6c6528e4b24da390c2b28f511836497a8bcd027070e1a547b88ce71f123efc61ecdd11ec5332e88e81891bc24eec9d591a1198a413c43d8f6d1d8e367c97b93b11e4a123c7d48faf0d92409c9de8f7312c215348158969259a398434a926f269731bc7a94f6d9d8e06246f093bb275646847b989610bf2319480e90771cc649c42b28c3724bd40ae94d8eaf1b3e0b1c2a6913d1066266431a90dd21b60e544c48e05247a3efc8888dd1205548767638c25223a06246f093bd0bf24eec9d591a11ee625849c5907725ee4ec4792848f1f523ebc3649027186e497c7d6929b1f2a48747ed8fd318ca3574532935324563bdc662904f1d5e) (q (ReplayFast.packedGroup 6 0x44749538f91218a40247a48f89247a382c74791a7199a2e845f68e309c1730946f093b11aba382c88e92a7199a0e248a082b91bc24eec685891f1a8a4eac2fc8f3b015641dc9898f31003216c46f84f3ba23a4a9c7bf8de127764eac9ad8d1720123d247c4905f1e4633341c491411f5a478c05e8961241227fc73082b91a16247c6a290d50c5231347be90d71d323b746dc8f3a9c17140c9154cd1a51a462a953d11d1b6a123c7d48faf22864a9c83e8cd1223a3c8c63a8db5091e3ea48a18d17199a37849dd93ab27664ec42fc935b1c1648f48a28345248e05fc1d091ab235a48849409087223a30946f093bb27564d6c7918db5091e3ea468b8e0b228a0d149238961243248f46869143199a3ebc36493b11aba17e40c38d9b23f233345d08de1277636d424793ab0bf212e45838f011bbe38cc5ff9194a3f347e46da848f1b36061c6a38d0d228633345d093b11bc235749dd93ab1986413c18691ef184a366c0c38d471c664654769822310763e1c45589a9246547be6ef8331107622ac7d08df3113e3f128fccf0123f2377c8f7911d1b36351c6f093bb27564d6c6da848f1f523ebc36485f905fa22ac7b88fa1203631949d88de1140e45b46af8fc498cb41dc6328d231ea547be41d873b1f8a3e1c1ba889f1cf2357c8f7939d0d2a3cc477992cd203640d483b50879fa6421c814815b2086330c651904f279e466c1d08ca31e4631d47358ccd174238dc1b78bfb18d9466e82893bf20ee3f1433b919aa08737849dd93ab26b63c8c1a29247074248848f1817f143231d497b90430e8e12248c08ef31f323bb48288ca11f613e66666815b276237848cd8fc499a330949d88de11aba48ac6689065184a37849d88d5d245633449698fd31dda3c8c63a8c3727764eac2fc9077203a398c7cc8d671f0e328477d93af182e17e46f093bb275641dc738901d074216b47f292f920a6465c4ec927c982f49ac50c8c169f3337849d88fc4a0cb1c2c7e252d3a762378444f8fc499a3309453388fb1cd634346668ba11c6e3c8c6da848f276237846ae93bb275617e46688a6711f63c8c63a8d0d1a2e30dc6668ba11bc24eec9d593b10bf24b4c832923d20be3c4450c8f991bc230dc68688fb20ca48f47888d1720be4eec9d58fdb14ce3c8c63a8ccd1b6a123c9d885f91dde1224428901920523f1482282d702b629145d49117037e0b6c7998f2723e21ad499e8b331b8619dc88f90c5169a41dc772855324764efc7f2926e9f333e6483b859b169a38144a690c51e3a0dd47e24cd19fa6351c6cd8cd1279247bc7a987e70d2a09c48c18f2f1e5620ec349873b0662364c7e28f871bbe0b5c0ad8723273a38cc73c91171b9611c48279019227a41dc9458e6327163b340bf919d0b59419688e8a6725a637849dd93ab1fb633347918db5091e3ea47d786c9276217e47c49065223a3e246f093bb27563f6c7918c751cd633345d08e3717da36d42478fa91f5e1b248138f9527664bdc0aa814508b2286480c8f6323663c0c60b8db107c2459c8d78c131f7e4f348625065a0ca3bbc2448851203240a47e282d702b629145d4911705b63ccc8f886b51666370c33b911f1ec641dc7728c5d277e3f92832d11d1bc24eec9d58fdb1e4631d46da848f1f523ebc36490270bf23e6483b9065199a4c5c7b891d4a0cb3efc72f91af20c94b4e61293b11bc235749dd93ab0bf231c46518ca11e024b4c7c351d58a2a299c9d88de10b36407c7e24f999bc24eec9d58fdb1cc64efc832d26b20ca41429e7d11d1e4631d48d08db5091e3ea47d786c9204e3bb461f90511f7e0b9472f90b4a5a71cec75a92d31075466e88e8c25199a37849dd8db5091e3ea47d786c9204e4ec46ae93ab0bf2359c5d486251f0e454c6508f7120a246bc9df8fbf262e41da81aca07219147e66868e8106623adc8fc90fe9c1734348a18c37199a3c44705911d186e40d468b8ccd17423c8c6f08db5091e3ea47d786c9204e304c2e9838d233633344a68ba0a337466c6a08d471f7e3f4c9e7905ea337174c6668ba1071a304c61b90351e4637849dd93ab276217e4702919b1d2a3b743f28fd31b9241dc7cc8ba91f893e666668db5091e2cc4814815b05ae37843f28fd31b36067c9d88f991bc24eec9d5935b1e46174c92391d502c2286466685490fe2458c7f28ec31dda47b49e84f999e9e2e4c7d38fc4a33744742e98ccd17420e346098c37206a37849dd93ab26b63c8c63a8d1717da36d42478fa91f5e1b2481393b325ee417c8cd8fbf0b5a1be461f8e9124da3cc455793d11c31382e8628d450b624cf48d380191bb620a47958db5091e16c466686d1123e37849dd93ab26b63c8c63a914317422fb49d993b125ee38b473081a3248605fc1d0896123aa46ac8d691b32442482490c92811432382c88e82271f422f6c2d88d451e4637849dd93ab1b3646c47cc8eed278e4062705cfd3210e40a40ad8e0b228636d42478f23276646ac94091ad210e40a46f093bb27564bdc77693c72032410c4e48ca3222e414477489430c0244148b14e0ba1ce3b9486a8e0b1f8944164e78f4ea79f1f9474a4fe592c2486473191011ce23ec28d3cf111c0a0e2486251958b5a46540bf91a712a23f9281acde127764eac9ad8ccd17422fb479193b325ee215c81a91d525594a9e9538c25223a378468b93bb1e92) (ReplayFast.packedGroup 6 0x43c44198fff1062436c89382c7231d4f3e55a8bb5266944b66488fb1064232c465680150b2e44b28cdd2bf1ec535b66778f5b2012333c6b68e0d23363dfc7ec8e3719223ec473593751cc23d5472b8f7d0f6e397c7478a85279e1e4c6a091191ffe264c73e90f4a337466c8048f491f1248f46678fd91c0a03ac4a690c4a117325c8078cbb196e1d6c370908aa33740247a48f8920954f3e6488fb11ca63a8c9ba8e6b1efd410e30484eb2669348e64890f11bb24e446b38f86a2db31c46cd916519063f4a632d23916e63eb2919d0151ff147be6828d01231146564d48f529aeb35d46b891f99f062fbe9de8fc49c2f385c7198e2f2645341e6838d0317dd421e5f4923d1e224dca7d1d23d0a063e8a940cff91fe240e4782507b8e161fdc760933527563f146d68db327424e7c83d4c5ba04e48e40c48f891f7e39647b1534da4722dcc9a650ef9cae092487752098f163dfa8d8cd0d247a3c4478787a7123e46c475d8df09ab3159493851b1a5a646c27b0cfff001e49928bbce0b0f1e32ac7368e2d1c6e4eb49d992f722f645dc7b08d592412316c86a8c370c52456a8a2ce6f1c1632ac9d6878f176202ac8bb8c5b215536e69d88de1217536660478eb89f0b450c6ef8b6d1f094d9665593649e333a7c9338f1922213f266cc8fc89e7702ac864531f9ed64a4a76cc3751e394f1673493c51f6142465b68f6b1f9a31046c490e6a53f422433b8fc49f7738e46528c7921823eec22089c7253d468e7e691a2a32739bc8cc5291a062454a7ddcc79194a0dbc8284edf9b6a123c7d480eb1eb23e2491e91a698773ee48875127a1b6370c87e51e79b6a123c7d48ced0d92409c7ca923f2322479a9d6cdb5091e3ea467686c9204e3e549d65125a24a34e48934f8b9b6a123c7d48ced0d92409c7ca923f26f946868d08e5f235e3842827cde127764eac1a882c7209d479e28190c49ab3356495b91e69fcf3a9c88850219d46499a99fd1851e3e4cfa7e4cf71070e48b279bcc791e6d48b61778d4d0a36448a9b4cdb5091e3ea47ac936899a7440466990caa6071c0c98152a19ce210ac9544c5ba7664bdc0968c5aa4733f747054c5b813e46ca964c8311ffe4ec46f091491f8941969d88de120c9412e7628fee984b412c6125067a23a419a727d11d1c9d36de88e8db6a173447485c4ceb99d630927cbd11d1f2d3d6688e8f58a62344749884f47a23a3d1a7c8d11d1f214ce688e9338a6bf44749af503da23a40f28a0d11d228148c688e9230a16344748585097a12e30928e7d11d239d47ae88e91ea9ef344747bc522ba4563092676d11d1f5d454688e9150a0df4474837518da23a46328fdd11d23f535ee88e8d7aa29744748a54f879f0e309273dd11d1cf538c688e9186a01344748044f7fa23a3dfa884ce7f24a2023c51790f8a5c730645ff8f511c924aea9b4cf8926d134be6cf92a29c9b3d24953cf89200d382e70580eb254d333648f86d11c25382e705878b254d382e88e8e0b199a33a46da848f1f523ebc36490271f2a48fc7268e0b199a2d445d04e4da32237fa705d11d254e382c6da848f1f523a7c7268c391f5e1b248138fbf200d382e88e8e0b001e3ffc7268c39254e350c6668db5091e3ea47d786c9204e3aec6928fbf200d382e612911d276237846ae8e0b24564a9c72681b91872350c9dd8db5091e3ea47d786c9204e4eac2fc816d24ca34bc77b935927863f4c83b93bf25c63c8c63c8ccd17422fb49d992f70fca44243a88c3723654b8e8628f111d764b8c9538ccd09a637849d886f9259e10649a28fc49c174a9c72681b91a8641a40078fff1c1633342c99071223a36d46668ba1091e3ea47d786c9204e3efc91e8f111c0a25348624e0ba54e1a5c726d11d254e36d42478fa91f5e1b248138e4d254e350c6668e9f0df2382c7ff8ebb24b9382e88e8c251b6a123c7d492a7199a2e847918de127763ebc36490271f2a48fc9d88d5d275617e4075878b1c1648ac718911d199a36d42478fa919da402495380eb17423ebc36490271f2a4b247888f03247a3e2468c8d1b1f523ebc3648fd5227e350c7168bed129a42847068c5b106648e47668e5b0c524a849168ec71a86316c7b885151aaa3a0c68688331bf63ffc74f8fc9053a43547729021192a3f9c6938f8a9fcf3f9c53c901f1a4e30ea810cd4318b63cc45e988331e3e461474f8e831a1a34646aa8f2320423b7c6938f8a9dbf46247f385fb0e760cc48348edf1a563eec84b522d9a86316c7988bd31ffe3dc441986f91d3e3a0c6868d551e464084820922d1a4e3e2a916d1891fce1fbc2fd873b06624994693918b245a36f4948837503a6126c8a952399a86316c7988bd3083247047958d551d0634344198dfb1e5e460c7ff85cf0df23a7c68d8f231ec63d9483492651a4e34ac91c9193231242443f783e714f21cec349918d1db20dd40e99345222e471c51e8f749c634bbc8c890c518ee304c4808e311dee4d649e18fd320ee1f949df931f1d2938c6666800f1a1a1be49538e9f1d06350c6aa8f2324ce499469385fb25b63aec92e4e4d9f7e48f47888fef254e03ac964531f9ab64422705c8b3254d33b69538ccd17423d247c4905f19da25347f792a7a23a33345d08f231bc24eec9d592a720123dfc63a8e0b263e0e3480e8e8f27824c5c7b883871c99382e6668ba117fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cc46578cb11fb23d3c6ef8e3325ce45a27ecd0bd228640246678bfd1fb1408e8118e2d1c5e2e846ef91432171408e65f8f9519223e0c24792c51eaa38cc8119008a26342f48988bfd174144c60bb90bd183e32fc7ca92971c5a306c89890b8a17b345c85e8ba121da353c6b68ea71df535b66a78fe5217a2e8471b8c911f06123c7d48d6d262e46047cb8f2d21c14c5e6b68d4f1fca42f48768e05247a4c5c7ae4f2d974233d46a58f61929a43126b6d0ed217a353c6b68fff20ea054486c891f21c21be49c650e19a9e43b485e8efb174141d664b8c9121e20d4416391549adb35b487690bd1742353c77d8fe5192e403c65d8cb71d5e3ac478093351e0a266c83a8677217a3dc41ba90e09adb3f9464b8c9121e235b44198fff1bd620c48aa90dd0cee493499a4d6da1da42f45d08d4f1df63f946b6914319223e0c2478f6119ea452469c93350e763cb42cd86a3182d3d866a78fe5217a2e848768c911f06123c7d48f23262e3d7491e905f1c0a31947ac8b511c0143860fb91529df738dc6488f83091e3ea47ae923d1c0a46047ac8b511c0137ae25c8d2e9a9f3aac85e8ea32116353c74193cf1a9237ac4198fff001e20c49328d271df6003c8458c97192243c4757902122a93bee86e914f0b9233426a7cd4f217a2e848768cbf1f2a48fc5a8838d232203ac8624d4fa1da32fc7df923d1c0a3c4485e8ba1129a03ac8624deb9d464f3c6a48cf4a17b492c8769297217a37ac71b91811a9e3a747f2907f21163bec9c050bd9bd638dc8c08c911f06123c7d48ced0d9232fc7ca8fb10f5232cc6578f891eb23d8c751908b1cb6306c31490bd21c23aec5a88ecf1d924d2c6988d491ec1492e91e8f111e1d4a5e65f8f95247e4be68c88f0ea4931d2c69753819a864e0277dce9d17a640c47d58efaa30332447d88e6b1cc24dd283fcc911f06123c7d48f971e1d353e6f58d6d228632447c1848f1f620c846588cad1dca1a8c6ef8bff207537ae7638cbf1f2a304491f913f183630b49c390871f1232447c1848f1f5233b436490ed258a37ac7b18d4f248a41fc7308e651eb24d2c8458d49279e3a7475d92590b36414a83fcc97197e3e54608923f227e306c6169387210e3e246488f83091e3ea467686c921da4b146f58f631d3a353c9228fb1053a43c483f8ee5149a4d2c9e791809bd707e46488fb10f5232cc6578e5b180f301c870533b859e4cea6a7ccbf1f2a45a46488f83091e35b48a190ed197e3e549628d4f0266377c6f58c11247e44fc6169387210e49247518ea71eb949267c48eb31fca32447c1848f1f5233b43648fb10f5232cc65792491fca422c86d90b1106149267ae8f5922663d8c75d8331249237426a7cdeb21da32fc7ca92c5182248fc89f8c911f06123c7d48ced0d923ec414e8c1b185a04b49c3907f210e394c7308e651cb63e247df8fe51d76210c7ac8f631a9e422c92c90539ffe3dc48294deba1da32fc7ca92c5182235b48b491319dca450c65f8f95247e44fc6488f831f621cc46578cb1185a4e1c0fc87c9181244c47a750ed8f263aec8768f231bd63aa478792f9071243145d08c1319223e0c2478d6d1cfa34648a18fb10e62217c6578cb1169a43d46758ec71a561e2c76187b719f62df47a7929719223ec41908cb1195a2aac5ff903aa52f377c759933f106634c47ae90071bfe3a542a48e011f7a075c94b52e7985a15249c384291f794be675d8fe521da37ac78789931ffe4c5c7e68c911f06123c6b68f231742450c7d8885f169a33ac763878b07123d74862900718263a5476e8b3121ce056c81450ed9ada37ac7878ba11d7639f4754914319223e0c24790ed1fca4be2876d0f51a562d3467e8b7d19d644b46ef8eb3267e0e647f2833121d94be61eb91ff036a264c6b68deb1e1e2e8473e8ea9228632447c1848f169a33ac8968ddf1d662c1c928933f25f243f26f5cd191a3632fc7ca923f227e32447c1848f1f523ec442f8f111b6e3c0c91e8c2b1bd63c4491e8f89197e3e547818ea919223e0c2478fa919da1b247d88b731c6e3b1c3c58f971eba39ac9e793751cae3d8c9738f11247a32447c1848f0f163d745a68ceb1ada450c8968ddf24964422973cf231ba2491c7ff8f711dee414a6f5cba11df2413471888331bd61e2c7cb8f5d279e4b9c960825f182a154c6408e191546465a6f5cf891d5237ac3c58f5ca32f2d349224deb9e4632447c1848f1f5233b43648fb10f5232bc9e78d411ba235947b18ec9123a00346f5505390623bea7aeccbf19223e0c2478fa91f123efc7ae8f58a5f315ac99a4fe58fee1c2c99a4c1799d644b46ef4f5d98aa32447d88e6b1cbe4dd2744cdff04ea0e346f44f779a86422c6aa82cf24ca2f4c8188f771f563bec7448d83266a36747ae4e899d123ac442e93351b0a3c5277dcc97192243c486d90891d5e053c8ab529799223e0c2478fa919da1b247d88b73252e3d62925cfff106220cc9e78e831d52325c64890f11d6639fc86d90fd224e463c7568dc119a20d9499f51099d664f3c7548c97192243c488893351b3a49440479109249620c43a5912723913e6660a89011e51492664b8c9121e220cc7ff8f711062145486d90fd224e43b46c5918f266a36fc92451198cee0d448445181a30220cc7ff911910623abc758918f266a0d446e95181a79e374288ccc971922) (ReplayFast.packedGroup 6 0x4014814508b99223e0c2478fa9210e3e5c7ac937319da41f48458cbb1d8a32448458f83091e3ea48438f591f1248f47cb9373234e0e346584cbb9eaa410c5a88e0099633804821c1d3006a4cd2845cc911f06123c7d48ced210e41f48458f552086348c7cb93731f623dfc8a18321196232b465d8ee514aa377c5ff903a9977061c843907f19223e0c2478fa91eb239f46748f97217a32ec0cf8c9121e2325c752923726723dc44c9903d19fa43d265dce01071237fa845cc911f06123c7d490871eb23e5c9b9908b1d96410c6918c911f06123c7d48cbb196e325c80790871eb23e247cb93731f62401c83f8ced20fa42f47f28ff308360a746578cad1dae3e8c86590c922623bdc4a69217218a2a54294910d1b2e04b41c390d51ee218a46e38f7ca2633bb40e8508b96a23802821cc911f06123c7d48c97201e421c7d88ced20fa3f947f9841b195e32b48218c91192e403c8438fe51fe632bc7d8841b195a41fc84590cb21c626145a69244a0873d547d190cb07d643227d1cc97201e3f947f980ab248a32447c1848f1f52421c7ac8f891f2e4dcc4a68fa2a11739f48438f7f228632447c1848f1f52325c8078f59217a3f947f98fb1083643c46578cad01a60fac70090c9150a3a947729339132643d45a68b7d19d61fc47a75087992e403c7f28ff3197e3e546488fb116e6398c843908b210e3c4491e8c97201e3f947f98e631cd642f465d8cb7197e3e5491f8c911f62410c922913118be31ec9ba8fbf200232cc4b491911d4a4f3c6cb9083211d44c68438f11247a325c8078fe51fe6398c8989001180e3d7460f8bfd1fb144c685e90872086491464b900f1fca3fcc7318e6b197e3e5491f8c911f622dcc89890bd210e410c9228ccf2012325c8078fe51fe6398c6488f83091e3ec45b9895316da38d4763926f1dee365c34a8a4b180a376c5d0819f21ce38cc1ba8f85266944c68c8913119664dd471b8ba1180a1a54899926f1dee2db46cb5131a10e3c4491e8cbf1f7e3d7460f8e2d149a3f62845cd23026e320c6228f02a26732fc7ca906299673c4491e8f8919223e0c2478fa919da1b2465f8f951f621ea46598caf1c5a2e847818c05226620cc61e53cf870e1a547b88cf5180938d68438f11247a325c8078fe51fe6398c73590bd19223ec49ba8f5d1c6e48dc5d08c051065410e667900922863c4491e8c97201e3f947f98e63197e3e5491f8c911f06123c7d8841b16e632bc656855d21c643247768ee50156281c8c88ddf208631ec7df92371706061c1988c46a08731147814c479ee214548755087a10e2e847874c07997e32447d881891dda40047088fbe9b2f3d4c8928d970a364cd2843ce6b192e403c7f28ff31cc632447d88e3717fa4dd2800c2ef07de4cd285ed0bd200242f464b900f1fca3fcc7318c6f197e3e546488fb116e63c0c62281371a8e348a800cbf31a82325c8078fe51fe6398c6378c91197e3ec40c49001192e403c7f28ff31cc639ac6488fb11c6e2ff49ba500197423f649a58e1101a6351c69150bd99223e0c2478fa91eb23e5c85e8f89200233a46a28dfea17b35047004c6da57a31b2622cc4524dd3f967f28bfd2179400691e90009fcb42f47228c1f1fb23f946488f83091e3ea467686c9210e3e246038f62980b346468d8e30980f32447d887a9196632bc6028c069fb332fc7ca923f227e32447c1848f1f524c3a7f2d0bd183e32fc7ca923f227e32447c1848f1f523f947ec9043188d3f667ec8e351fca32fc7ca90bd183630b460f923f227e32447c1848f2172450c6ef8e33270e421c7d48ced0d924f3c9a58e451f622dcc77b908b20fe31ec62293489fb33f648988e9d21b6422475892e6988f2ff4987d3871b6e4c3a622cc4524d54f3e7f291311d3a42f47228c97197e3e546488fb116e643c49e78c4710663ffc82990751dee422c6758c1b20fe0d149378c83267e348a623d3cf1ba14cfe43d890b231d43de68d90eda142383271acfd922623a7485e8e35192e32448788eb321da436c89390fd065628bc8aa83651fbe370487b4fe5a17a2ff45d04fd99fb244c474e90bd1c6a001c7ce8fe51d7643d27f2d0bd1fca20c47ff80071fb232447c1848f197e1edc85c91431bbe38cc9189043267e3f643db8c4718f6408c83f4c47800e42f46488f83091e3f947ec87b72172450c6ef8e33246201547a78cbf1f2a306c7618e451f621cc45b98caf196230247dc8549188e4914562907ea67f37449a55043a17a39146488cbf1f6206247769043279e348c9a58c7f1c213f967f290bd267e2ff45d0533fa17a38d489880071fb23a7431a8eb3267e015476390231062494499a892323963ffc7228c911f06123c7d48cbf1f622dcc6738f8922123d643f4934b18f648a4881533f9e3e461499f8fdf0b8243ea811c00720623a7484593809fb33f6485e8c1f197e3e5491f913f22d230b49c390871f123d245d0902322623a746488f83091e3ea4676924f160e3ddc83e8ec71b0543b675991311d3a43f492892e792464cd27eccbfd2179360e75991311d3a42f47228e3519223e0c2478fa919da1b247d88b7315ea15d400390f921ee023c7ef933506ca360c87e8ef7279e4d22811cc911f06123c8115131a17a32447c1848f2262408c648839519d601ac8988ee5217a307c65f8f95247e44fc7c1848f1f62)) (q (ReplayFast.packedGroup 6 0x36c46d5878b22413d067a0910786ee35aa7a0cdab1b62477471f8d6aa66b3bd46ba848f1f523e24800932b184a2b147ac4cb19aea123c7d48f8919da1b246d88dab1b4232c47418ea517064cd47a08f63220e402c84090bd1eb2355465d925f0cca49644198e7d19a132c66ba848f1f523e2467686c9204e3efc658912d1a3e0f841808d75091e3ea467686c9204e3e54608923f227e3a246db8d191c1e43da68fd12d1aea123c7d48f591b4636ac6d88c731d9247740c48e5f216a347c84087931b423a6c77690fd10620f848584cb19aea123c7d48ced0d923d8c6d58db123ba2dcc3c58f59257e2d346124cbb9cba32ec6588ca11ad532c69228c791b5636c48ee841b13be35ac71c8a371ce24c3482890c122023cdc1b78f051e0239b49a791651886300493e4cbba48a31e46ba848f1f5233b436490271f2a48fc89f8dab1b6247744ef8ca51ad628dc7388f13218210ac0e0904ca17b36ac6d891dd16e64cac62e51079aea123c7d48dab1b6247745b98d491a9a3d6492f90a318b93d066a08b831e820b7420c90571066371c7528da71b46441c6888d1b1c613d0616e8e029b8f3a940e18dc71e8241fa99acd75091e3ea46d58db123ba2dcc6a5900b06023d6463a8ec724fd402e5c18ea51b4636843c98a1121fa402c92c50058afa35aa707c38d04ea3be2744ce89218944b66398d75091e3ea46d58db123ba2dcc0c4912d1d3635d42478fa91b4636843c98e0f1d3620c400391cb20fe42c2707ce0f21fa3bdc77690050f163d62896d0811cce35ac1bb90b50f16033c7ac932b1f3540166398dab1b6247745b981891cbe49ac06790b4a08735546a08ea51d06369c6d18da105ba0b3c78a82f109e23ffc8c58a131c0541fe6d38da30f6e441a851cdb11b56269485152459b6236ac38187f524893f667388d6aa00336c46d590009f8735d42478fa919da1b246d38da31ec63d947e15297999e3c3a79dcd75091e3ea467686c9204e4d2a9ddcfff10624372987cced0d92409c7ca923f227e2e84608930e99ab35d42478fa91f2e4dca826cba11a324b0468d904c980736ac6d891dd13be32946418c0321823354851c23d24894cae6d58db121024cac851500195622ec49224ceb9b5a36cc922cf051e0132fe1e18d2e992348e45b98fcb1bae4e2c782527b99da1b228a3cda91b623c227d9c4eb2601385e7a68ceca2e7366c3d38f52a10f421c5b98e6b1e4632946418efd24de459411e92b522e54eae70b93aaa73f4e7c9d553a1a7424eaa820d08720823ecc29893a2a08336c43cc90410bf2451c7f853afa10e4eba9b5d08726d5428e85193aaa03b40749d5538fa71e4eaa6c0d3ab015a06b46c0527fa4fe4eaa816d02d275540ce9d5908720654b7684392dca2c3421c8b05081a1024eaa80dd01b27553f6e7ed93aa984f421c613927aa6c34d849d54f69a10e3da26bcd0871af14d6e9ad93aaa6ef4ddc9d54d7f9afe4eaa6d7cdaf2755427e843909e9e13421c7845025a04a4eaa780cf012755324e8438c929983421c6605171a10e45c27e5d0871f95406680c93aaa573421c95c516fa10e45ba7f9d08722e5467e843919ea5bf4b7c9d55077a0ee4eaa6ebd0871bad4a4e7578d9f0a9a4a4a7f2c6e11a8649929c0ce97270140d67399034a01f398c640926ea64f1d1c993898321ad48966869188a4fb276422780e12506489493e531fa63e448a845d0211d462f4c7d59126a13338247ca8f02a5c34eac9709099202a3fe27b0cba1247a3c447b08e049a473a0c6a4914c995f421c7d95363a756306471b8beb16e617e47808cab2135325e6a08dc6a757421c40793aa995b41e47a751dda3ba421e84380eb195a325c5a89362995b2e846564c97992e421c6578d232116403c7f28ff319223e0c2478fa919da1b2465f8f951f620a749228f891f7e3a7c6758caf1a4640048438e9f1aa23ffc67a90b099d7003c07590c5195a3b1c45993631e062e846758e691c5a02ac86a862927763d8a922d087211648f478880eb218932be65792451166421a656cd1b2116346465f8f95247e44fc8f44caf9fca325c8079361195e4d8e8459087197e3e5491f9363232203ac8624caf992e403c7f28ff319223ec420d8caf195a39a479d53638f16421a845d08b0f16421a794cc151e513d6e2fe8f4e99df33bc7ad8f9126c54eee84393bb192e4d749c0508ba1164a5c65f8f9521163044421894d1fb1422e6489087116633ac7638ba1211641fc8a18c13192e32fc7ca8f83091e3ec442f93bb129a0e349778fef1f7e3a7c6a4904319ea3dc41c3900517420e3464b8cbf210e25347f78fbf1a923a7c845907f19223e0c247904319ea3dc441990f126722ff44598ceb1a56349c8a1912d1bbe0cc437c90ff1d723adc99a918f06ea3c640fb8dc322a540167918e950fca2cc4691902926ba476283fc94d2281422e3c5908799223e0c2478fa9210e3e5c9b98bfd192e403c6488f83091e3ea4676908720fa3f947f9908b1cba3df47348f551eb2399c7008f971f124dcc7bf91431f62217c83f90070f6e3b1c1c48b4d218a33ac609900519223e0c2478fa919da421c83e8c97201e3f947f9908b1cd23d547ac8e531cfa39747be907f0f6e399c7008a85038642f47488fff13262d346758f9721ea4dcc7bf91431f620c849c48a551bbd40167918e951662) (q (ReplayFast.packedGroup 6 0x3ea4676935717423cec75d8daf200235d42478fa919da1b248138f95247e36ac6d891dd15d2368c6d08ba1265a342c9898ba11d7640046ba848f1f5233b436490271f2a36ac6d891dd16e64cd48049143214616c46858ba11d7635d42478fa919da1b248138dab1b62477457488dd16e639845a88d451f7e247c99e9007044e27fc7d0938f24be366c2288e1323b637dc77b898720523bbc9388c250cea0cf46279106a1473814977923d1f7e397c63d891f188a3bdc851925f08a2384a996d0c51e223e448c8923d22862d447df86f914223a9c6988fff1062437487e8ef71dca1a8c2cd87c91bbe30947a7859726da4cb47814f3ba0fa3e5c99a90c5123e3cd29abd0011aea123c7d48ced0d92409c7ca923f26ae3cec97c930f96a2293498753579b4e3aec68c900b9a963a9c5088f3524b2340c7188832a627352c7538e831d5636c46d5900b2625441e8598ad51c354cd68008f5516a23a3a72dd33118494a9e8009009254e3d527e1ce5b1f854dfe9bf90eaa017349c85453779b5e35d42478fa919da1b248138f951b5636c48ee8b731e463eb478190c526ee140c61253779b5636c48ee8b7326ee490a78ace8b24b145366a38e830cca1eec8a68f67112e37c26d3cdaf1aea123c7d48ced0d92409c7ca923f227e47a668c8d1b23d14a9e8048f7f1e9231949534ecd923e4e3285ecdaf247a3c4407590c49f873a7c6ba848f1f5233b43648f631f860b741788fff25a936be8008d75091e3ea467686c9204e3e546d792c510864c3e6ba848f1f524c3a922cdab1b62477420d9245217a404a6d7cd75091e40047d48ced0d92409c7ca923f1b5636c48ee8b731b5e0e344a68e05247a3e247df8e831d9a3d8c6a0937d25de3aac68690ef20fa3a7c8388d27215143be64090ee9d9b0e346ba848f1f5233b4364902720022534702923d1f7e3e246d78f95247e4df497781c31d323b346ba848f1f5233b46d58db123ba2dcc6d38da31b42325c20c8fff20ae20c478a8fc31d9e41f4640855324fe49b45088ef721b936be800894d1ea940066d58db1200242047548daf247a3c44787900b24be368c6d08793033e114487e8831000e3f347ce8e7d21ea33f40c390e6a00336bc91e8f1120024cd48838e011dea35d42478fa91b5636c48ee8b731d8e412c1c48f59218a4cac80750019b5e48f47888f0f150a402c92f8d4d1d4a4cd477692591ffe1e2c7b8838707223bd46d88dab22362d3489053358f1636bc91e8f111e1e4cd4542900b24be35348008ee51aea123c9ab90092286199461081871ee2145471453579b5e48f47888f0f266a2a14805925f1a9a3a9476590011dca35d4247935708323dc482b851520fe3d6c8c58ef51b5636c48ee8b7326564dcc1248ec724e13d6e7bf91430cca061c714ce2921ce377c4988f5aa66b4cd48c5ce631cba399c8c55335a66a36bc82553359aea123c7d48ced266a35ac6d7923d1e2235d42478fa919da1b248138f95247e44fc6d58db123ba06249cc838921894cd6747907d1b5e48f477a932b1d8a36ac6d891dd16e64dcc6228c81234d4dce6d79006a00336bc6ba848f1f5233b46d58db123ba106c5a68c2520023f649b991011cba399c99a8daf247a3c44787900b24be35d42478fa919da35346e38f7d0f1641f299ace8f209641f28c5cdaf247a3c44787900b24be35d42478fa919da462c6a68dc71efa1e2c83e518b9b5e35d42478fa919da3a3c825907ca0ff36bc91e8f111e1e3df474781c320fd4dce77a8dab1b62477420d8e6326564402802cdab1b6247746b5842b261942de6428ca5216d402e8058b4d1849402e8058daf247a3c446d58db1273e40146d58db11afe402c6d7923d1e2247744ef8ca50dea4304642838921894016791903307124312805cdab1b6235ac51b90810f2636ac6d88d6b146e42048058ea9200a3bb46d7923d1e224dcc6ba848f1f5247745b9885f1b4e368c6d090fd0c6a345c82f8eab1cfa2d341c4918b1d8e412c61290c51d061f946098e011c323d646278f3ca01740146d78d75091e3ea46378c83201638048258f589b5f36c46d58daf24be4cd484090bd1aea123c7d48cb11f1236bc92f8dab1b624cd48408f2323ba35ac9868bcf18061e2c7ac50bd946e35aa99accb11e4636bc92f8d75091e3ea467686c9204e4cd46ba848f1f523e246d7925f1b6236ac8518d7f1eb22b146125335a66a350480553359f7e4cd45a68c24a66b31fc6528dab1b6247744ef86f5200a43026d7cd75091e3ea467686c9204e3e246d58db123ba2dcc6d081871b36351c6d78ebb1aea123c7d48f891e9240248a18cb11e464cd467686c9204e42f47df8f411bbe295473f8da11b4a0cc487d85751f3a28bc7e690431cba061c8748d7119fa42c26b8cf891aea123c7d48ced0d9236ac6d891dd16e643d47638ea126923d62821cef51aea123c7d48ced0d92409c6a38f891b6236ac7b18e9b169a410c5a68e9b1aea123c7c48f49201232c40c38f23228636c46d08d711b4a3d046ef83311cfe295487d8a2f0aea11848fb8fcd1e663e748e08d211d7643a487a8d110f6e015473d8ff51daa1c8c68350439f7e2e0c33290431b8e49648bc8fff22360e448904dafa1023aa43c9900b08a2489c7df8ef71b5e3d647638f6ea17b3bd46a38b831d4a199492c8f71070e446c7ff8b4d0722) (ReplayFast.packedGroup 6 0x1b248138fbf2472382c2fc8e6b26b6406c63d8345262a4d249d79362a6b31e2c7ac4ce59a16354c48f8df0a283450491c818725a6382c5d08c191c6e3dc46da848f1f5233b43649027276237846ae93b30bf2351c672838d174133966728f591cd62534640935927963efc91e8e051b9241dc80e900f169a4d8c84d922b275e401c6da848f1f5237847058ca51fa6351c91e8f1117424c547ac8db9236225348624db99c0a4cdc6f08e0b194a3f4c9d88d5d19523e1c7008db91c2a4c644195359974225346da848f1f5233b436490271f2a154c97790071c2a3efa8a0cba1071a450496993591aa2366c0c38f53070e3c9c7b88ba11b6a123c7d48ced0d92409c6869071267a3efc91e8f11129a43128a0cd5126b23b446cd91411c4a4b4c0c38edb1ea61a541388fef1a1a34ac9cb4e259aa24d646da848f1f5233b43649027228640a4969818702b6389452582711bb63fbc67b8e23128a173c6115141a4124502672ce0127971be49e54fef9b424d646da848f1f5233b4364902727621cec83793a91f7e3fba98ac3451c164eb49d992f726b64c54589865b186e33948d987470aca42cc8d4926ca62b4d6c7358e0b183238dc91c93b3213649b42b28c3722cd33960bf81412166339493651679c16306471b9239275a4ecc97b91b322ba4af48b352c99a8236846fe81511a4e3abc7568e83229e4b2437c9065058e4f0c6868d171b524ec498a88331ee24b6c946924d22a20dd4491915321fa26843c98f3521b1302e7058c191c6e32946da848f1f5233b4364902724724ecc7df8e0120be3d642b28e6b1906426c79e4dfd987e4ec46f08fff22223f1270dce1b1bfa303c60593869f3f42e48a18ddf06623e7a6becda1231a35f469d4db18df236c46d08d491d3e3aac74188331ffe003c6d18fe5231e34a46fd4db19d764b3a6d5d3a11f053f967558d271fc9368e3ad92669fcb3ffc00788331d5e3f941678cd09b4336846d18dab1b6235d48ee848f053a3ea467686c9204e3e5491f913f200236bc79d925f1d464a9c61293bb209a43146d38bfd1e223e448c8923d22864c3c7c48fbf1a92284498a8fff106243f477287c91e9e3c0c09689cf1f8643529ddc0eb1e754a9e9538f3b24be1f140f3930f1e76497c7518daf1aea123c7d48ced0d92409c6d18da1218a369c788923d1f7e28446a493bb262942f673480ab025a435292fd25f217a3cea92fd25f01d63cea92fcdab1b6242046ba848f1f5233b436490271f2a48fc89f8daf209a2ffc8ee8d0d24be3cec953930f1aea123c7d48ced0d92409c7df8e9f1a923aec6d38d251ee20e1c28a88331e3e3e247a4900922863a0c6aa8dab1b6247746cd8665030e4b0c88d91891b4a37dc8148b8f0fde30947918ec71b01497e92f930d1ad54a9e6d790011aea123c7d48ced0d92409c7ca923f232243140758f3b9b5636c48ee8b731e763c8c9538c7526ae3b1c93f52a79aea123c79d8f23254e450c7c78daf200235d42478fa919da36c46d58cd51e763c8c8008d75091e3ea467686c9204e3e546d58db123ba2dcc63a937726ae42049958e63188a4bba66ad07d1f2e33547aa9297218a4cd448f8d0b1e6a16c48408f1b248a199492f4f8f9bbe36bc8008fa919da36c46d58da120fa3e5c66a8f55252e431499a891f1a16351437c8f350b624e341989081267a3c6c7468e531f1e20a45ed80191dda199432991bf1e3e376c809925f1afe30929abcf3b1b5e40046ba848f1f5233b436490271f2a48fc9bb9191218a342c702923d258a2fec71b93571d8e35d42478fa919da1b2481390a31cbe4c4c7df50a39e4631d47358dab1b6247745b98efd24d249bc782815521463c029bbcf3b26ed428e66491649e773cec6ba848f1f5233b4851929720fa4cac80491431b5636c484090010d92409c7ca923f1b423f648c88d591bbe0cc47cf4fd9a1463c3a7cfd0b1160e3a0487f4c4b96e60a744ff9271189643526acce631aea123c7d48ced0d92409c7ca8dab1b6247745b9921b1e02356460d50a39aea123c7d48ced1742428c7cf8ba1214636ac6d88f3b21023aec6d78d75091e3ea467686c9204e47745b9932b1cc63f645a88fbf1c0248f47a48f11201243148a18d0b1a8a247c2d8933d10522f6c00c8227237e3c7c6ed920120263bb489093311bbe486c7808d59200d44866d58db11e76420475d9121200a384c92f4fd9974240046ba848f1f5233b436490271b5636c48ee8e05247a3efc8638d6a9f3f41f499a4d599e0a27fc6ac4da59aea123c8a18ebb1b4a3b941a78f9f21d617046ef50139d7636ac6d891dd083635d424790131fb2377c0558e5aa14736bc8008d75091e3ea467686c9204e3e5491f90a317422ffc6d58db11e76420475d8d75091e3ea467686c9204e3e548838f97265a350437c8f6710663ffc7b891851e3e0e4428a838720c63cec6ba848f1f523e5c9958ba11f22450c6d58db1210239a45fe8ebb19da1b248138f9523ba2dcc14e938f24e2497c6cd81871ea644849988ddf069e43546258f02a20f36bc8628d4b1a162e846d58db11e76420475d891f0b6237c400c8f31217e1994802925ea147464485190c49fb336ac6d891dd08363f6488050a39a162e845ff8dab1b623cec84085b1265a3c6e6a58f1b26794cb66d58db123ba199492f930d1ad53cee6d78d75091e)))) (q (q (ReplayFast.packedGroup 6 0x46bc63f8c551c1632946da848f1f5233b436490271f2a48fc89f9239275a4ecc7358fdb2342397c9c38c1922ee426c28b86d724d6430482891999442338c944521d8bf243cc83b8de122823f4c6da848f1f5233b43649027276235747059065269638045d08f492012450c90e91991cd63f6c8bb90191b523c0473b8ddf06621a8c8be922b14ce33dc7e280fd0cee07dc5d48375240546666da848f1f52380467686c9204e3efc91e934b17423d648cc904b129a38128bece0b1bc245047e98ca50f1e45f473a8fb0a03338dc7058c191bc245047e98ca5276648e4735909b1fb640647638cb4a43b36d42478fa91c0233b436490271f7e48f47888de122823f4c6428c83218a03ac7ac51e18bf243cc83b904f252543ce6f091411fa636d42478fa919da1b2481390f3190a320c63f91e1243a37848a08fd321e6320c9ac933725a64efc7058ca51b6a123c7d493b11aba4f145d0931d1f123d6483885cf187e20cc7b893190a2a3e1c7e28e7125420dd442d93031c164f145d08de122823f4c9df8ca5276235749ac93371b6a123c7d48ed721e64c747c48c3f19063d64838883326323e1c950864f17d231fc6428e691e154c0e871930319b63b947af8edd21cd47867df8e01247a3d6478880eb21894aa62d8935aa78b37848a08fd321e6320c6428c6f26b24cdc9df93b11aba4da48f48e9f0f7630fc92c81e7060220cc9158f8b26324f147c392a910b548766f08b0f27724aa66f091411fa643cc63f8c83190a4d6499b8d9f277e382c6528db5091e3ea467686c9204e3e5491f913f276239c49508fc525522e8490e904d1da62f5c9b4934b2286342c2d88c3f1d3e377c55291110e964e3441980c3272d43ce9ac933725a637848a08fd3277e382c6528db5091e3ea467686c9204e3e5491f913f275a4ecc9d890f323c2478c7248e6b1c823b8c3a88b0f014246b490c8cd321c63b947798b4919ba336c7d88fc525524a847698bcf118e2f5c5d0921d270e386c9259369228638447c48d431eca40a46ef8fbf1ec62a942f98a350c4a1d2c75b8c3f1d3e43e416e8d41145e15d42308fff23ea472c69890952206379c6798f78a1f343e48728e8d0a2a3dc48574ee3a1e6478c7208e4926b24b4c6f091411fa64efc7058ca5218241445e78cdb1f623b8c87150f3a5a637848a08fd3277e382c65286d721822f3c8798fb0a3c7478c6f08e392771478e91c9359266e367c75692d31bc245047e993bf1c1632946da848f1f5233b436490271f2a48fc89f93b323c64ad48bb91e51742307460a8a03249641348b490c11f123514050921926ca394c7338e5d1cc63efc7b193691d0630fc6e882dd059e4d4a9b2d35925a637848a08fd3277e4ec46ae8c4526d2079c180922b278a3e2a9acd2d31bc245047e993bf1c1632942fc9019275e3c04737935926ca495c9b285f9275e3c049698de122823f4c9df8e0b194a24145e79193161e430292bd25722f636d42478fa919da1b2481392391cda45dc5d08d41243a30fc8a193b3256a478c7058de122823f4c6528f9527623574051878f0a12479491591691bbe38e47218c451f0e4da49288e9f0bda003c834517ba2f64aec9dc5257a6ca17e49d78f011cde4b4c6f091411fa64efc7058ca50dae45f411890c0a2ef382c60c8e371bc245047e98ca524724ecc95a91e4a6cb4d6480c8de122823f4c6da848f1f5233b436490271f2a48fc91c93ad18de32146419365263a45dc7c48e531cba39a47ac86f90bda3d8c92b92cf083230fc82c9057267633e46e19102a2ef36846f091411fa6320c6428c6f26b217e49d78f011cde40649698db5091e3ea467686c9204e3e5491f9239276235745d0931d1f123d642f68e9f20b24ce448f800f218a41a43c5922b232202ac8bb53659bc245047e98c83190a31bc9ac85f9275e3c0480c93b11aba382c9b48e9f187e17b48f483010f763e2c92c8fff001e41a491586f526ca15848a251e99b6a123c7d48ced0d92409c7ca923f227e47a298ecda11bc245047e98c8518de4ec491e8f11218a342c15c86f920ce16c499e53598bf24ebc78093591bc245047e98db5091e3ea467686c9204e38047df923d1e224c746428c83218a03ac7ac531da47217e49d78f011cda382c6f091411fa632946da848f1f5233b4364902726b24d2c5d08c19276638dc94c8de122823f4c9df8e6f1c1632945ff92bb27714d667378e6d25a637848a08fd3277e382c6528db5091e3ea467686c9204e3e5491f913f24724eb49d98c5518fe399c9ac8de122823f4c63f8c551cda382c65292392766299498e8184a6b3384485a938718322ff494c92191ca2438c19f92b8a5a737848a08fd30bf21c0c3fa92d299cb37848a08fd30bf2180c22392d3a75e3c028cccdb5091e3ea467686c9204e3efc91e8f1101d643129a8ceaf0e8e4c9c8598ee51dce4d4298ed31d233145068a083872762378496981871abe3f128a0d24f17423c9c7b88db5091e3ea467686c9204e4b4c8a08ce526b2354c788923d1a8e4f2c5a88fbea6b7342c99e4d539e4e45040c390c51a16354c99e5359830e36d42478fa919da1b248138f95247e46448628d0b1aa64cf2672d141030e2e847938f711b6a123c7d48ced0d92409c7ca93b11bc235740cf8b4d245633948628f11247a3e2470a8f0326b236d42478fa919da) (ReplayFast.packedGroup 6 0x45dc6fe921d1d7e3c8c77b8d1925d648f4803878b263a3c447638b4d198636f483c8ff11bfe3c149938ee51e6a38048f48fa91eb21594640926ca2ef25347024fb1871a3efa649d21d0ba6403a929cda12782306463592ed0856494a947d2e123c2368494791e117da2fac6ae93911e0e42dc8ae8a3719254a3e7fc8c6b216e28dc9294f359e6a453e7528a851d0639f468c8eab1326453c87a87b7251d3cd67ff8e14a3d337f490e8b4d20f23c8c9758ff9263a330c7f88f051dee3b1c80393270e8e48f47888389218a38740898ee5249633a46ff8dbd0f1639f425c8e0126de336443d92e1201e1fc47ac8fb71e9a24c40cf833121fe061c6fa536fa3c2487483b8f231de2321485b8ebb196a3f047768f591bc63d3419885f302b64dbc87f53c3946e3e0a98ecd1d1f0535866d98d5c9e8f36846868eab1ac23d1a912cd9b244944e675887f7227134ce58b8d330eb13b367e59329a28e3c1291cccc122b545068798f2319521bd49d18e391e26392473a9140a6d336846b7851b1b364da48915141a1e6478479186f522ca430495a86031fe5339668d8d191c614e8e9e093a2a6d321ec48591549aab3abc16390daa5ef2e8492590271f7d402e96393232596293477f53ad9b423a9c7418d6f21ba19dc491918f1d5a33429d9cd0f1a3638c2667cccf1eaa25348624e0b9a16247c1d38df0a53f106c87951e193be43ca6fecae921e5477639890f29bc30c8487953b191ba43ca9e0c53121e548765b990f2a09f062487952e3853a43ca83bc85f21e717e4879907725c6413c90e93c1276237842cd91dd25c617e48799077243a3a9c6fe91e0a3bb477494f85f921e641dc90e93c11d4e4ec46f08fff22223f1294fc831253d4b8e90e8db5091e3ea467686c9204e4ec46f08d5d24564b8c5d085f921e641dc9e08ebb1d4e350492c88331ffe264c7ca8e0b243a3aec2fc90f320ee36d42478fa919da1b2481393b11bc2357491592e317423e5491f913f27664eb49c38843209a34648054e0ba58a1e4c6888d1b1c6134466878d1121e94b8e75d92e30bf243cc83b921d1d4e36d42478fa91c1638dc60c92f7129a35549b48ce51c1637848a08fd3194a48e49d98e6b0346398499453699f2e43149b486f91d994bde75d85f921e641dc90e93c11d4e4bdc637925910663ffc007931d2786499c8ee8eaf1bd54bde76392f69aab17e48799077243a36c42fc90f320ee48747538d4927864f0492c8fff001e49946aa8e8323d2342c79a900b20422aa468792daa5c717e48799077243a4f047538c6f263a49649e188331ffe003c93391dd1d5e37aa98ecde122823f4c641921d1b6a123c7d48f5926d23e2498e52f797fa382c60c8e3717d233946f091411fa61bd4879921d1d963b5c652923927664bdc9718fb1193645dc6728de122823f4c70586f50bf243cc83b921d27823a9c9d693b325ee321c7368f011b3e4ebc8af85f91cda3c049d792391b3e390471e8e6b17fe382c60c8be91d7633946f091411fa61bd48799077243a4f047538ecb1dae32946da848f1f5233b490292072416483490892131bca1aec2704de5a42a3c2c6b18de50bf239b478093af1b3e390471e8c871cd633946f091411fa6382c37a90f320ee48749e08ea71dae32949d693b325ee477c61a8f290e8e3f0475e8c49189e4a1486f8c3b0bf239b478093af1b3e39ac6728de122823f4c70586f521e641dc90e93c11d4e36d42478fa919da2c3c910835d26a24f0c8cf4c3ba186336c61d814106ba46ac90f8fd70bb23b9c2cb8e2b1f724c849e18d49227a4152990d21d1d9636d42478fa919da41f49b48f55091e3ea46768f7f20fa450c7478f7d20523d3c37c8a3d167a4c826f2c6d7017a430c0388ce319b633849428de52166435c2cb910f1c563ee49398c4926a23ca49e1919f173d457e48c915f26a241949d88de11aba0b1c91593c31dee3abc9d78ec71f3e4ec46f08d5d058e48ac9e18ef71a2e34649d78ba11816382c5d08c191c6e1bd46528db5091e3ea491c93ad276646bc63f90c10ea22c3c9558f511cd63e5c5fa8b511dbe37fa605d2c918153e7e70586f51b6a123c7d48ced0d92409c7ca8f9f26d2306c2cb8c83235244747878f11247a3e2468d8d19230e20cc6da848f1f523ebc36490271cbe395c61e934aa35349bc3a391a9216545de8bb929921361b5c05e86330e02211c176917d1fe648148618cb51e1601c466d8ce1186e4a1485990d722ce30ec2cb910f0436356c35d82f72225356e95c8e5098771d1c67290f31dae382c9938c3b1c39467e83e8f7f1f2e4da47aa91431b4232147058ca512022e8460c8e37247236d424793b327624bdc9528f511cda467c3019261205201c47e08d5b26494b8e71b8ce51bc245047e98e0b0dea329491c93b321821d4458780a125564b8c9dc521d9c1637848a08fd3194a36d42478fa919da1b248138f95247e44fc9d88d5d24724eb49d9921d18aa31fc8d78f73243a3f6c8f2921d16a22d349d68bf523cd47965d088b326d13dce91586f519ca43043a88b0f01421b5c9558f7323ca3904708938725c64ee28f2ce0b1bc245047e98ca51b6a123c7d48ced0d92409c7ca923f227e4eb49d98c5518fe46bc8bb91e517424e1c60a8e11234247a4732936906023e2a61dc1131c5630ea80cd1911d113f6e6f091411fa6)) (q (ReplayFast.packedGroup 6 0x3c8c5fd82e52596414411e8cae993f15f47c151599b4236441869158a6b73ea46f1848f0cea41e27f5cf311bb63faa856c18723a642b49ad4feb8b9e3faa81fc653207d2fee8798ca11e4631e471b857d17fe4a745fd8e471c92327a80bcde11c8e391481b50098fee4932677d07d1d1d3dfe6d0870b0fee35ea904c95324113e6683b8f98a41336845338ffca287450c85c4f7d9b424b744878fd2a17348746d090b91efa3b3c9048f7f19de402480b891f1d8e49a49388c8318f6140c7478f4719b142e690e90091efa3b3c9048f7f202e31d476392689efb3dfc7be90b91d8e4d3285ccec71b423dfc85c920919de402480b8fad18ae3df46ca8d35123e35146b98cc118f63a3c37c82b91c9d330690e90f31e46306471b8bed17d639ac8b28efd24de49a46648249198230dc8ad531ba1e639ac641931a99b34e4466c4f7d9b42482485c8cef20123eb46ca8d35123e35147be83e11d763b347aa8b511c9e3a3a66ccfd325ba48aa766c389241133ae6d08ceb1d9a35729c8d3911b66336264fd0f3209e327c64d90469f5b48247bf90b9201233bc7558f491f12401c7d683891ea9405e73083891ea9318e90e8c629f5b48747d6901716a23a3a7bfcf7f01d6482266ccda11fa633647828fcaa41348247c890091c9a487483b90f3186a42e47c890c5251e3c8c6408e6b182640246778e3717d635846b98e831a8238544198d171d562d346868dfb268641dc6d090b919de358470a90091f2243146098c35251e320479188331a2e3aac7418d411a1a37ec5a68f71070e398c6e7900d1c323ca40e0922b27223574760936b04824d9a6e7cd611f22431461a8c811b9e2d343c9914ea68749a480690871c323ca432d922b22ca4e4462b93429c9b3a247475209a4123dfa6e7ccef1ac238547ff8993150a3a947c890c5190230d468b921d201233bc73e90f50f6e3df472b8dcf24d14a3e61a900919de35849478e8f1d4a38545428e4d1ffe264c91c878b1ac148e67bf934d1efa1edc73e90f4a51f3e447444e4d9c9a1bac6b04e4d9ac21e4c7c890c518ee30d48048e4d0f163582726cf7f229e2864726514fa43a49a49368e631d8248ac1f4866125bd42ee85d8f52986b3e44862900924123dfc2a990071e923e22904cd611da248226b0d0b92012333a85ccba121714e0e08586d121cd4ec69d88fa91bc6123c7fc8c8b191e4e0a760cda11bae3b046d08dd7198635848404ec1a04a36b46ae4df5985e3c0a79acda1213e2db48924feb9ece33fc711539b8d92409c929cda1200e488c7ca8fbf1e061be48628d0b123e0ae47275305a00e488c70490991f7e43146a59304a44736b46d98daaa60b36847048f95200e3c0c7df90c50df2247c15c8d0b1c9d41066d090f319523bdc9d08db306a231ac83c86f5208239d49824d579e462a8c5d08c131aae488c9d18ca91f05355e6f090f317423c8c77b8d772712324c5518ff9195e40e46d68dc11b7a355c7f88c7d190a3c1492981ad273638247f58de11bfa3c8c5d0938912024c9c77287f11e6a33b47d48f4d033e061c1988f451f6e28bc4988df49e6b41f479a8e8e9fd7401c7c48fbf1eb238547a68feb10654e6e6f08da11bfa355c63e8c811b7a37046d48dad1dee2e8479181ad10f638249708f952712253497792f31eaa38144808f2520fa48f47e58ced1f7e3c147a693271d02061c19890ff0cca3f349cd5253a4a64e447fc4d579dee2e847918c371aae3b0461a887b25c2324c7048f95229e37848798ba11dee355c7918c371d8230d4803887b25c2324c7048d471f123d649c48f4d1b82488c7c190c71ce23c4c75d8fbf1dda3a9491a818706623b828a7d2ef151241dc5d08f23071a25345518c131c323af46d68ef7186e453c813928f243a330c6d68ef71e4630dc5518bed17d6324c970887b24a632d491c528fa51e40ba8a7cf23200e3e246de8aa31f2a3efc9778e151ffe1e2c8a7803720dd488e7918ba108563e0a61ad1e120ee3c8c61b8cc31b5a2a8c6098bed17d62fa49298ff922ba30d49c892231fe632948618071250e3b1c70c4ec19b5a3bdc9474d57a0ee48746fe8da11b7a37046d48dad1dee2e847918aa3182630bc4808bff1e4a38644a68fcb189e3144782926d1c3a435c0898d571d824b8443d8c6b22ee37f483b8ef71e4624045518ba11826386462890d71dca3ec28bbcf5520fa45dc6768f891e9a3a049b74ec19b4237f483b921d1dee24047918aa31742304c70c8c4f24da30bc5ff8d5718a2435c70e81131b5236b47928fcb1e0a3fe47758d3319b23b046fe8da120ee487477b89011e462a8c5d08c131c32313c9368c2f17fe355c7fc8da91b5a3c947e58f051a66336462890d71dca3aec4a68fc11b7e3ec47aa907d19da3e9c6f14ec1a4a23b027d8d077243a3bdc5d08c131c32313c9368c2f17fe355c7048da91b7a45dc79a8fb09a6734cc8794d579b4243cc6d686e1035a4b846358d33a4664c349ca528f8dc206b4947506fa43a36848f08e1508323e4c37c8f231b7a37046d68ef720de174c649926d25c23b3c43d8d3318d63bbc6ab506f9bc2368470a841910662a147918dad17423d648378e1510663c7c7a2506f9e9a4e24970907b26324d1483752519b522e847048ebf1a2e45dc7c48fb11eb20fbc7a6808f24a23ae40a88f711c2a43628bbcba1247a) (q (ReplayFast.packedGroup 6 0x488c7928ff91e4631e465092a3272a2e847368cc3263a30049708ab51a821be41ba91f2a5473c246758d9f091241447768a3725c23f9c75788331ffe4a8c4188d2d275930066508f2318f238dc9868a37180241441b791649c4338e463983771cce384470f929d1c42314a6d0ce71146e1fd48805077a0ee36842e78eab17423ffc4c98f7110663a0c75283891cfa431487a8ec71a52304c67e8dfb1d2a3b7481e50bda5c642f2879cc4b21e543be90e90eea16f478485b4c919b4232426fecdfd264d403e90e900ea10f421c8794c45a43a311281ad29f20693eee8f08fba9b6b36846da934f22ea31ac77b802d20c241f282dd07720b53e6e90e8f9aa287450c6ef8133134632b26efcddf091e3edc5d69078a2db45b48794cd3a53e334a79bd1e11e6d317690e8c5c9e9f3d3c8a152559b4231aa710ce2121e537869a790f2a71748749c54cb5a43a32d2997cdfd265d4ab690e92ac9edb37f47b64fed9fda43ca70fce1f21e54dae6d0936aa437486c8794f3f9bc23cfa9c4cde127113c4e78990f2a18f431c8794e3f9c7e43ca986d30d21e5419e6d09066a09f413c92a5243a43a490a727cda11c9d4d766d0935c9edf48747b752bfa43a4afa930cda124c146d66fe91b4a1734d1c85c53399b424ce2743d21d1d0d3f0683b8fc09ffb36847fe4e8d9b4240f294ad21d25294b766d092dca6674ccc87951619b424582842d1e12109309e61390f29ed336847b44d799b4235e2853d0a721e5442e6f0910a9c0f48747035349a43a4d22923d21d248d47f683b8e949aef35dc879509f9b42427a9b8cdfd26e13c266d08f08a6134c24879529da53a43ca985d30b21e538766fe8e1ca60f4c1c8794fe99fd2450a9e0cddf22853d5e90e8f569dfb487477e4dbb9b4236ea8aacda122a9455e6d09156a39336848e4518f9b42463a974cda125d145466d09150a31b36848c64d7b9b4235ea8bfd17f21e540a681491429f9736847e552eda7824bb2978cdfd25e145ae8b590f2981b45d48795165a2ca43ca6ebcda11bad37be90e8deea127478484950b5a09e42d266bcdfd19ad3ef68ee8fbc9c23413c7084f3da43a3cf2938d21d24e149be90e926ea4db48749365101a53e4402935d21d24d549a690e9268a5234f042ec508da53e4232871d29f21c540de6f09036a1af37f486b50d5a5c64352869cdfd21a543466fe90d0a19f37f486750cd9bc243327e8cde11fa1432e94f90caa1934a7c86450c3a3c2430a860d1e1218142ae6fe90aaa16737f48594f5fa3c23d7a828d1e120a13e068f08f809c3341dc70c4cd997f63e0a69cd04f1e4631e469c8ca11f0534e669c823d195e4b2c9638eff193e397c7084d399a7233647c14d399dfe487479191691d8e491a638d1e1243a43cc7918c751cd638e482881c906de49ac8b28e4718024a728f9c67723e649e269ed0f31b1e2fbc6cf8dab1f062e8469e8caf088e31c451b92e10cee3bb473a930712a23b9c0fb8ba917f634e41ba9291238e10649e58e01181a3d341988eed146e4b8433b8eb30d46471c8fe90ff040a3a348934c0da43a3c8c6768f590d924ab4606900698e347848798d9f195e39d47918c791c6e363c6389051253a0dbc6008f4a9a7b48746cf8dab1b1e2fbc0fb8ba917423e0c5fd8f231de231c49758d3d1dfe3efc60683751e363bb451b92e10cee4a448fe902f05e23df495f9243214a4bcc97a87d923353c6e8f0921d06ea37d45d48f2318f23bc45d08f1b23c243cc94f8df519723c8c63c9291204a4d84738930d2182414460087e506de43149998301220202ac9794f1ba05e3df492190c125e61f941c490c4a3371edc881529183ee19dc83d8ea32522368a69eccb91b3e36ac6c78bef1f0634e469e929f03ee2ea42e7837503a64f2c20c8f71238e14547798dc30cee48bc78c90251dca40bc51b8e711cc6432a69ecd8f17de34f48138f951bea466c76e87e51e35466e6d090271f2a37d46c78bef175234f469c919b204e3e547a38ced1b3e36ac65c90391b1e2fbc0fb8ba91e4631e45d08d391a6e304c9d8934105ae034470a84191f261b746e681d3238d466e862891f0572393a6e5cced03ee2ea476e876b1bc60dd40e982d72796106479591c71b96445a7a3d21d25d63e247a48d9f1b56363c5f781f717523c8c63c8ef1174234e469b86c9204e30347ca8f470fca304c9a08e1508323e4c8cd90771742304c75e8ec71c31466e36e85ed0fb2466c83e4c0da04e3efc6068f829e8f1b248138f951e464bac6fa8f89218a3d241c492f31cca03ac83e4e65a43a3df49215341a5e641dc617906b15124d0278dd0c503a63c6a72ccdf5236d2fbe5f78f82981b367c82791e121e62fec791857d18fe31546c78c711b56336460691e1209e43cc6388cd90afa3c8c5fd8c7f1cb217dc3f28a6d20a20b941b790b51c8e3994999929d1e8e45d49bc895122293d1e65792c71e8e3e5272cd1e1209e31c466c857d1e462fec63f8f8121820b9422390b5195e399496592c704ea3d1c7ca4c0da0f230348278dab1cb2363c7298e671cca4b846338da106a2325470490a51b46003c5e991fb1f56166c6e94c679f2a2d349624c0da16a384412982e5259637a47a59051195e30346338cc71c423be288ad115241e4a0a88acc0d16fe44527a3d2d71c11336682791e118fe15f472f8e11216a) (ReplayFast.packedGroup 6 0x44ee9118f24a0933d6470051bb9efa43ce9158e9527213fae9c88fd32456375c6bb8f089b47417c91e8f1119da1b249258ba11c6e2fac9758e051b4638b47f58e011eb239844ff8c651e46351460c891f210e1b442d892a910522f6c1138f931f4243cc7f58da3247a3c44702905f1c023d646328d4524962e8479192a9044e3e8400c8ddb105246ec7c98bdb13fe2fac73092eb1c6e3064843891f1a123b94824924b2552089c7d080191bb620a47c98bdb123e48f478892eb07c244ec67893710e760cc4974914323a642e49c88ff8a093412492586d1123e4bac8e99345272233ec7fc848e99f7492c5d08b5124962e847168cfb19f233f47618e011eb239844ff8c6521aa3c8c6a28ee50b624aa48088f1d1052089c39d83311dda3e4c9e08cf11c7e0d3c7bf9278a0934124974873b202224c49b850f3a1aa43cc7618629139e3bdc9a28f6307c244ec6788f4f25d236748ca9254a09336cc9319048a6e33b942d8924b0da24bac80890eb06ea3dfc9b8918c9fd7492c5d0923d16a238129b8c9a927223f4c7fc8dd7046e3d3a6d1d23d1c0a3c449258ba1129a4312724d23d1e2243149258ba1129a3812808cd450da216c480892a899df399c7318cee9f0341e479f8f4ca1db346c68c90ec9aa34b2c9638e111dfd4e7e2ef84c7273d3e9e7df86c9204d37e663c908521824a6e2238cea9d3b1d6c370939e9a67488c792935d1a6649526efc6c9204e3e526f6c9691b36261c8ab8ded21124e8431a854d2599455e91184eb17dd35567ff88311ee2488c6aa915722322fba656cba12446449c656925519ea377c74e8ea31c120e344a6929a9d3b488c65692551b36351c8938bef0a3613ac97891231496488c6569255224e2fbc275851b17523a747578dab0cee0dd48f84e9d94963eac34a9223195a49548938bef09d63e0c86e86771bd64e82978c87b121636aa67acd47244645d47538cf51ffe3dc41c3936917dd377e83c908b0ba62e841c692bf129a488c65692551b36449c6098c771dfe377c81390a50d920f8467692ef0f6e4bc474e85d31a8e31dc7e5936b25ba49b47678145155e3c1470c830d029e3b748948df922054bc679292f119da2cc46f1907b02b61e4c0cf91c518d54bc670c92f11d7624e47728de31f4e2fba6efd2231f7e377a635c957245d422e9118c2f2115377e975900721173c9496e92ac9ea713ac6cd8f5322461b545ac92cd231d32b65d09079224e3bc46568f7d088e180c675908b20f61f94609929f129a38247ca92ef200e3fe46ef92231f061e4c5f7819f18d62fec6a88fbea11741e45d08c770fca304c71b908b1dda3e0c6508f8106de45945ff8e492539422e83c8cad088e180c6758ff917421f944a68ef11efa377c893922321163abc5f7939f1b4619dc0fb92ff001d422e83c8cad088e180c6758ff917421f944a68ef11efa377c77b912721163b94763937098d732949d1842b1f05422e91190db211618d410291c91b3e34ac89e4cad9f062e8460990790fca31dc65090c30c023b1c70c508b8eb6422a983c78f260d35466a092591ee214541ba922ea24f2e8491192e1224e4b8483c8d511dba2cc46568ba1071a253477b855d130a0bcc5588bb119d63fe46468c2f1e0e3a846358ced1fd63d32656cd9b20f2324c6a38ba1071a3afc71d8cad18723aec9338e3b1b36488c0ad872305ae476c52582711bb63cac8e08bef245e445c9a2939d0ee63dd2933cde324ce3a0c9e588331ee23aac1c393472449499e7008ced1eb21b243c590271f7e3d82656ce3b1b36324c6a38ba1071a25346358ced1bc6476c1c38f71279632b26a8cba125c20e3483c894d18264a7c6a88ef70aba26145588bb118d633ac6768ff9191a32247838ea11fd63d326a8cba1182641e494f900725c20e346498d511c123efc4a68f9525de499c6a692351ee20e1c8e95127a4aa3e0c5ff930ca68f1fbc6fb4fa582b6476c7d28e229fd738ec9118d9b030e0cc46568d4d21763fac5254cada00e3bfc7df92ef0f163822750ce331ce64332933d22317dd45d691191749aa32e844a68c931bbe304c94f838d1aa23bfc3c592ee9c77488c44f8beea69f488c9ae81ad015a4e7c79252e388563c4a6a8cd5124462fbc4cd82ef25c620cc7ff8f71269e003c1c392671c75377e609929f1d7e377c74f8ea125de0e3477f4ddfa00e38247ca8f0325de3a947448fbe98d71b248138f951742253480392ef1f123d243c5907ca46b488c542923522eb0bbc5f7534f835a02b48c7529f920247f28fcd22303a647e293ccec11f0d340e8628c651e0533467568e831d4e3abc6684d059a0a340c26252d59e463e0c654922317de3e547ff8f6b23a6495496a922317de3dac8e99255193e4c9a96aceff1a822a940e992d524f238249708c83261a28dc09b8bcf21814c9e75d9327174242c28e9c89f23a54c9e7ca90270d9233b47918f831c7e3d349118bef1f9a3dac5f58c190856431c970907b0d460cc48e990eb24aa299c63f914120f139ee6cd818720f63d4a6f4cba100f637a473d51e1a52641ec90ec8310b364222625d2e1192200b48a35293a4462fbc94986771b554b8e1778d64a07b34b47fc8d291d2b08f44d28cea9a5334a462990c49a5348fc8c88c651e05314e4a692ef0aa6491a696d2f31bea253486251f39c12317485252a3a72a))))) (q (q (q (ReplayFast.packedGroup 6 0x3ea4247922317de0dd47c192eb1ff22e8491e894d1c0a067c7928ec10e163aa43c98f9d247a492c5d0894d169a38127ced0791cfa48bc28a83991f3a461478f90f51a562df47db8fdf1c4e3d345558f3e9e4b3c94925923d17422534702819f06ea4bac7d4848f1ff2488c6ed90071f56376c925819f06ea4bac7fc8ba112a64cf4760870b276e446468e5007a0f232b4803890124c2424c6658ec09e4b292c925923d174210ac4a68e0525d63ea42478ff924463c94738930d25c64e4477690030a363cd2801cfa9091e488c9258ba125d641e465693a52712355c80150938e161e4c873533d885639c498692e327223bb45b690e6a72f368c7d4848f24462fbc7c192eb1ff234248038ec70a0634ac6939079272e3c8c99e8edd093214a46f1939110a2328463c908521254cf69758da31f52123c7fc8f8324462fbc1c48d09200e3b1c6958d270a0641e49cb924b1752351448f8d17174248f47028e2d0da20dd4792933d10522f6c11391b9237a4d147978fa11d8642f4760870b236a3c749c887c91a7a41b434989231b2618949015093a12633aa9cbd23d0712381492586d106ea4bac7d4848f1ff2488c5d090d31d821c2c7c093971dee16c487380fd1f9a47fc84486771b76367c8d25397a4962e849758fa9091e3fe491e83891c0a434c7608f810e160dd47a78ceb195e37f46cf81331e9a1b442d8922f06624e5c759907b066217cc0ad91a321fd4e5e9cb83989e9f32a473a878f1819434e91193a5015633ac5588dfc9f033ea42478ee50b361a8c7c051b58e1614a49b5851b2249332e6ab93a52712400e65790031e9949869258ba118263b7493091fd200d49869758fa9091e3fe479185f3030e378c9c88c851f82401a99ecd092679392665690c49a9739c49714da3a47a368c6a58e4924c2332c7025261a4564bac7fc924b17423a9491e8f11071243146868e831c2a20cc6a08eab1bf639f480389011ffe264c6098a85091e34ac93090290b062cc419e929f1c323c8c6428ee12782165c8da90d31e9e3b945be90f49dc320cc78f83311e8a3b8475b8eb3030e3faa724cda324964e345a68e489997492c6d1938d17423b146654d4ba47a352c8ac924b174248f47888c4f0a06352a627c94d218945665a68e04a71b247c9c65123a2b2448a6a5cd4b1b46492c627905f123e4e3282fcda32496345c82f8ba119da48f478890c5261641f4667924b1d4a2a1473e8e151ffe3dc44c985151c3a3bdc84e83871b3648b480a509da7224d843c98a11213a43d270ed24b1c2a3dc41c38d411d063aac68688331bf639f47528e1d190a4e4433291c323a63fa48544e1da49638547b885151ffe264c6a08e831a2e3aac68688331bf63c7c8c28e7d150a3a94551905f120248f47888fc11f32314486b8e1d1dca3b9c08990f51ffa49845be84bd1d25313e68b8da32496352c7558d0d189e417c791923d1e22492c1c490c5120232b42479076989f419c7b04fe9a6324632749ce931fd14c2e4808c8126163e646758c4f07d249b29c6c6f91a164e34745906785721be46a090672551352e6d1923d1e22492c83c848f1a2e417c6a590c526e2368c91e8f111a9643149258ba11a821be4748923d1e22368c68b8d4b218a492c5d08d3f1ee20e1c6a08e831d5634344198dfb20be41e4247923d1e22492c763926120523f04642939123a64c0269fc94d1c093a46748894d1c094dc67b08ec720ef48f4788924b1a823c8c70a907714aa4f043c98ec11ce62e847198ee51d063aac68688331bf63cbc8c18c1323fa2ffc76e90371dce49848148d9301921a4c6cd93909a97492c37c8d091a960ae475592a920cf3a0c5ed8dfb20cd368e68b8da3169a368c925819f26e23c8c91e8f111a7e43148248ba11826417c67686c9195a123c747907d0aa63a1c877838d20b628649238e531c02453c77b90b91ec61e4c4c983d70f6e0f845fb91ff2052374c59893009d1f48f47888e891d1d4dc66d1924b20be48f47888d3f218a41240cf93711cfa33b4364900f1c023d642a990ef1f823d8c74d87b707c22d349aa923d1e2234fc862904920be33b477a8d9d206648aa9aad3551d821e4c87a8993036a0f5c7e68bf7249a48bc8148375091e488c6bd53559b46492c0cf8e7d25d63fe4915848f206640a43c98bf726a94dc66d1923d1e22417c69f90c520924dc47918ced19f64dc4791923d1e2234fc8628da320be492c67484510e162d349808dff120238047ac8c811efa35f47cc4cfb969a40cc9158d9d1d81403e91e8f111d1141266408c7d20913676677923d1e2243146ce8553201e3bf40168ceaa06748f47888d3f218a417c9258ce91bfe24047008f591902453c6278f989afb313c93653719dda492c91e8f111a7e43146d1905f19da33a49758c7726e233bc5a68d7d1ade36b46d99301210240cc6ff890108a238047e98f5925ba28649364d7d99da417c69f93711ca642e40da8fdd20be34fc91e8f11218a31dc9258da319d23b1c5a68d2b1afa37fc700870b1eb228648a750b9a47a3c4469f90c518ee492c6d18e7d20be33b43648ce91d8e2d3475d8dff1c023d648778a191ec6453c8a1c7b725d31e4c87a5371a47a3c448628e871b3b41f47448e8e9a7f0e246d14e859d0a367469f4cf19fa6375c9c8922b1fd64e2404d93c0a1e33e1c8788d671bb1) (ReplayFast.packedGroup 6 0x495497093c31dee3e5472c8df5195a43147c18e71220202ac1c492f29edb3c8c37a8ec7216530a665286f5218139ce7c18ef724464d3c92a93c31ce630a476b930d19423db463c93331c813db66458ec71ed94cce3f290c09c8332849868e4118f2430482886f506de300488a93329ce732246468e73140e43347229100a69f3bdc9a7902d274a4bc49708ea1269e355c7048e6326b631d477b8ec724dd3a867c18f8920f238ec6448c8d24462fbc6a38ea11ce2409c70486c91cc633b47a68a071fa232748804ea19f2a4b1c72c8df51d423d347ac8c93215a4312750ca071d413e961bb90b4a6b7355c81386c919da40b49d28c8f1912488c7918d9b030e0cc47c18bef2522474c9278386a5232e8460c8e3b195210ac9488ebb1f4a4d6a6abd3a5185e40b483c8f95258e39646ab8da3274a3e546fa8e59258e32f4618902d20f23bdc65690c521c63efc75d93a522ea396448f90bf1e62006479c4d579e46355c6a39253218e3e0a871ce371cce3e0c7388bff06ee413c88090e3253a1fc45fe8c6924ee45ac95b8672a74b488c9d290d11c76061c6cd83311a02368c9a78ef7205a41e489d936b274a3c8c6a390d120d637bc19881871c76382491f913f25c2488c6e28dc3228e37cc7368e6f0d2a09c48c18f2f1f062fbc6538e21181a3efc7738aa51bba471c51a8d929a034c746de8dc117de357c1c386951ed6460c79790ff107637746878d011b26473c75d8fa49bdf4b8489d8e6b1cc6324495692bf1bde451c78191691cde2fcc6ea8e3722b64acc5fe916aa0d74e946a38f2322764dac970902d20f24d3c77b8f951c1247cc7358c91255a37148a3906b1c76061c6cd8df71cde0e1c7b88dd11f063bfc6538e20a1a34e94791913b26d640b483c934f1dee43447ca90271c121b246488ced1b52451c7a6895122c2329c7c150d19b463bdc9a7902d20f244ec9b593a51e464b847fc922319de33b47a68e3b21a24b845038c91255a4eda868ce0921a2399c7ef8fbf1ba23dc41c391d317dd43466d18a071ce6061c71d8d4722023e0c80a83771abe3efc1c38aa51ee23aec7b34cef9f123d2483e8e6318ea3b1c93753b7a28e45a47c189511c654e9689d922326d64b848169079274a32bc7fc8ceb276e37046de934f1dee3f746778f95204e38243648e6319da434496a8f4c99df3f7467791751d96351c89d922326d64b848169079274a32bc7fc8ceb1b824d3c7788ef7273633b49cb8d57181e488c83c93a519d6306c8698dfd200e281c77050d18b2e281c81a8cdd21a13b867a68b83246e3a94770539b9f124b847a486c920fa409c7318c9319ae49c42b2939b1835335e1a29253183533be6d18f8922764dac970902d20f24d3c77b8f4919de488c89d936b25c240b483c93a5195e37046de8ff919d6451c9a78ef719da335c7ca8eff1c12399c63d8c9118c6337c81a92d51e99335e6d1913b24464dac970902d20f24e946578ff919d64edc9a78ef7247e44fc66b93971aae324c6088e091f7e303c63e4cef8d9241f4677902719264d247ca834503463c0c977838921894b561988e8125aa43fa607c901183531f663e8c151c320e3413a8c0e99af368c9c5924b1c123efa9cbce3b1a8e488c89d936b25c240b483c8ff9272e434c7818c1b218a42b45f75397830e48fc89f8e3b19da44ec911936b25c240b483c93a5195e3fe467593b71b8236f49cb8c11200e43b41df8f451e9a165c5038ec719ad3d161988f4514aa3c8487553979c7633b46a3922322764dac970902d20f24e946578dc11b7a3fe45d093891e9a4e5c5178f45232243148568beea72f061c7b59396a49748fc89f8e6718e63e0c8638377174230b4708924aa76f37046de936b205a4d3c77b8edd276e368c83c867525c20e1c7b8865b179e34749708bcf0cb61a541c38f7120f22a8c76e8d4722323e547048e631e4e38ec8628f831ce24a741bb8eff184237449b690a50cde49c288ccda31a8e2f3c32d8f1f1ee2446491f913f239a41e45518edd1e4e427c83c8ba127123d3468b8f4521b1446667686c91c76409c7c18e71253a0ddc7df93cb249d34766f18ced0d9238ec8138f831ce24a746a383771f7e4f2c92753b7a44638ec6af8beea13f30448764f279a8e3c9c68580c31d7637c2816d02d213e44ea99ecca5190604dc86052599aaa4962803d23f26f930b66169168981f303c9c34f3f98f2398c09b926b03924142713cf231cc631d477a92c72276312c62291689fbf3e247318e5d205e3d8a702d0371c5e4b127abc9a51ead448e11e8ca320a14b366a388331ee23cc496683872245492e60893869c6738cc1118e79206d49768808e711f05361692c8d8524b9412e825923ea1eb33b436490271f2a48fa67ecd431d3e2a94857504ba0963e52688cd11229633f473e90f49f3b28443328dd71fa53f8e5c192371fc648ba7a9d1572446436c41886351ed63d4c5f74f11956233aa623cc4724b148f68178fd49f133e246d1504ba4f6409a6d1cda3209648f46d18f111f3a492c5d0923d129a38127cec0eb21893c965c78d791fa5434e09690d2a12f48ac84b930d1d813d8637a90aaa537180c94d5397a4463e0c5f793971abd4bae2be8c7f22814e5e2158eed09d63c4c7388ec09b47368c7d4848f247a3c449259397218a4bac7918cad169a3d8492552eba496)) (q (ReplayFast.packedGroup 6 0x4b4675692231dba1bd496892549c9339646fa8e489ceb39d49834eb59d6a36a474f8e8324463f9c74e922310663ffc00790211fca463a7f3cfe717dd36a69118ab517dd3ad691192e11f063ad46d48cc3222249549e18ca119fa2e846a58f231e6e3c147f88c8919164b844599079224e3b1c50690cf01564b5a67ed22317de33f46728832a223488c7c18bef22ea444275acdab24462fbc74e91f91e3134be75a8d2e9e2f3a8c81086771e2d45063128a35238d35562cd8d54a4b347e4753859b24b149ee5529014a1b7488c5f7908921b619dc7578daa97d7488c5f78f8312462fac719927a97d7368c8138fbf17fe2fac63f8c9f17f6316c60c91409c5f48dc9e590069f9348c41c35111a69e3c6474f93a11f924442702cc731cce07847d24e799cf238cc702531f8d463b947c08f4d258a39e498f8bd71c5e40da78bcf1721b94e4e84592dd24864bba91ece33263f455c9a78ee7191225446578d9f1d5e4c7a9bdd37b2322422c91e53b5a4462fbc83d8ead1b36061c9da8dab1d5e4e4c0c388310c6a3dac7e68cbf224a36248725393a112362c6c391250d2a292c65f9392a4f73d3493d4eb19d623fea6dec23d24353ab67c18da31d3a488c9a79255208241e4756922317de3db455a8ea7222220cc7ff8dbd1f12488c9a792551dee329437a8f3d2182320c71f8f4f1eda32f4971913b195e39547b48dc11eb23d341988e8121fd36f65d08ce49d5b4904911934f24aa3bdc79e8c28a0833db416383511b553a767b68f691d3a44ea79ecf891b46488c5f7934f24aa3db47768c9d1e7a31846378c8320823ab43708d9f1b7a3d649208e831d4e44444198f7123de14546898e3117420dd42e78d789e7b3e24911934f24aa15f47768ef71e9e1bd45f78ca51eda430c7778f3d21663e246d18f3d1dee488c9a792550dea32948618c9d0afa3bb47a78bef1eda306465e90411ff21b846758f591c1201c46f18fbf0be63e04753911110663dc428a901f19c942ce5d090b322763fe46578f6919d63ab46cf8f59205e01c46f192f7146a3a0c7539111154a35044198419238e47bc4918e311a1e334279ecef724464d3c92a86f5194a430c2be8eed1e9e38e47358e1f1e7a306465e931b1ff233ac2448cb5256240aa79ecef724464d3c92a86f5194a430c7778bef1eda42cc7fc8ceb19c601c46318f3d1ca6395c8b48f951dfe409c8529111154a1b244918419238e33b451a8de2a167488c9a792550dea3bdc6458c891d8e42ca5fccbed19da1b225f6cc2b204e3e52615cc2b17da45a2786cf0d17d62e845fc8e309bab30b48138f949b6f36dc6ea4c2d97d630b265ecc191eda488c9a7925508564bb482086f5058e41e26edd07b0032376c7c18d799f0248ba7b6d223269e495497093c31eda35e49af8cbd1a963e0a65ecda31eda33b436490271f2a35e46fa8e5926be32f461892e11dee3c8c9999079195a438c862938d1f7d35e67c48f6d24464d3c92a92e1278644ec7fc8d791f123fe47b68ced0d92409c7ca923f227e488c9a7925525c24f0c77b8ca5216e3e6c7ac8d331a863b4c9198905179e4e546f08f5f2182352c6758c7f25ee413466d8e9f23f216c43dd908d1dca311a6bccf2319463d646bc90791ce6429a7b6d223269e495497093c31dee3db47208f6d1ff244ec911934f24aa4b847dd8d7920f2429c6508f829f774b847b6913b24464d3c92a93c319463824911934f24aa39cc6d18f95247e44fc7fc8fbb24464d3c92a8c7922763f2c9e18ef72182414479b8f83202a3bbc428836f19d63c1471c8e71261a378c7368de11b863d2c7108a351802310c7df927d23f235045528da122a6394c6b24e419e4632947209223269e49547918ff922764f0c77b8d331af224145e790791bc23d7c6758ce11d8e42ca720ce411b46488c9a7925524824e7c5528beea73f368c911934f24aa49046378ef727863fe47cd8e091f2a4e7c91f913f24464d3c92a93c31dee42dc7fc9233120a2f3c9ca8de11ebe352c6758071209a378c68580c30f76393a9cfd30d1f0539068608bcf261a3e0a7cdcca519063e6c99e90510462338c6f08ceaa14f488c9a7925518f24f0c77b8ed721823cdc7c187e519d63784853895101c239046d04e7399423e0a6b2cf711ac93eee911934f24aa4f0c77b8ca51e6e3e0c6758e711cda3eec6f04ca399223cfc65191469edb488c9a7925525c23db483c8e73273e4c147ca8e0927863cfc6508f82a60b368c7b6907925c239cc9cf9223269e49549638e591bea4c1488a92e1258e4c14911934f24aa3bdc7358c011f0544567048cb9218a4e3466c8fbea7632f3c9868f829973368c5338cb9197a33ac911838d27623efc0ad91f90b9e350437c8f6710663dc48c28f1f0a2a3a3499892091dca4eac7a651b7a71a4312982d223269e49549e18d4b1f054cce7c49223269e495463c939f25c23bdc7a4907d1cc63b1c937524ba4963362739d223269e49549e18ef71e4642dc9cf8c2f1ce63b2c9998c8325b24c148db5333a4464d3c92a93c31dee3c8c65290c1179e4c347c14e739b46488c9a7925527863bdc7918ca5248243045e7930d1f05404680890c49edb32246459223269e495477b8f6d25c239cc9999223269e495463c8e731dee4f0c7c18e711942440486080ab0c1e1f9493792d71c114cce7759223269e) (q (ReplayFast.packedGroup 6 0x3d345108dbd218601c46755169988a45a270fd0512182280c5e78a211f0638e47f68f131c3e4a9472380ff24d6338c9444ed79b463f9c77f8c2b185a329476892411cd63b5c60c931b25324af49028c6d18322fa46228e611e1607042a98d7d1c3131b661b915c996b368c7fc8c2b185a32947688fe724823bc473590791f0638e473a8ceb196a3ed415e916922ba30646364c9d9fce327c77f91990d9233b464e8fe71dfe4b1c60c8df51cb2488c5f78f8306ea10ac97681c11d7643146ed8d451c15327683c86f5260e32747c1520b9fce3a547fc920b193e10f477f9307193a3e0a905ce951ff23f9c9058e471cbe3bfc7c192e3258d482e6d191990d923bc47be90790b363a547fc920b1b6e3ea42478c331ff1482e4d28ced1fba32947688fe7248239ac9118d511c6e306498d9299257a482c90a81bb20223f9c6a88be91ac63f9c6a88c2f191a322c83c8a671f523ab477a8ed724462d4475d8ec724d22fbc7c192751c7e4b8c58280991e9a3e3472a8fbd0ca63d147db92f3264e15ac90e5011a16a3bfc72c8df517de3e0c1ba8e3f08563d349768331038240428cccda31fba3ab47688fe724823bc46ea8bed204e3e547df923f18aa327c72f913f1d7638449c38b5118324c6c95280ff23323df474a90791ff239646fa92f31d123aa41ca8d451c16436c7d58018a333329482890c1233249aa7f3cfe7244647e46e88f231d5a353475a8d5525c2374479193c31f064cf45e7930c9a9b49546a692fd1e863aec8fc92231ece2a945f74eb59f12374475a8d411eb23aec6aa92e11e463f9c53391f924462fbc7c18aa51ece3dc428a8387223649549e1930d1c7e3b4c7a6848321d535566e88f231d5a3f9c53391f924463a9c2cd8d5521b62fbc4188fcd1d76496c6c690e69ba335049118dd123f22fbc5528ebb1ecd37467ee8eb5244620cc7b88387223649546e8938d1ee214544198fe7244648249c692231ee20e1c88d92551a823f9c75a925910663ad496c8f3f0b9e339292cd0c524b220cc2e78ce4a4b3496465c8f3f1c1132e67ca8e5919724b1a904cced26be1b248138f951cb237d490492be9ba344ec7fc8dd11f9635549708f6d20fa4f0c79b8ceb1e0a1fd44e49015254633926aad1f91fce3a9c6aa4ca3a5c24f0c65152bfa18a25349794f3fa4463dc41c3911b24aa35047f3925925c24f0c79f8ca11f054e36419938d19c941f67c492e1278631e489d8ff91ba2328c79b8f5919d6378c3fa885120a13f9e75a922320f235047f38f2323f241f467692bf1c123e5467a913b1ff23f2c9218d0b1b521eec2d884191ee23cc41c38019223637c492a80c30cba31e46e88de30ed646da921ceb5257e38247ca8cf522763f2c7fc907d19da47e47f38f231a8241e4911924317421be49e58cad0b9e10647b890c50a2a0e1c88d925518f24a6c6e891b71dba1dac6f1815b21ce388c7728ed306623d345f78f831c664c246e591410d1607d47828ef321322cb48bf52439d6a4afc7048f95247e44fc8178bed1baa47e46a090ed248638bc20c8fe71e4631dc75a92bf1c123e5467a913b1f963fe483e8ced23f241e49118f71070e446c92a87e51ba249ec8db5243a47e44fc421894d270d37466508f82a36f4a6c6fc90c3210a4f0c4288f0525c240546f1867722814afe8fc8fe71e4641e495f91b71f2a42946e8883319ca488c83e91f91fce3c8c83c92bf236e3e548528dd11ee20e1c88d925519de106416e8ced1d6a32b42e7938d218a3c8c9218c7526f61edc8e28de30ed621448618ca11f0546de83c8fe71e46422c60d8f03195a46da67acfe71e4639649c68e48a2374d3c88d4cef9dee446c7be507d9f123f9c79190791d6a3d24364907d204e422c7ca8c1b1f1241e475a8f4920fa33bc89d86c91fce3c8c8138f95211632b4781939307124312677cf8919de4b8436490271f2a3ad47a4907d1fce3c8c83c8e591c920e2467a8e6525e533be7c490791fce3c8c75a8f4920fa15746774fe7a3f23ab483c8eb524463f9c7ff8f7110620e1c88d92551e1a33b485d8e091f2a4b449b0929b1d4e436c7fc8f831f024b1a968ceb5217638247ca8f0d19da488c7568fe71ee20e1c88d925520f235049688fff106210647c988331e3e3f747c18f4f17de2a947af922317de33b475693c3193a4b849838ea721b632bc7c08eaf17424ecc9d64f5f9ebe38fc7778f4d1a0a0cc47408e311d4e1a8c86d4e31a5c2352c5d092c71c6232bc68a874b255d4cbe675812d1bf942ee7868ced24463ab47f38f71070e446c92a90791a824b447ff8831106642ec7c18c8318523d3c9e18bef25c23a9c86d8ee51f024cbc5d093b3195e3abc9d64f0d9f12488c7568fe71ee20e1c88d925520f2350496888331e1a3f7475a8f490d9241f481390bb1f06320c7ca8f09185238e47a78c150ba6327498d8cb5260e4af48b750bb9fce3dc41c38ead1a8241e49118f7d0aba4b746cd90bb25c21b549664f099e123e2436490271f2a3ad47a4907d20f235047f38f71070e4b447ee8ead1d96488c75f917319ae49547be8f83190639d46148cb5193a33ac9838ff89e131b248138f951d6a41e46a08fe710663ab476590c51bea3e0c89d8ff91e9e3c2467584b91b3e44f49cd4fe79a82488c75d8f67154a2fba6d4cd4124461eec7b38aa517dd4c1e9768c19258d) (ReplayFast.packedGroup 6 0x322e83c8f111ff2322c646935f25963ea47a68c0914aa1b949918fb7104247748974c919b463b9471d8f571eda3f9c6488da31f06488c5f78ee51c763d5c7b692e11fce3bac8e9851b070e09c4818904f19323d5c9708f831ce2488c5f78e6706ee31cc7d291012196334c7648bb11de633ac8e38ff906ea396264ccfbf1932351c71d8e59215a392264cd13b1ff232647318e5d20f5326678890270d9233b47d48ee5209e3d5c9708e711eda44048648c99181a3d5c7b692e127162d2483d4c0d99d630344a88f4d14aa1b949c98fb71c1222b49c24c91a0f2254c2418c911ff24eac7a68ced0d92409c7ca8fbf1cb237d46748ccd1bfd32468178c91244635747e58f5725c23e0c7388bef1b363db41bb8e0519a644046758f0519922d6494e8c4117fe3f22648cda3244635747ab92e11fce3efc77f90270d9233b47a688b31c12324462591472436389c2818d28a05f368c7ab92e11fce398c7338fbf1166382283dce09270b4e048524f119eae4b845d88f10a09f3d5c9708e711eda3f9c7ca8eff1cce0ddc8279101214a15749c08e08a06b40d43c38fb69eaf3e246d18f57270a38247ca923f227e41ec8178bed1baa3f9c7df8f59246241e49118bef1f0630a47918c731ca63bdc9a79255193e32845fd8c5b21824e1c75d89230fd21dac5268de3258a28d48a0879318d5394e7c48da31fce3d5c9c28e091f7e30a47918c731f06488c5f7902f17da37547ca8f59246241e472986a31e9a38cc7738c8912a23fe46578ceb1b3e44f434a91d324aa327c650929b09124142729cda318523c8c7c18f57270a38247ca923f227e40bc5f68dd51fce3efc91890792446394c9118bef20f6474c5258fab2112362c75d93689ca7495464f8ca117f64e1c9638ebb1ff2394c76e8df89c6748fc89f8ee50f2638cc9628a4d270d30a67c48f8324462fbc7ab93851c123e547ac923120f230a492a93b51a8e146c3c9931e9853368c7f38fbf18fe327c7ca86f518524a6c7fc92c717fe4c1a9c2cf83270a3a747518f171046350c93289090ab63b3c91186951cf6495476390210c6a223486d87c90d461e4c772907b246241e49d08ca119863abc86e8ef317d632247fc929b19d61224842868b22fd2fae9118bef246241e47f38d8b17d6402c7fc929b19d6433c8558ee9024623dc76e8fb7222e40a278bd0db20f63a749118bef1f063c5c757829b274240840fb800f25fe339278bd07b24462fbc74e8f171bd636aa9c2d0db20f63a8c74e9223270a436c7c18f230d463f9c9978f951dfe409c64f86c91c7e385a997cda3246241e47918e750f263b947f38c2d265e2e8460c842b1f024bac6768fa6a65f401c72c8ff918364a6c9975385a4aa366c0c393850d2a3dac8308deb1b553dae74e90db1b36061c9c2838720623dac9118eaf2042455286dd22320f63a7475190db0c6a2fbc4188fcd1d7648bc1ba8ce4a463368c7ab8fe724623efc4598e08a4633aec533907b2462166c9118bef1f0641045ff8ded24aa327c5fd8f131caa44d46f480fd1f9a47fc9494de9a45e0dd467252319f06410475d859b244641ec5338ded24aa394c9188de9000e4a4e94990889bdb41ec820922317de166c6cd8ded21224a4a729d07b18fe327c6508e111c8e394c94e90db1da64dfa7abcf570b363d5c911920b24aa455c6cd934f17de3e0c6f692931b0e3dac6204f57a446482c92a9157030e3d5c5f78d5f249e0e1a7abd223241649547ab8f95204e1b2467690791d762e849118bef1f060dd49b48ee50d463d346a3851b24794da69118bef22ae48bc07e8fcd1a8e3e849b44f57a446482c92a9157269e3d5c8f8891f1d76384a8f8d07923e24b7489d8df51eae2e848628e4918263c8c5518bff274632a47c151f19eae47c483c8c2f21163ed47fc8f23263a33ac7a78f82a3e347c47639223241649548ab926f18de32047818f5317dd47c66d19223241649548ab934f1fce397c72b8fbf214a351c1f08e7b17de292c28d8375124647c27a9d0ad21893d5e83c8e5922763fe496e8f571e46306c7da931d19d63d3c7c1531d9e4644ec96e9223241649549a78cc50aca37f498e92711dca3abc6a38e531ea53d5e8458c1aa4173f9c9058f231eae327c77f91f320f2422c60d920b1e463bc48f990791cca422c7ab922317de3f9c64f8eff1dda32b474a8d0b0b623b643c992ee9d2b41e48458f03218947ce7ab922317de3f9c64f8eff1dda482c791859b208247cc74a8ff91cb24b1c8f083751f9a4e0a8f9cda320823f9c7ab8c9f1f7e166c9118bef1dfe3bb49058f231da247cc6e988311f9a448c5d083752705448e5a69123200d4e0e9c1922f033e40f2891cc6518353d5e7c18fe724163d5c77f91231ff24b1c72c907b1e463bc49118ca117de31c41ba8ef71efa41e48f0859b1f9a48bc281819f2079448e9058f231fce3a5489184891f0633ac6508c71198634e2891cda31da23f9c9208e9520a232847c14f579b463c8c7688fe72482397c85a8cd91eae0b946a891232501482e83d8da3194a3b447f392411cd63f749058e1f1f06368c64e8fe7193e3bfc9058fdd1da2490471c8ed722d2368c7ee920b193e327471c8ed722764ef48cc86c91fce3bfc65a859b1ff23efc6768ca51d5a3b449208e531cae398486d90a5258a18d410287e912463c7c8a0903f1bc6)))) (q (q (ReplayFast.packedGroup 6 0x346468d92cf19ca20cc858800f23d6452c9278d491b2a454464a90151a823a7c89c90af006a36b426f8d9920d249949e0922b1d8e3bdc6b48597140e3d82787cf971e1d4b3e68c8d1b1e463504672883323d6452c9278e9f259e352475d8d849d0b3e247428db11fba34ec7424db19e463aac3c58d0d01d636c47418d43174233b436485cf20e220cc7ff8f711bf614541c388b3231a359c0e9837523a648bc7728f572292409c7ca514999da1b247ea9149190a38b47608bff212e1bd49b0812d217a313486b4ec19d824b849158e7526c204b46fe92de990b46448628c8503822ffc84b93611f32240462890d6a2933c0c977894d2189463680a8dad231a48ac01a8d9922913d5e7e993911eae3fac6eb922b27124f0474083311d6e43fa8e0cd1723823cac16b8625238a450483987f31ee936b66d68dd71f8934ee3c586f901d636c474f8d43174233b43648fd50b9e41c469d837508323dc40e993a720ae14549178ee51e32232c7748ef71bae409c7ca90f11f2a41c40e98f191dee3b1c45985cf06ea3dc428a922f1dca359c20c878b0df203ac6d88ba119da1b247ea8d2b1ace2e8494f8bff212d34ae8628d2b232238b473490d517fe3b0c6269097238a435c3b59028a1e343c47928e7121923b1c45981d30b9e0dd48388f710a2a48bc7ff840308323cac3c586f91b622e846098d2325de47f476e8b311ef543268628d2b232238b473490bd21923b0c3148ef322063d8a774cd3b19da1b2477490271f293ba677488b31ade173c6a193a71fa6074c1ba90711ee214549178fff08061064795878b0df236c476e876b1ef53ba62e78d43274e3f4c6d888b31ade4d840e9837520e23dc428a922f1dca1064795878b01d633b43648fd5253e43147819191025a435c774833d205217cc16b8625222d3dee7bd902906620b5c3129141238a445c3f9912a9e333aac7ff800f1a1a3a7c7418d431e32499469385fb25b54a7e5d08c131a464bbc3f2929e9a4733b43648fd5227e3572742cced0d92409c7df52cf99ca20cc37f8ebb259d35267558d0d1a923a146918d8f22a134ae7ca8f0301d6431269dceab20e220cc7418d491a1a37ec8c6873b1a5634ea878d39121e147467418d951b2237dc1c38f711e2a47429d3c665154a4e9c8e9535d805a07349944f259e4a48ac6b7935d27214ca69948fca9ad335a46b38dd926ba4ee28a4d38927814ea673093a924dd3bf66418fcb1dfa452493753a993fe306a8a4c23d26513a9e7258a110b9e4b74753914906ea4ea47b88515245e166c8794ea79422173c753918d260220cc1cc859b24b633fc917504b9f52412a87acfa921e93d5e7ab8cf09b6f36dc8434bf19f522fc294ccdb725313e5e7d48f969f133ea47ac8f88a6233d5c9884f6f9ede368a95ecdb725794ad66db92b4a7833d5c9e052e59f524b925fccdb717f244da850cbf9214133b67d48cec9f7f3efc6d150299eae40a29c3cdb717f24e1a7b1cf631f1145766db8bf922b935765fc8db7129a35726d9cfa91b4633b436490271f7d357642193869adf4c049158d6f1ab936b66d68db32101401e7d48ced0d92401c8138f949c973f2c6d98e4b1e094b866eb93b897f33ea45fc4db79b6e3ea67d48f57891e3d5c9708fe72446431c92a93c3249631e47fc8e591dfe399c63f8d511a963e0a7fccc7924963d5c9709223218e49549e18fe71ff2300485b8ca527623bfc615923f227e03ac8764ca59b46488c86392551eae4b8463c93c3180232947f3924121822f3c9868f82a763488c863925518f232947ab92e1278631fc9d890c098f3492c7ab92e12446431c92a93c31fce3c8c63c8f6d1cb23bfc7338cd91aa13db66d19223218e49547918c7924963d5c97093c31eda3f9c89d8ff91cda328c6009051185a30ac91f913f186e33949c38823216a3efc5f78e09272a4e049868ca1214a3cdc8608e5d24ba33ac93e8de0a16b399c0f090b4a0a33fe46008f2318f23d5c97093c31fce3bfc5f78e67216a4e541728ca120a1492e7ab92e12446431c92a93c31742492c6a58f82a4972e8491190c724aa3d5c9708f2318f2492c61780eb1c12398c09b8ec724dd30be91190c724aa2e847918e6d185e3f9c66c8eff1e0643147248b4d129a4bca600cf5725c21fd43818cea9cdb3c8c7ab92e127863fe45f7939519423cdc6758e6d0fea30025f7d22317dd492e6d18f5725c23f9c7ca924b1f7d431e863922317de324471d837520f203f47d091d2a0f33aec91750c7a49e0e1c91191d317dd32466d18ee51eae4b847f38f831ce2324479190c71f7e3bfc81386c919da3ea483c8da31fce431c7df90270d9233b47d48eff19223c8c7c18ee51eae4b846bb8f4d1b4632447918f5725c235dc7f390c71f7e409c3648ced24462fbc8e986951dfe3e0c7b68331195e3bac0c38d9b1912323c9488e58995f49246574f4d9e9a165c9c48bd7202e4b1c73c8ff917263c4481a8ceaa0f341e42f0895309063edc7a68bd7275639e47fc8509205e33ac45987871c12073486452499d6e4922863cc911e463d5c9708f831ce23b947338377218e440471f8c8b1f1232447918f5725c23e0c73883771e26241471f8e671dca440466990cb218e32a471d8d9b1e92488c2f084831e9a4f04676935f1f6e1b2489d8ff9115a3f2c6758f631e0a00b46da8e971eb1) (q (ReplayFast.packedGroup 5 0x342467686c9204e3e546b785b119de4ea462c8c5f18c2320c8b6914d1fa5419e7558d0920cd43168628db31a36350470690f517e244fc6ae937c9a83346c68c8e8519da1b246a08ce51066383487a9027227e3e549608c1b21de3d8c16e8ebb1c05377e6768ddf18352fc668c8bf121421b247ea913ea18b3a148628f231fba39f45d08ced0d92409c7df8d410df238547528a85169a10647ff9057274e3dc471b8c831eae1e4c50892371ffe264c7f08fe317063a9468d8d109c6f30dc7428e6b23763c1c4c98ba11e46306471b931b1d0a3f2c67686c9188a34b47318e571d9e15946eb8f631e0a053c8cd531ba2ba4af498d8fed1eae4e4489c8f869ee33a147558f71070e3a0c6868f23183238dc6b78fd30dea33bc98d8c57256a4ee496d842b1e9e33149768ff29a5b3a140cf8e7d19da1b2469650c59d0a3f7473e8ba119da1b248138f951f7e1be470a8ea5150a2d347ff8993218a3a1450c8e151ffe264c37c8b4d150a3a9463a8e7d19da1b249d38d2d2559431678190c518264e9c93691bb18ba49bc7b18e630f6e4ba46eb51bba3763a12937ce8518ea3b1c937526d9d0a31d46b78fd30ba63df43f2926d155e3862696cd2d1cc6395c6eb91431ec534b67428ec724d14ab67428d6f1fa6243c9564fdd9d563a145d08ebb1fba34347918c1919da1b247ea8e37204e3e547df8d2d1d06350437c91911d0a1be46a08ba119da1b248138f951e46306471b8e61129a431478189ff1b6e4e9c7e993911c963b447ce9271049215947b193291d32325c90d93391ee24f041958a2f0a2a4cc2768ced11a2e3a1467686c921b248ac0a892dd1ffe49c464b82491ec546468c892ef218a43bc2a98c811ec63f0464b9029274e20cc20c8f710be6056c6fd85151d1a3a9c7318ff71bae28442cd90091c46454432b91c09fef3a147558e831a1a37ec7e98ff72636388c62b87bf23113a9e742855317423c8c60c8e371d4e36dc7be8fd327223e749154ea7990231127cece851dee4d747ce8dd71d623a9a9d3cd411a1a366c9d38665030e3d9c8e8883308323dc48a88387263237cc8e44fdd9fba3b4468b8e851d8e4d345d08ced0d923f546819191218a1e349728bff17fa3aec8138f631f2a3efc64b8c5325de20cc7ff8f711d0e461478f81510a2a0e1c7238e6321b233bc9988c2722164f02681cba119da1b2468190271f29340e742894d1a0539ae7358e849da33b447424bf9916e29345fc4e859d0a3e2289ccd1b0f263aa480491390fee06d41cc8d11245d406667686c91faa2d4480c4e859a2e3a14075878b26213a167428db31e1e3a7c67288331a824b3c75d8d84a59f) (ReplayFast.packedGroup 4 0x3a1c7424fc198f63f0294ad0c5252a3a128eccce523b1346668c90a11c1931966328e849a37154c7424e11a18a31ec72f8e1099cb339434a4e0d99da346c7064ce599ca33b674290c519da1b2461b8ec71edd30de61b91bb0a06431461b91bb17422d3480c4c379d0a431461b8ced0d923b1c7b74c3798f630dc72f8c551cd63a148628ba11f9e3c8c60c8ef7234e351c3d392a91a8e366c4148bdb044e3e848948d91061a146c8e48d7b097234ba8d3d1a71e0e3b1c7039269265232ac663929922ca4af48ae824925722ff48b551a79cbe3a1463d8ef71a8e469c5a68d6f07d2318c2ae866125be431468b8d191d0a31547358e5f1d52366c67686c9204e3e541c68e8917fa41747819171030e11443c982492572394472a9226a34f40648624fcf9a2e3a148628ba119da1b248138f951d8e0e3494a8fcf16a2469a63dd0c518f63a1272fd0c51cbe3a1262acc55218b43146d990c519da1b2483390271f7d36ce6d98e850712401c7308ce50d2a493c6ef8c6513fe3c8c2818eab1dfa4e447428e4b1f9635146cd87a724e23a1477b935d22e609046eb5271a4e21594782830d1bee0fbc1779150a72346ec9c89271245615949948cc324363d3c7f593c11f0e2ed46cc4eab9a3634647358e851d5633945ed8389200e140c34a883323d6))) (q (ReplayFast.packedGroup 2 0x3f048148bf9218940a6814900723b22d348dd4c6599da3194743900707123832825cced1cbe3bdc8258ce5227e401c68c8ced1d8e4a5268ccf23169a46ec8ec90290712346468d8fc099db33b46ef500799da401a706cbf11c194d769ae8e8499cb2d44862517399ca45ca72fce851cbe31ec6224e879cbe) (q (ReplayFast.packedGroup 1 0x46ee8dd8fb322e5412e6328d45209633b472f8ef721ea44fc9c38e111dda45cc6b78f7d1d0935be2818d6e98cb3194791904b19da397c77b8e0d1a36) (ReplayFast.packedGroup 0 0x6768e5f1dee31946a2904b26ba4b74742535da6ba375c8dd850318c9)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2200040080062000000000000440000000040400000400000200 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2200040080062000000000000440000000040400000400000200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
    exact Bool.eq_false_iff.mpr (fun a => (j6.mp) (eq.mp a))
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
  have b78 : plus l z d 78 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 78 = true ↔ _s 13 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j11.mpr trivial)
  have b80 : plus l z d 80 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ _s 15 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j12.mpr trivial)
  have b81 : plus l z d 81 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 81 = true ↔ _s 16 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 16 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j8.mp) (eq.mp a))
  have b87 : plus l z d 87 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 87 = true ↔ _s 22 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j4.mpr trivial)
  have b93 : plus l z d 93 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 93 = true ↔ _s 28 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j5.mp) (eq.mp a))
  have b100 : plus l z d 100 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 100 = true ↔ _s 35 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 35 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j10.mpr trivial)
  have b102 : plus l z d 102 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 102 = true ↔ _s 37 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j9.mpr trivial)
  exact peel_all [9,34,58,66,102,106,157,161,162,175,186,201,205] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b29,b33,b51,b53,b78,b80,b81,b87,b93,b100,b102]) rfl
