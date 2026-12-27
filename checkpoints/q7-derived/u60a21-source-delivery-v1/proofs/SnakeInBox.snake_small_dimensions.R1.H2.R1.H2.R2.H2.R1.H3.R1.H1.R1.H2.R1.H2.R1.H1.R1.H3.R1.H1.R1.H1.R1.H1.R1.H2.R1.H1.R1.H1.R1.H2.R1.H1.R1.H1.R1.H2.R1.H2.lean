import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 139104127590573)) (leaf 4276533)) (.fork (.fork (leaf 49796268086) (leaf 4374835)) (leaf 61029942616163))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 123709622395033)) (leaf 124808194449539)) (.fork (.fork (leaf 53332689936415) (leaf 18144022454287)) (leaf 4538835)))) (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 112705109844037)) (leaf 615)) (.fork (.fork (leaf 47834058006599) (leaf 139104664461493)) (leaf 97318390243373))) (.fork (.fork (.fork (leaf 51809779796) (leaf 39058595863)) (leaf 51944013910)) (.fork (.fork (leaf 118208171548823) (leaf 138003542139035)) (leaf 130305886822477))))) (.fork (.fork (.fork (.fork (.fork (leaf 25841409253391) (leaf 812149115899473287231209766920)) (leaf 68727329169461)) (.fork (.fork (leaf 118208171532423) (leaf 130306155323469)) (leaf 57731273269289))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 648721082183211673325238550535)) (leaf 1084509830362490931464203714614)) (.fork (.fork (leaf 123709890896077) (leaf 4276569)) (leaf 140202699579551)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 26941189365801)) (leaf 53778831)) (.fork (.fork (leaf 827006209980988204657079271438) (leaf 112707257475149)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 109411541508227)) (leaf 140204578889919)) (.fork (leaf 136901614297269) (leaf 442032743119))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 24740957921293)) (leaf 4391247)) (.fork (.fork (leaf 70926889525313) (leaf 4325753)) (leaf 132506789159081))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 4555259)) (leaf 4358447)) (.fork (.fork (leaf 69823216672815) (leaf 58384705)) (leaf 698225385127853240133640929290)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 65428391780451)) (leaf 5014110)) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 1247920940039705221737177874552)) (leaf 57269049))) (.fork (.fork (.fork (leaf 4325659) (leaf 4407723)) (leaf 4358529)) (.fork (leaf 18143888236565) (leaf 1188499817268455153417690808416))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 668530540958600925356526526474)) (leaf 4424161)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 445120127705)) (leaf 139104127393965))) (.fork (.fork (.fork (leaf 16512198461460668643) (leaf 478275953455)) (leaf 45631544647683)) (.fork (.fork (leaf 4522431) (leaf 732911281978543932467369508872)) (leaf 4358465)))) (.fork (.fork (.fork (.fork (leaf 132507192058063) (leaf 4465183)) (leaf 46732801122309)) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 58039191)) (leaf 1168690358751333830316596461656))) (.fork (.fork (.fork (leaf 129207851573347) (leaf 140204444672215)) (leaf 1109271653573455062324326301760)) (.fork (leaf 46734143692805) (leaf 95110776053773))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 15, 23, 39, 71] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 113 117 125 (by decide) true) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 132506252353743)) (leaf 48933703852101)) (.fork (.fork (leaf 109411004637315) (leaf 87421577420827)) (leaf 112707257376845))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 4292929)) (leaf 139103322218701)) (.fork (.fork (leaf 57105189) (leaf 4374849)) (leaf 139103053717709)))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 1247918824308831417896466317432)) (leaf 66526426767385)) (.fork (.fork (leaf 53330676293661) (leaf 4522395)) (leaf 24740957888517))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 881482221023039860632889884708)) (leaf 53330676293649)) (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 4456849)) (leaf 18143888236557))))) (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 62127843418185)) (leaf 4391241)) (.fork (.fork (leaf 88521357598865) (leaf 53332287299657)) (leaf 106113677910169))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 140200686117023)) (leaf 106114751766673)) (.fork (.fork (leaf 99509359501333) (leaf 87421711769627)) (leaf 136903761928345)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 34638307647519)) (leaf 4407731)) (.fork (.fork (leaf 464852542219) (leaf 1010224360840251973481320742936)) (leaf 440690401997))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 1163730740281207899548793618518)) (leaf 56628003282983)) (.fork (leaf 583) (leaf 91818415939715))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 4334095)) (leaf 100615985488007)) (.fork (.fork (leaf 4588021) (leaf 43435608825863)) (leaf 140204444672231))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 4260151)) (leaf 443509318355)) (.fork (.fork (leaf 53332690018391) (leaf 110512261243017)) (leaf 4522493)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 4407687)) (leaf 4301323)) (.fork (.fork (leaf 141304358985951) (leaf 65427854876743)) (leaf 812149115899509319876720771140))) (.fork (.fork (.fork (leaf 57728185999399) (leaf 4588003)) (leaf 2431034422976244434814670925645829369170640906)) (.fork (leaf 58399683) (leaf 4407751))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 139104933028021)) (leaf 4227373)) (.fork (.fork (leaf 54663675) (leaf 136904835915945)) (leaf 4571535))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 101717107974297)) (leaf 4391289)) (.fork (.fork (leaf 4473255) (leaf 106115288703129)) (leaf 1158778375661147563935220793428)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 42951385169)) (leaf 58384717)) (.fork (.fork (leaf 4522451) (leaf 69827109511223)) (leaf 55024167))) (.fork (.fork (.fork (leaf 4571561) (leaf 43431850270727)) (leaf 58384743)) (.fork (leaf 140204713140347) (leaf 4391245))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 1 (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 20 [19, 28, 52] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (leavePort h 12 (sub (by decide)) [14, 15, 9, 5, 29, 45, 78, 79, 73, 69, 93, 109] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)) (by decide +kernel))⟩,(endC h 50 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 792339658304644129070137147424)) (leaf 37934560485379)) (.fork (.fork (leaf 134702591025205) (leaf 123709622460617)) (leaf 103915996749877))) (.fork (.fork (.fork (leaf 99516876496949) (leaf 4309323)) (leaf 98416693764227)) (.fork (.fork (leaf 53330676293663) (leaf 464584073995)) (leaf 452771472107)))) (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 133606166782051)) (leaf 434515632827)) (.fork (.fork (leaf 4571573) (leaf 141303956119769)) (leaf 4211047))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 51132727140421)) (leaf 629)) (.fork (.fork (leaf 437334549187) (leaf 4489665)) (leaf 4456863))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 787387293610801321311109300254)) (leaf 123709622493385)) (.fork (.fork (leaf 140202833862871) (leaf 141304224686305)) (leaf 123710025162911))) (.fork (.fork (.fork (leaf 88520954880137) (leaf 4227401)) (leaf 114912455172233)) (.fork (.fork (leaf 57613155) (leaf 51129505521691)) (leaf 138005152948451)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 119307817394313)) (leaf 827006209981051255601953816590)) (.fork (.fork (leaf 4473267) (leaf 86322064891931)) (leaf 55827081))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 4440477)) (leaf 4210959)) (.fork (leaf 56628540153895) (leaf 134702322573365))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 108, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(incC true 4 8 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27, 15, 63, 95] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [80, 68, 108] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 767577834835439091427274178582)) (leaf 4424149)) (.fork (.fork (leaf 44964896879) (leaf 4358445)) (leaf 871577492225609516479488393296))) (.fork (.fork (.fork (leaf 4227425) (leaf 135805324288227)) (leaf 4260193)) (.fork (.fork (leaf 44535523123217) (leaf 70927023824991)) (leaf 4342113)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 452637237995)) (leaf 53331750395977)) (.fork (.fork (leaf 444985893593) (leaf 138005018534011)) (leaf 35737416605713))) (.fork (.fork (.fork (leaf 56367819) (leaf 4358523)) (leaf 4473241)) (.fork (leaf 53331750035473) (leaf 478410187567))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 29140078338053)) (leaf 1044890913106887354177939357734)) (.fork (.fork (leaf 4374801) (leaf 140204578889967)) (leaf 125909315919971))) (.fork (.fork (.fork (leaf 4227393) (leaf 16084238292916330507)) (leaf 4588001)) (.fork (.fork (leaf 448207512287) (leaf 7129)) (leaf 4506023)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 48934106505287)) (leaf 132505178546321)) (.fork (.fork (leaf 4555179) (leaf 643)) (leaf 1109271653573446052925511303232))) (.fork (.fork (.fork (leaf 4424185) (leaf 1257824460501553204927940493436)) (leaf 95111044505643)) (.fork (leaf 4424105) (leaf 58384765))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 11 22 6 (by decide +kernel)),(limitC h true)⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 4 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 1119166712108022117865006071876)) (leaf 871577492225609516479488393248)) (.fork (.fork (leaf 57056031) (leaf 4538849)) (leaf 4210991))) (.fork (.fork (.fork (leaf 4489629) (leaf 132506252353741)) (leaf 4522397)) (.fork (.fork (leaf 4407767) (leaf 132506252353737)) (leaf 66526963769417)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 4243797)) (leaf 812149115899509316028228730888)) (.fork (.fork (leaf 123709622509781) (leaf 133606435217507)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 57285435) (leaf 95110776053797)) (leaf 39035280089091)) (.fork (.fork (leaf 141303956250817) (leaf 4555257)) (leaf 4571545))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 141304358985967)) (leaf 4309265)) (.fork (.fork (leaf 4325683) (leaf 140200686117047)) (leaf 136903762026697))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 931005867666333557035696324664)) (leaf 955748349207967563039883952259)) (.fork (.fork (leaf 4456905) (leaf 1105924)) (leaf 4391243)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 475188568873)) (leaf 52229017165851)) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 113810124972175)) (leaf 4522419))) (.fork (.fork (.fork (leaf 4538779) (leaf 45099130993)) (leaf 4596271)) (.fork (leaf 1223161534422098876556561989742) (leaf 4243813))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56628540203047) (leaf 26941055115281)) (leaf 35737953558581)) (.fork (.fork (leaf 4440533) (leaf 625)) (leaf 846815668756404478836625424406))) (.fork (.fork (.fork (leaf 4538837) (leaf 713101823203226734181090525200)) (leaf 4440573)) (.fork (.fork (leaf 25840603750407) (leaf 4292941)) (leaf 55777923)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 4538781)) (leaf 457066963705)) (.fork (.fork (leaf 647) (leaf 5021876)) (leaf 673482905652448238364382052360))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 53332690001999)) (leaf 931005867666333555936184696888)) (.fork (leaf 70927023611969) (leaf 871577492225609515379708264480))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 38521659407)) (leaf 55401045)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 649)) (leaf 4301323))) (.fork (.fork (.fork (leaf 4489723) (leaf 441898509007)) (leaf 4522491)) (.fork (.fork (leaf 70927023825015) (leaf 53975463)) (leaf 105015642742935)))) (.fork (.fork (.fork (.fork (leaf 53332555800661) (leaf 1138976170883411369896697168012)) (leaf 140204578857083)) (.fork (.fork (leaf 50601672770) (leaf 53332555702301)) (leaf 172))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 4489713)) (leaf 139105067163771)) (.fork (leaf 4473315) (leaf 4276531))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8, 32, 48, 80] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(monoC true 17 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [95, 83, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 4342033)) (leaf 91818818592899)) (.fork (.fork (leaf 4506083) (leaf 107212249784323)) (leaf 4571537))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 4342045)) (leaf 44535388905541)) (.fork (.fork (leaf 4456839) (leaf 140203907735783)) (leaf 61029808365607)))) (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 4407707)) (leaf 139103053652125)) (.fork (.fork (leaf 453979579121) (leaf 4571571)) (leaf 4309293))) (.fork (.fork (.fork (leaf 4588005) (leaf 78624276406403)) (leaf 87421443301511)) (.fork (.fork (leaf 631) (leaf 112705378295877)) (leaf 4243789))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 56335047)) (leaf 57449295)) (.fork (.fork (leaf 17043571204103) (leaf 105014032031887)) (leaf 25839664226311))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 141303956250849)) (leaf 35737953542169)) (.fork (.fork (leaf 4588017) (leaf 99517815234611)) (leaf 4424141)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 85218258280459)) (leaf 4506061)) (.fork (.fork (leaf 106113677861009) (leaf 141304358904033)) (leaf 15976151900248694787))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 35736342749209)) (leaf 136905372803301)) (.fork (leaf 112711552868493) (leaf 4440565))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩,(monoC true 26 8 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 747768376060085868192602603558) (leaf 69825364353055)) (leaf 473846227747)) (.fork (.fork (leaf 136901614280873) (leaf 103915728511021)) (leaf 56138415))) (.fork (.fork (.fork (leaf 460020114175) (leaf 4391293)) (leaf 119307280490633)) (.fork (.fork (leaf 443643552467) (leaf 34637770743847)) (leaf 1010224360840251973481186525208)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 128108474425541)) (leaf 4407759)) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 58384737)) (leaf 851768033450220264447797690392))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 139105067032699)) (leaf 66527500640329)) (.fork (leaf 138004481728715) (leaf 114912858316945))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 43354087511)) (leaf 732911281978543928618877485064)) (.fork (.fork (leaf 120407060602907) (leaf 58219437)) (leaf 463241732871))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 70927023743041)) (leaf 46843117578)) (.fork (.fork (leaf 129207986053219) (leaf 931005867666333557036501762104)) (leaf 4374825)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 118210990497927)) (leaf 54876693)) (.fork (.fork (leaf 58384725) (leaf 4211031)) (leaf 4489627))) (.fork (.fork (.fork (leaf 450892194535) (leaf 76424849481731)) (leaf 990414901474535384244131266576)) (.fork (leaf 935920755438411884356153589818) (leaf 4522489))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩,(incC true 28 56 10 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 68, 108] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(incC true 21 42 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(endC h 41 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 58384657)) (leaf 101715094462601)) (.fork (.fork (leaf 4407791) (leaf 127008827564131)) (leaf 4424093))) (.fork (.fork (.fork (leaf 59929625468997) (leaf 54712833)) (leaf 52822711)) (.fork (.fork (leaf 141304358969569) (leaf 54843921)) (leaf 88521357615255)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 226)) (leaf 35737416605737)) (.fork (.fork (leaf 851768033450251791294590943256) (leaf 1109271653573455062323789299776)) (leaf 1178595087991454503742496538716))) (.fork (.fork (.fork (leaf 114912723574861) (leaf 990405230067978467210733617168)) (leaf 822024830477183337389646970892)) (.fork (.fork (leaf 4210951) (leaf 140204577906811)) (leaf 4276553))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 125906229502117)) (leaf 86322065793051)) (.fork (.fork (leaf 67626206978075) (leaf 461630923525)) (leaf 106114751766697))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 985452865374135659451705769998)) (leaf 4456961)) (.fork (.fork (leaf 4432411) (leaf 4260113)) (leaf 18144022454295)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 1143923699357457876775989264462)) (leaf 99509627953173)) (.fork (.fork (leaf 48051224604) (leaf 4366867)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 4571523) (leaf 136904835670185)) (leaf 103915996995637)) (.fork (leaf 83022322917507) (leaf 466194883345))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 92] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 54] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 57252663)) (leaf 135801968320663)) (.fork (.fork (leaf 4424109) (leaf 454113813233)) (leaf 74225826193411))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 92919001391241)) (leaf 58006419)) (.fork (.fork (leaf 127007083520135) (leaf 112713163448397)) (leaf 4235779)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 53328528793617)) (leaf 54494462076)) (.fork (.fork (leaf 457201197817) (leaf 23641312026627)) (leaf 123709622067353))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 55237185)) (leaf 445254361817)) (.fork (leaf 140204578824383) (leaf 55990941))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4440499)) (leaf 4210967)) (.fork (.fork (leaf 4276601) (leaf 44535522664463)) (leaf 732911280207620468745741565960))) (.fork (.fork (.fork (leaf 58384681) (leaf 43891023967)) (leaf 58384685)) (.fork (.fork (leaf 4588027) (leaf 657)) (leaf 128108608643239)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 119310501748873)) (leaf 4489643)) (.fork (.fork (leaf 117111747322053) (leaf 123705863938201)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 139105067229307) (leaf 66524279136309)) (leaf 1054795642494563965795006758954)) (.fork (leaf 4555201) (leaf 4571551))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [83, 75, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4505999)) (leaf 747768374289135386171611070478)) (.fork (.fork (leaf 4325685) (leaf 16516702610843853027)) (leaf 123709890928845))) (.fork (.fork (.fork (leaf 601) (leaf 29139004497941)) (leaf 134702322458677)) (.fork (.fork (leaf 112707257344069) (leaf 4571583)) (leaf 69825498701855)))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 132506252353681)) (leaf 114912724033613)) (.fork (.fork (leaf 92918464454791) (leaf 34636696870927)) (leaf 4506085))) (.fork (.fork (.fork (leaf 42145980485) (leaf 466060649233)) (leaf 110512261111943)) (.fork (.fork (leaf 121509793800269) (leaf 55531042086981)) (leaf 757673105447744466510940487698))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 54319569)) (leaf 51129237069845)) (.fork (.fork (leaf 53565813) (leaf 4292891)) (leaf 4260129))) (.fork (.fork (.fork (leaf 52232104534087) (leaf 4522393)) (leaf 4530727)) (.fork (.fork (leaf 53332555767837) (leaf 4309321)) (leaf 68725987057741)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 4292961)) (leaf 123705863938193)) (.fork (.fork (leaf 4530727) (leaf 16516641038191779955)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 4243717)) (leaf 653)) (.fork (leaf 473577759523) (leaf 134702322065461))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 113 117 125 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 57 61 125 (by decide) false) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 53188935)) (leaf 52883652708)) (.fork (.fork (leaf 131406606491791) (leaf 114912724066501)) (leaf 69823350956087))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 100617327796375)) (leaf 69823350956063)) (.fork (.fork (leaf 58022805) (leaf 118207768879239)) (leaf 475322802985)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 69825498701903)) (leaf 99517413531813)) (.fork (.fork (leaf 44535388905489) (leaf 68727732084829)) (leaf 4260225))) (.fork (.fork (.fork (leaf 141302345441441) (leaf 65427989127267)) (leaf 673482905652376172523805573128)) (.fork (leaf 132505178595533) (leaf 140204578693311))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 66528440148023)) (leaf 72019286728707)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 70927023808609)) (leaf 792339655980340863884071403552))) (.fork (.fork (.fork (leaf 54696447) (leaf 84122774184073)) (leaf 4276521)) (.fork (.fork (leaf 123709085556881) (leaf 85218258296859)) (leaf 103915459813421)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 43433863553039)) (leaf 48934106603603)) (.fork (.fork (leaf 140204578660475) (leaf 53762445)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 58384741) (leaf 53286355050)) (leaf 4456953)) (.fork (leaf 130) (leaf 70925010083873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(monoC true 3 1 (by decide))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [111, 119, 71] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 128, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 4440549)) (leaf 35738356211759)) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 4227369)) (leaf 70926889394241))) (.fork (.fork (.fork (leaf 4276485) (leaf 72019286777859)) (leaf 4309253)) (.fork (.fork (leaf 4325729) (leaf 836910939368709853920291733522)) (leaf 26941189365777)))) (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 4473299)) (leaf 139100905971885)) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 55040553)) (leaf 132507191877809))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 1049828770395719859609753681960)) (leaf 752720740753933180650568089616)) (.fork (leaf 123709622509721) (leaf 4227345))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325721) (leaf 54628696190)) (leaf 80814775779332)) (.fork (.fork (leaf 107211712913411) (leaf 4260159)) (leaf 1129071441495734758279361364040))) (.fork (.fork (.fork (leaf 4292893) (leaf 4456951)) (leaf 136904835801289)) (.fork (.fork (leaf 464449839883) (leaf 4407695)) (leaf 4555199)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 4571565)) (leaf 1015176725534081272640691126410)) (.fork (.fork (leaf 137997233119323) (leaf 123710025113807)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 48453926946) (leaf 443375084243)) (leaf 4571547)) (.fork (leaf 4424129) (leaf 4424081))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 104, 88] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 24 [23, 20, 32, 8, 56, 88] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 3 (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 950815326183454880137596502112)) (leaf 437603017411)) (.fork (.fork (leaf 66527500754985) (leaf 92919001325703)) (leaf 4473301))) (.fork (.fork (.fork (leaf 455724622579) (leaf 53332555735117)) (leaf 69827243532351)) (.fork (.fork (leaf 122609976598687) (leaf 4489631)) (leaf 43085619283)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 4342021)) (leaf 645)) (.fork (.fork (leaf 55528894341157) (leaf 4505991)) (leaf 54335955))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 4374837)) (leaf 4399639)) (.fork (leaf 16079734143533146123) (leaf 35738221977645))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 4505987)) (leaf 4522421)) (.fork (.fork (leaf 4243837) (leaf 30239724216359)) (leaf 58384669))) (.fork (.fork (.fork (leaf 4325757) (leaf 1238016210762704572061983604852)) (leaf 4358525)) (.fork (.fork (leaf 4391271) (leaf 103916265447477)) (leaf 110512261177481)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 123708011454623)) (leaf 70926889607285)) (.fork (.fork (leaf 14844279480323) (leaf 99509896421429)) (leaf 4325717))) (.fork (.fork (.fork (leaf 4571585) (leaf 97318390276241)) (leaf 4325755)) (.fork (leaf 101716973494325) (leaf 1129071441200555326253214793800))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩,(incC true 4 8 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 463107498759)) (leaf 138003407855771)) (.fork (.fork (leaf 55531042021381) (leaf 119311307448473)) (leaf 4555235))) (.fork (.fork (.fork (leaf 57731273482311) (leaf 4407683)) (leaf 57731273482279)) (.fork (.fork (leaf 139103322218653) (leaf 4506057)) (leaf 125907840344261)))) (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 140203907735759)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 4473317) (leaf 123708011454617)) (leaf 4407803))) (.fork (.fork (.fork (leaf 56630687899719) (leaf 762606125262424593148619816980)) (leaf 47833655336967)) (.fork (.fork (leaf 95117218521101) (leaf 109410601984131)) (leaf 66528306044981))))) (.fork (.fork (.fork (.fork (.fork (leaf 70927023824959) (leaf 1010224359954776731096469012504)) (leaf 1228113899115955198964373258352)) (.fork (.fork (leaf 55614063) (leaf 67627817787491)) (leaf 455590388467))) (.fork (.fork (.fork (leaf 42817151055) (leaf 70926620958809)) (leaf 639)) (.fork (.fork (leaf 69827109511271) (leaf 141303419248833)) (leaf 53746059)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 136905775325399)) (leaf 29140078370853)) (.fork (.fork (leaf 136905641205941) (leaf 88521357615247)) (leaf 141304358985919))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 52642485)) (leaf 85214231765019)) (.fork (leaf 655) (leaf 56627600613383))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(monoC true 6 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 4555189)) (leaf 141302345244833)) (.fork (.fork (leaf 136905372803241) (leaf 72019286745091)) (leaf 119309428007063))) (.fork (.fork (.fork (leaf 16404050496141025379) (leaf 1158785629216065251710269030484)) (leaf 70926620958785)) (.fork (.fork (leaf 113809185431687) (leaf 141304224768237)) (leaf 62129722466349)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 50467438656)) (leaf 54303183)) (.fork (.fork (leaf 461496689413) (leaf 1049843277800703140339202981928)) (leaf 39033669476355))) (.fork (.fork (.fork (leaf 119310502109321) (leaf 841863304062557166928214507588)) (leaf 4342043)) (.fork (leaf 4260169) (leaf 54483429))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 4473271)) (leaf 54532587)) (.fork (.fork (leaf 130307497500845) (leaf 53331750395921)) (leaf 87421577486363))) (.fork (.fork (.fork (leaf 4243787) (leaf 140204578824415)) (leaf 4407743)) (.fork (.fork (leaf 4325697) (leaf 123709085573321)) (leaf 133606032564323)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 945862961526514563876414799934)) (leaf 129208120270947)) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 4268551)) (leaf 4538755))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 57990033)) (leaf 42336097181701)) (.fork (leaf 55073325) (leaf 139105066262651))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 92, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 57 49 113 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 4260217)) (leaf 136905372803273)) (.fork (.fork (leaf 112706183635021) (leaf 14844950634499)) (leaf 4456943))) (.fork (.fork (.fork (leaf 52828443) (leaf 127008962797667)) (leaf 965653078595662189055595044870)) (.fork (.fork (leaf 4374789) (leaf 125909316690019)) (leaf 53002939)))) (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 58384719)) (leaf 141304358772929)) (.fork (.fork (leaf 21441483431939) (leaf 56875785)) (leaf 41877512257))) (.fork (.fork (.fork (leaf 435992208065) (leaf 133605898084451)) (leaf 67627683438675)) (.fork (.fork (leaf 4407711) (leaf 95115071037483)) (leaf 128107668906121))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 1242968575345848894931856703606)) (leaf 132507057627309)) (.fork (.fork (leaf 57465681) (leaf 4424089)) (leaf 470758843163))) (.fork (.fork (.fork (leaf 470893077275) (leaf 1188499817268455151218130681952)) (leaf 53332555767885)) (.fork (.fork (leaf 136904298930329) (leaf 56515293)) (leaf 4440451)))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 54155709)) (leaf 68725718556749)) (.fork (.fork (leaf 99515801968661) (leaf 106115557138605)) (leaf 827006209390692394298373619726))) (.fork (.fork (.fork (leaf 99513654485029) (leaf 16408554645524209763)) (leaf 134705544077493)) (.fork (leaf 101716972740661) (leaf 121506840682651))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 68] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 57 49 113 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 87421577519247)) (leaf 455456154355)) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4555237)) (leaf 473980461859))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 4440541)) (leaf 1143928535060736335292688089166)) (.fork (.fork (leaf 4489725) (leaf 437468783299)) (leaf 34637770711055)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 432904823479)) (leaf 141304358985975)) (.fork (.fork (leaf 4391295) (leaf 117110136348821)) (leaf 4506089))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 85222151577731)) (leaf 1188499817268446144018875940960)) (.fork (leaf 53332287348809) (leaf 136904835899593))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 123708011454621)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 457335431929)) (leaf 54680061))) (.fork (.fork (.fork (leaf 4358521) (leaf 70925010280481)) (leaf 4407719)) (.fork (.fork (leaf 58384693) (leaf 871577492225609516479219892256)) (leaf 70927023825007)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 66524816023605)) (leaf 98)) (.fork (.fork (leaf 70926889607261) (leaf 138005287166179)) (leaf 4309291))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 1084509830141125496230477217846)) (leaf 250)) (.fork (leaf 4243835) (leaf 1228113899115955198964373520496))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 7] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(incC true 1 2 2 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 64, 16] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 25 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 4456929)) (leaf 4432411)) (.fork (.fork (leaf 40132468775) (leaf 61029808201775)) (leaf 599))) (.fork (.fork (.fork (leaf 69825498701911) (leaf 56695539)) (leaf 55253571)) (.fork (.fork (leaf 112713566101581) (leaf 29139004465157)) (leaf 14844413698051)))) (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 54893079)) (leaf 35736342732817)) (.fork (.fork (leaf 623) (leaf 4563499)) (leaf 56630151028807))) (.fork (.fork (.fork (leaf 105015642841239) (leaf 88521223397525)) (leaf 4210999)) (.fork (.fork (leaf 713101823203226734181224742928) (leaf 49259331630)) (leaf 141303956119745))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 113810124955783)) (leaf 80823433846787)) (.fork (.fork (leaf 970605443289473469417939566600) (leaf 136903762043093)) (leaf 53582199))) (.fork (.fork (.fork (leaf 53598585) (leaf 138004750229731)) (leaf 4342049)) (.fork (.fork (leaf 132503030833297) (leaf 1129071441495734758279226654792)) (leaf 106113677893785)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 460154348287)) (leaf 138005018599603)) (.fork (.fork (leaf 575) (leaf 68726792429613)) (leaf 4555191))) (.fork (.fork (.fork (leaf 53926305) (leaf 57072417)) (leaf 101717107974313)) (.fork (leaf 4211023) (leaf 39192829977))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(monoC true 14 6 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8, 32, 48, 80] (by decide)) (by decide +kernel)),(carry (missingC h 22 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(monoC true 24 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 84122371432583)) (leaf 66527500755017)) (.fork (.fork (leaf 35738356211743) (leaf 4292989)) (leaf 671))) (.fork (.fork (.fork (leaf 673) (leaf 100615985504407)) (leaf 45501833335)) (.fork (.fork (leaf 136905775308983) (leaf 135805726941411)) (leaf 681)))) (.fork (.fork (.fork (.fork (leaf 16512136888808595571) (leaf 134702322327605)) (leaf 135805189939383)) (.fork (.fork (leaf 4489679) (leaf 97318389293101)) (leaf 119311441764553))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 124807791796355)) (leaf 461765157637)) (.fork (leaf 1188499817268455153417153937504) (leaf 66526963769431))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 4538829)) (leaf 58384647)) (.fork (.fork (leaf 7194383321030331514884) (leaf 135804116164807)) (leaf 46440415236))) (.fork (.fork (.fork (leaf 4563499) (leaf 132506789388489)) (leaf 448073278175)) (.fork (.fork (leaf 4358441) (leaf 70926889590881)) (leaf 58384695)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 455858856691)) (leaf 137997233119347)) (.fork (.fork (leaf 4276565) (leaf 140202699514015)) (leaf 57731139264581))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 4522453)) (leaf 4391251)) (.fork (leaf 58384761) (leaf 437737251523))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 57 61 125 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩,(endC h 2 true (by decide))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(incC true 11 22 5 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(endC h 26 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(incC true 4 8 5 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 886434585716887172541300916262)) (leaf 665)) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 447939044063)) (leaf 1163737994057491022557568221270))) (.fork (.fork (.fork (leaf 467537224469) (leaf 137997233135739)) (leaf 57088803)) (.fork (.fork (leaf 56187573) (leaf 137997098901595)) (leaf 141304358969537)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 140204578791547)) (leaf 1010224360840251973481320841240)) (.fork (.fork (leaf 4210971) (leaf 990414902064898750246649167888)) (leaf 121510062301261))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 4473337)) (leaf 141304224555201)) (.fork (.fork (leaf 4292913) (leaf 4473257)) (leaf 56498907))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 66527500509225)) (leaf 1104319288879598739917588643902)) (.fork (.fork (leaf 123709622493337) (leaf 2163392811492445440261135065858036871672676356)) (leaf 4227357))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 53331750363153)) (leaf 4325661)) (.fork (.fork (leaf 120406926319643) (leaf 1188490447982663666200514658400)) (leaf 56711925)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 4210947)) (leaf 4587977)) (.fork (.fork (leaf 4292907) (leaf 443777786579)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 35738356146207)) (leaf 52231030431771)) (.fork (leaf 56908557) (leaf 1193447346517305449837751713954))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(incC true 11 22 4 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 23 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 21 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(monoC true 22 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 4587991)) (leaf 123710025162959)) (.fork (.fork (leaf 69827243728991) (leaf 767577834835439091427274276902)) (leaf 34637770743823))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 67627683438643)) (leaf 4587989)) (.fork (.fork (leaf 641) (leaf 1228113899115955198962762645616)) (leaf 106115691389111)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 467671458581)) (leaf 4456887)) (.fork (.fork (leaf 53795217) (leaf 121510330736797)) (leaf 106115691372703))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 40266702889)) (leaf 58383297)) (.fork (leaf 85214097530891) (leaf 44025258081))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 99513654517813)) (leaf 24740152582149)) (.fork (.fork (leaf 4292909) (leaf 85221748859011)) (leaf 1044890913106887354728030945318))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 30239321546759)) (leaf 1158785629363639204299945443412)) (.fork (.fork (leaf 4424133) (leaf 473711993635)) (leaf 42414448713)))) (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 4555249)) (leaf 4440531)) (.fork (.fork (leaf 99516339658901) (leaf 4588033)) (leaf 4571563))) (.fork (.fork (.fork (leaf 47832447049751) (leaf 123705863954585)) (leaf 95115071070253)) (.fork (leaf 4506001) (leaf 136904298930389))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 91, 115, 19] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 1104319288916514748262167855166)) (leaf 121506572230797)) (.fork (.fork (leaf 4538769) (leaf 4243741)) (leaf 452368769771))) (.fork (.fork (.fork (leaf 452503003883) (leaf 4424137)) (leaf 134705812644067)) (.fork (.fork (leaf 53008689) (leaf 120406926254107)) (leaf 117110136316053)))) (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 683387635040034771392100712452)) (leaf 4571527)) (.fork (.fork (leaf 42334217707533) (leaf 577)) (leaf 4268551))) (.fork (.fork (.fork (leaf 55450203) (leaf 708149458509379421723259224078)) (leaf 454248047345)) (.fork (.fork (leaf 110511187435657) (leaf 56924943)) (leaf 1228113899115955196763739390064))))) (.fork (.fork (.fork (.fork (.fork (leaf 56630687883271) (leaf 5014111)) (leaf 4243763)) (.fork (.fork (leaf 31339772813353) (leaf 851768033450251791294591041560)) (leaf 1084509830362490931463398277174))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 4374811)) (leaf 140202833862815)) (.fork (.fork (leaf 88521223381137) (leaf 119311441666201)) (leaf 69827109511255)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 1208304440340565946931072008296)) (leaf 66528440279095)) (.fork (.fork (leaf 57662313) (leaf 4473303)) (leaf 136904835915977))) (.fork (.fork (.fork (leaf 43756789853) (leaf 112705378295821)) (leaf 55958169)) (.fork (leaf 53959077) (leaf 57826173))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87, 79, 127, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [43, 51, 3] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 60, 12, 108] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(monoC true 7 4 (by decide)),(monoC true 28 9 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 41743278143)) (leaf 1059748007188411278803332268172)) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 4440571)) (leaf 136901614280857))) (.fork (.fork (.fork (leaf 26940249612303) (leaf 56629748359175)) (leaf 56171187)) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 1158785629363652716749034913876)) (leaf 460288582399)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 116008879808643)) (leaf 70926621122649)) (.fork (.fork (leaf 70927023349823) (leaf 72018481422339)) (leaf 141304224751809))) (.fork (.fork (.fork (leaf 4456857) (leaf 119311441764563)) (leaf 138004616012003)) (.fork (leaf 4538777) (leaf 931005867666333557036501631032))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 440556167885)) (leaf 4227449)) (.fork (.fork (leaf 56548065) (leaf 53332287348821)) (leaf 14844816416771))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 85214097530899)) (leaf 4260161)) (.fork (.fork (leaf 114908697059465) (leaf 4555255)) (leaf 132505178579089)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 66527500738633)) (leaf 4210987)) (.fork (.fork (leaf 44) (leaf 4555261)) (leaf 4276501))) (.fork (.fork (.fork (leaf 4374827) (leaf 4489645)) (leaf 55056939)) (.fork (leaf 4497955) (leaf 4456873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 24] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 104] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 4243757)) (leaf 101716973658265)) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 46574649350)) (leaf 53332287332425))) (.fork (.fork (.fork (leaf 4506095) (leaf 4309289)) (leaf 35736342749201)) (.fork (.fork (leaf 35737416622125) (leaf 737863646672391243276268879882)) (leaf 467805692693)))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 4506027)) (leaf 68726792233005)) (.fork (.fork (leaf 141304224751841) (leaf 46734412161093)) (leaf 110510650499207))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 451026428647)) (leaf 122608365592731)) (.fork (.fork (leaf 4227417) (leaf 841863304062557166928214392852)) (leaf 138004481728683))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 476665144109)) (leaf 56531679)) (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 673482905652448238364382052364)) (leaf 67626341195803))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 123709085573325)) (leaf 136904298930377)) (.fork (.fork (leaf 4374813) (leaf 140200551833759)) (leaf 4473289)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 136905775440055)) (leaf 4497955)) (.fork (.fork (leaf 127008828317795) (leaf 46173003905)) (leaf 123705863905425))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 56154801)) (leaf 99513654485013)) (.fork (leaf 4210975) (leaf 4456897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 141304224751857)) (leaf 635)) (.fork (.fork (leaf 846815668756404478286534066198) (leaf 42334217674757)) (leaf 4440493))) (.fork (.fork (.fork (leaf 4506029) (leaf 53385567)) (leaf 4555181)) (.fork (.fork (leaf 53823291506) (leaf 66528305913909)) (leaf 57731139051561)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 112706183602245)) (leaf 136905372803303)) (.fork (.fork (leaf 4522423) (leaf 4440501)) (leaf 56351433))) (.fork (.fork (.fork (leaf 476933612333) (leaf 134702859460661)) (leaf 114912858317001)) (.fork (leaf 747768376060085868192602570766) (leaf 106115288703145))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 51132995575837)) (leaf 56631493189671)) (.fork (.fork (leaf 1044890912811712427400822308902) (leaf 4571575)) (leaf 132505178595473))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 95118293082253)) (leaf 130304007577645)) (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 33538661785629)) (leaf 100615582834823)))) (.fork (.fork (.fork (.fork (leaf 4440491) (leaf 53614971)) (leaf 4227413)) (.fork (.fork (leaf 61029808365639) (leaf 57629541)) (leaf 58384727))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 140202833862863)) (leaf 841863303177095435342177665044)) (.fork (leaf 55530505150469) (leaf 470624609051))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 67, 115, 19] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(endC h 42 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 732911281978507899821858521096)) (leaf 85214231748619)) (.fork (.fork (leaf 138003407790235) (leaf 4211019)) (leaf 91819355463811))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 4456895)) (leaf 53332690001951)) (.fork (.fork (leaf 4571549) (leaf 47380054034)) (leaf 5021748)))) (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 4211027)) (leaf 122606352326811)) (.fork (.fork (leaf 53205321) (leaf 112706183602251)) (leaf 55433817))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 1109252612881106658073752371264)) (leaf 436126442177)) (.fork (.fork (leaf 68727597867061) (leaf 4407779)) (leaf 80823165411331))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 4456911)) (leaf 1129071441495703231432567619656)) (.fork (.fork (leaf 4424177) (leaf 16084304263614980227)) (leaf 4456945))) (.fork (.fork (.fork (leaf 4506097) (leaf 673482904471784551806394269704)) (leaf 123705863954577)) (.fork (.fork (leaf 4522497) (leaf 132507057823917)) (leaf 99513654485043)))) (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 679)) (leaf 57645927)) (.fork (.fork (leaf 4440475) (leaf 812149115899509319876720754696)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 66526963769429)) (leaf 53942691)) (.fork (leaf 99517816021045) (leaf 4587993))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 53328528777233)) (leaf 131407143526567)) (.fork (.fork (leaf 44535523156041) (leaf 4260199)) (leaf 53331750412365))) (.fork (.fork (.fork (leaf 54139323) (leaf 42280214599)) (leaf 87420906365063)) (.fork (.fork (leaf 4235779) (leaf 633)) (leaf 66528440164439)))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 123709890863261)) (leaf 58186665)) (.fork (.fork (leaf 58203051) (leaf 125908377215173)) (leaf 4243739))) (.fork (.fork (.fork (leaf 54352341) (leaf 50064736314)) (leaf 124802288115811)) (.fork (leaf 931005867408065628105368862776) (leaf 747768376060085868192602603534))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 827006209981051255601953849358)) (leaf 138004481663099)) (.fork (.fork (leaf 4489697) (leaf 15971647750865510403)) (leaf 4522465))) (.fork (.fork (.fork (leaf 4260137) (leaf 55974555)) (leaf 114912724066449)) (.fork (.fork (leaf 137997098901619) (leaf 136904835899561)) (leaf 141304224768245)))) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 1084492905179650891422031331382)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 95115071037453) (leaf 4440525)) (leaf 990414902064898750246649135120))) (.fork (.fork (.fork (leaf 122) (leaf 55630449)) (leaf 1049843277800734667185996464168)) (.fork (leaf 4555177) (leaf 64328208916533))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 55417431)) (leaf 56628003266567)) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 123709085556937)) (leaf 85218258313243))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 95118829920301)) (leaf 66526426865737)) (.fork (.fork (leaf 45636067449) (leaf 4571559)) (leaf 4456919)))) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 124808731320451)) (leaf 124801482793059)) (.fork (.fork (leaf 4473321) (leaf 137996964618331)) (leaf 122606218076311))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 26)) (leaf 123709622509769)) (.fork (leaf 76425118900227) (leaf 133))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 55810695)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 985462537371051437238592258062)) (leaf 69826438291503))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 127004935774343)) (leaf 120407194820635)) (.fork (.fork (leaf 29138736029701) (leaf 54499815)) (leaf 47245819920)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 846815668756404478836625522758)) (leaf 464718308107)) (.fork (.fork (leaf 4243795) (leaf 140204310323383)) (leaf 99513654550581))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 1143928535577249675704961974350)) (leaf 56892171)) (.fork (leaf 48856629288) (leaf 451160662759))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 3, 51] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 120406925860891)) (leaf 121509793341517)) (.fork (.fork (leaf 135805190037703) (leaf 53221707)) (leaf 69827243728959))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 1025081454921766890906921844766)) (leaf 43432789811215)) (.fork (.fork (leaf 128106594902153) (leaf 57432909)) (leaf 66524279119913)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 141304358969585)) (leaf 4505993)) (.fork (.fork (leaf 4587981) (leaf 53025075)) (leaf 4506063))) (.fork (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 139103322218709)) (leaf 66526426882133)) (.fork (leaf 132506789388457) (leaf 112711552966797))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 17044242358287)) (leaf 69825364418591)) (.fork (.fork (leaf 51407077454) (leaf 827006209981051255601953849414)) (leaf 72018749874179))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 57809787)) (leaf 121510330736837)) (.fork (.fork (leaf 52212482138) (leaf 585)) (leaf 53401953)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 132504104607917)) (leaf 688339999733990172990170652690)) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 4465183)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 4391269) (leaf 67626072694811)) (leaf 4596271)) (.fork (leaf 593) (leaf 817101480593356630685620125706))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 27, 43, 75] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x330c16a4da18e86173c576864b019625e46d04db79b6636bc4bc85cf01962f645ef8db585aa32fc3764daf8e8636ce1268937051e2afc6d88db3173e2e8c6d74db39b660c1c416893707120a3c5878099192215926d9c1130a2a270c6c38b9d142e322c6468565161e1c4c1c4882c9b632e845d28daf96b2361c50b8dad9166270a6d5c32d084a133a6d4c4c1078e04bc4268b5f0ce603a454e8107135d369e2608ccb198a2de401b86d11b4b1bb45ea82d49b4712242b24da18dda36646648b330aca0a3c04c4d9f852201ca6cdcab91b3536763878d9b908e12826cccd9917aa2f7416a8cc1161d36663768cbf198e0b545eb8b0e9b2f356c6b08d95896a319442e4d9398ce31ac6c8c4b51ab221726c7cd8f1a4e27b26c7c33718ce27b46ae84b49b1b2b846c5ca651b132da41d84d878f3e19aa6c2c7ad0be5360e1da85f29b03258c2f94d7f8b8217ca6bec1bb0be535ee53485f29af31b0c2f94d77856217ca6bac8590be535ce25985f29ae300fc2f94d6f964617ca6b6c76f0be535ae13c85f29ad317cc23781ee9acf17cc55481ee9acb17cc17681ee9ac717cc44d81ee9ac317cc27c81ee9abf17cc4d281ee9abb17cc2fc81ee9ab717cc0fa81ee9ab317cc1f881ee9aaf17cc26588949aab17cc06888949aa717cc57988949aa317cc3a488949a9f198437c4d4d84c61be26a5c8010df1352622986f89a8f01a437c4d45969e1be26a1c8950f2e17ca6a0c895074a17ca69fc895129617ca69ec8950b4e17ca69dc23f112934e621788949a6f2cac44a4d358eea2252699c929112934c645288949a5f141c44a4d2d8fb62252695c895132613ca694c89503c213ca693c895153213ca692c89505ae13ca691c895111213ca690c89509c613ca68fc895162613ca68ec8950ec613ca68dc89506ca13ca68cc895122613ca68bc5f3041e03d268ac5f3080603d2689c5f3003a03d2688c5f3170203d2687c895113e0fb2686c8950a020fb2685c89502020fb2684c89513560fb2683cad30df134161a586f89a0723fc37c4d018aa21be267fc1550df133f64fe86f899f7195437c4cf9884e1be267bc6f9007a0b9a67ac6f90eda0b9a679c6f9123e0b9a678c6f90aee0b9a677c6f902ee0b9a676c6f9144a0b9a675c6f90d020b9a674c59701e9339e0cb80f499cb291407a4ce38d3e03d2670c83301e9337e24780f499bb027c07a4cdb958603d266cc71501e9335e20380f499ab1f4c07a4cd3931603d2668c4dd01e9333e07a8b07133d333607a835b133d332e07a855f133d332607a8a11133d331e07a8663133d331607a8265133d330e07a8455133d330607a806b133d32fe07a8b51133d32f607a88a707d932ee07a850907d932e607a810507d932de07a89b307d932d63df86f899670f1437c4cb192ee1be2657c3ed039203d2656c3ed14f603d2655c3ed0d9e03d2654c11107d9329e4e083ec994b183c1f64ca384220fb2650c40507d9327e00f83ec993b2e0c1f64c9b8fa20fb264cc3d507d9325e4c283ec992b0fb4502800099270fb412e800099230fb42258000991f0fb40318000991b0fb43c7800099170fb41cf8000991314f40f74c878c7e07ba642c23b03dd320e02181ee99032ca40f74c7f8ee607ba63ec37903dd31ee55681ee98f30bcc0f74c7789fa07ba63ac1ef172a17ca639c1ef0fc617ca638c3e503dd31be0f78a9f0be531b60f782dd0be531ae0f784eb0be531a60f78b1b0be5319e0f7836f0be531960f7891b0be5318e0f7893b09e531860f7859309e5317e0f78a4309e5317624b82e698b702a41734c5995960b9a62bc72305cd315623b84f298a702242794c51956213ca627c70509e5313617b84f2989722842794c498a0613ca623c10309e531164d684f2988718042794c418dd613ca61fc4f3142a225261ec4f30cd2225261dc4f30b5e225261cc4f3093e225261bc1ef02ae267a61ac1ef13fe267a619c1ef0cae267a618c1ef04aa267a617cb7705cd30b635482e6985720e41734c29892a0b9a613c71d05cd309618b82e6984723041734c2185ce021437c4c1f85ce2aac37c4c1d8dfe0b9a60dc2e705de1be260cc2e701f61be260bc2e70bf61be260ac2e703ee1be2609c2e700121be2608c2e717261be2607c2e70fc21be2606c2e713321be2605c2e70bd21be2604c2e701d61be2603c4c305cd30162ed899e9807075c4cf4c01951a267a5ffc87f133d2ff626c899e97f703744cf4bf99602267a5fbc755133d2fd6226899e97e72d244cf4bf18f22267a5f7c3a1133d2fb64cf883f01e92fae4cf80a701e92fa64cf8ac901e92f9e390899e97cb267c46280f497c7267c09080f497c3267c30f80f497bf267c20780f497bb267c01480f497b7267c5b680f497b3267c1dd80f497af267c4b380f497ab267c2e180f497a7267c2b0800097a3267c0b28000979f267c5098000979b267c333800097970b9c1c186f8979306241734bc7946e0b9a5e2c69105cd2f0e14382e6978320841734bbf88f60b9a5dec001011e267a5ddc001156a267a5dcc0010e16267a5dbc00105fa267a5dac59900012ece351800097630a4c0004baf881200025d6c00113ca0fb25d5c0010c6a0fb25d4c23300012e9e000891d07d92e960008a2307d92e8e000867f07d92e86000846d07d92e7e000808107d92e760008aa707d9) (q (ReplayFast.packedGroup 6 0x2a747a1c84d01d219cc5af4f419176177a6c7c25302a6363c2674f3f846a33e2792c08d16963c9440e4f3d8de23cee58a82711e731e8c2518dae9e6f2d6450b4f359a4e27b2799ceaf0a6221345af867301d22a74083881f0486190c347850b11520f8c2f3888b09ca24540b6846300ee06bc35e8adb064a00dc3e084c115da052c3258d99147e36c45878b33051e3bbc17c4f318302022c52a84b91e5f275c4b74f2d8bb207c2795cdeb1cfe383c794cb61189219d2793ce7f0ba2383c33a4f2591c20d62791cecf0fad3c8674585e30d16210278fc3e713f13c762a6814e9de332cc7784f1b9c5e07aa78cc82302d604e278bc9af040222a44cb4f0d9e1a2e7450b85151b6e14c44268b5f0ce603a454e8107135d3c5663984729e2738c468f83dd0fae0d5457f89030c6e389c6558caf19f13c462f78c9b05c53c3e0d58bf905493c366c389c3022636dc298884d16be19cc0748a9d020e26ba785cebd161d3c2642689af16be041c3398a9d01d13c1e64585649e0b192c43382d49e070aa4780cb5f0ce603a454e8eff820e26ba764cec917353bf674a82f5140638ac0bd4efb82a2034c6684ef99dc627e277bca8b10d53bd6062840b07d13bce1fa816b1431368e72d899c9b632e9c6d18db09b330f1c3bf843d0c962bb443387c11b313bc63b381e29ddf323c6498db89ddb2a2c1034eeb9966153c1b68ee91dae0b62774ccb31a9e14441b688f89dcf3b5c47c4ee59bc6304c5e48c2f17d219f403f812704be22dc6ee4ee387ce2e6a770c8e115dd3b7e0a7854d0cdd3b7610b89c915fe202c2d94edb8816129276cca8b07e93b5e57788e117213b562ec86049da71d9c47c4ed186b23b3e47082389d9b08e447085ec9d971d5c764c3e700293b1e1fd854d00193b165cd8ec387ce2e226decc9519262c3c5d38bdd1b6215946de84891b3228fc3e08ec10efd370e5ea8bd70dda2c3c3e08dc29d832bb43254ebf9b66173c29881dc9d7b2ccc1474daf83ba27740e58dae9b971a846e54d8f93da349c6ae8d631b1e3ac442e8c6518d63aea6c7c7c70a6a0abc360832d084a363a75dc4b5066e362475cc32d08493ade758885c9d6b0abc1968425099e11143298af713da2dec6ae8eb38a6a1b0425a4eb196d21ea26c4cd89036d362e6c580ba9d5f25e46d74db3819636ca756c79f14b53aae05c8ad69d531cac18f4ea7919e14aa752c12b13b13a8e31582289d43106c0194e9f96ea1eea74ec3c312e93a6e2e681c69d3329e43664e978572219274ac4bd01913a4e574873c9d230cec4784e8f8a86050a746c43700993a2e597877a9d130e144974e878b120632742ca390d253a0e14588269d03120404a4e7f821a26ea73ec60b041539ee1ff80189cf32dfc3e54e7787a2260273aca870db939ce16588789ce3174c6cd4e6f839e366a736ca811b3539ae36a8d9a9cd30b0c6cd4e6790e2366a732c79f1031398e6cd849d0df139866cd80b50df1341e6838d9a9cbf189c6cd4e5d844a366a72dc4171b3539660178d9a9caf2dc46cd4e558f6e366a729c3c11b3539464b88d9a9c9f172c6cd4e4d8386366a725c2ff1b3539266cd88ab1b39391e6cd850d1b3939166cd81091b39390e6cd89b71b3939066cd86091b3938fe6cd82091b3938f66cd83fd1b3938ee6cd80171b3938e66cd8b7d1b3938de6cd87c91b3938d66cd83cf1b3938ce6cd85d51b3938c66cd88550df138be6cd84ad0df138b65598d9a9c571c1c6cd4e2985f6366a713c79f0ab20fb2712c7ef1b39388e2208d9c9c4301546ce4e1f966e367270ec7831b39386e1c78d9c9c33367401a82e6985f30bc6ce4e179b3a1ef41734e158e7e3672709c8f31b3938462a28d9c9c1f05146ce4e0d93ea3672705c2471b39382621c8d9c9c0f366c3e68d9c9c0b366c1e98d9c9c07260c6ce4e019b3a175c6cd4dff9b3a074c6cd4dfd9b3a1b7c6cd4dfb9b3a21ec6cd4df99b3613546ce4df79b3a03646cd4df59b3a2bf46cd4df39b3a1d3c6cd4df19b3a0d446cd4def9b3a2d146cd4ded9b3a0af41734deb9b3a21a41734c07980e36726f4cd9d05a6366a6f3c4e11b3937960728d9c9bc72c2c6ce4de186be36726efc90d1b3937763cf821a9bb72ba439e80ee9bb3366c6ce872b09aa175c18f886d0f4d375e39c85c70c4a211415189d7030225bc50184b9011536a66d4814a9bab23ac17c4dd388e612d26e4c0151b7f0f9c2d44d8d9b1a36245b4803b0c660cb419b82af036e1ea46c94dbd878e32546498c8f1b7a219c587864b174e36c43bf8dbf0ac9374669489ed0eb6177c6e78d2b0ca6133c6e88d8916d236346958d1f055e06dc6e287a906fe364c26f833707b618cc1638153033237226e8c32d084a30ec19b4dc98e2e37226e7cd1f0d42372a6e6c2b910ca342c68789d09b9722ec6e4cc39085937166c48b6918da31a415781b70f5236426e3cdb317c62f845ed8dc717c22f6c6de82d5197e330c6e286ec9b8f2c3c6608cc705aa1bb43e080ca9b8b36e43e0828f1b872bb46e0c64b166536fe51f84889b7b36cc1e380cb10ce1f0432586ed166633241478db89b772a1c36e82d89b732afc6dc8b9d173e285c2b280990a2936e66c389c3022622cc04c8a17174615926d0cd8916d20abc0db87a91b2d36de6d78db31b6e173c576864b12f2032c6cc8b33051e02646d0856517aa) (ReplayFast.packedGroup 6 0x41965ec8bdf1b6a04bc4268b5f0ce603a454e8107135d418e027858f032636c421e8b0e9def33e447c8ef70a6d373e350851b07b6038c13381a9063600b436489ef11d6217c17c87b51b9e149c2ef86b70eb6115a830c1130a2a270c50b8b9d1b0d417e75a8d97a0323ada6c9cd931b2d41764188458a0b7190c142505996be213282bcc3d1cfe37ac5b0816f15c627343ec8ddd1c02264282ac8a9064a414e2f38f4f9e9e1af2828ce8b1696327432e4db5878e2bb443387c11b693ca673f8c071e51413e73f8c07047a38541394fab9c621c0c0464fdb9fb63eac6e7504d9a0e3a144c74eb99a1a34246a7871111f137166378dc51d720cda6e0c2430d1d370e6478f0d03b936666678ccd199633141e38d991b8628fc16a8db110ce3704587504b80f637ec4ac4d959aca357c6c4c2af1b123ac46ca50499cea04fc45a894e9e8b041c7a250479e7a26ba822c54d07f5410e6d985cf0a620772764cec91339410649a8da29b3f30bc7428c251c26148c6cf503f89de38fc550503d9d0a385c5fe8c050cd940ee73f8935068e40ca81ace851c2e40d281cc0a31a9239d46498c8f07ba00341aa82cd16ba0fec0a78a9b167639cc4418a5ea06f32d47308be91cf622d402288af1c52085a81ac9c51c2219b2819ce2f133a3b246dd4ecba0463b2c6dd4eed87ea3bb46dd50319d2a343c6848f5716b63e2e7c58238a05f39f4234502d9cea309c32281aaa05728d44515029855e1cb2813c1c112be2a8a812cd070dd2059c4c750239a12342c13050219cc614446a789e8a03f0d545c78d2ca03b341c249895103b5406e0d78ada9ecf0f9c4cd4dd586fe368413381a9063600b436489ef1baa217c6e88f66a03335646b08d631b5712d46d58336a02f2e7c746501588b220c41b14f1f9e3e266a809c2f520022d2c808cf8912993f6e6958c3b066d3f7e5418e851a0e2d0c7ed8fdea01f13942b5500d9e3a0032805c5311d5e1bb278ccf191c9540266df8b88a00f00ac3818b4a9f5b30e47d64fdd9d0a341c2cd85111fb93cd679a8c651d69401633c82ea9f9f07047e74f879ad227b46b386531f0e133a7b9c4e51ee60f7a801c40b01893e1e6b28f86a00338ac50187249f0f3e1c6328c6710ba0cdc7588f4d884a0abc1964f879f0e3d327ffca031eb53ff67118b969ff316ec7fc4ffb8a6a12bc7fcc6c112c236527fbc9fb12022b427a9cc3b18723d4a7fac84502493fce197800b18e13fc64e585de9fdf341c7428651131d3f2e6848d0b0ff93cd66cb84cf088a194c57b8f3513da3f2c19b4fed8e063f4a7f5ce95172d3fa62ec81fc9fcf161c4514fe59b9e177a7b6cf6d05f13f8e75388529fc31adc465827e9f033e044f64fdf96862a0c2d94fdd8b663f6e77986e89fb326bc45485e69faf02fc25a8d890e593f5603a842316b53f4e73487b31e493f464118e4a9f9f0cd40324fcd8c7a0f9c0664fcb96f6358c7e4c53510ba3f1e4b084ae9b2f16ec157832d0f8e109429a8337095e1b044b08d969f5b146c6c786a1085a346c68e8fac9f4f3ad4350851b07b61d6c26f85df06fe272c7d388349f3f3a547cf4f3d8c0e3cf279dc1e51e753ce650d8f389b1b36340104daf855236ba6d0cda105a1363e6c787169f8b1d5c1f3826e9f433e844f14fc395ee2dec19b4f539a3e34a4695842d13da0cdc08d8b7b106a2bdc3fb4f0184861a3c28583e31116245423185b51e023d4c192881f0c96190c17c8eef1d7a36f27e0c0030a9a1f927dfc2f91f7b190c40f4fbb9aa235541bb4fb99cc6353c73789e91dfa0ccc7dbc3e70c793ed672d8a8319f61c944ce8fb3929a3ec62a6800299033a7c3dc8c81044d3ebe252840b08c13eb619b89ed1f5710947c04fa99f2e3d6a7d3cd5f1ace35a425a833713da1b043fb853516f62bda7b6c4571ed93e964b784b89efb3df440e4fa38b56232a7d0c85d12c2215a7cfcc5f18c200127cec0df1f3705ac1f74f999c5639c40588377165a3e5e7498cbc9e033c046d74f9587ce1d5a7c3cc6b1abe35946b484b510ba3e1c4f64d938b7612bc36089611b25364629a84af0d8225846c84f93859a1cc2792ce311e493a3674687fe9f1b2abc7c64f8587ce2b1a75aceb5066e356c79a86531f0a12d27c8c3250f813d366b38f4d066d3e3e2d585269f1b38c4738896b1e493e2e470880a9ebf1ed47af4f039e0636ba7c4c2cd16053e1e75886531f0b1b0426785350f8d3e0e3fb88349f03133c3294eff9dfe2a727bfce6313d13df6470864e9e07368c78183de9b4738bc6d14f7b88c23de620583189eef0c940b68f7580ee1af27b9c16d1ee301dc5304d9d9d0236726cdcb0916a5367624188291b3a05646cd4f6f9d2e08da6d0cb871b1b0c446c7c1991b1e0b1c01d8d8d1b420cb27adc0c112de3d6c4eb4f6d8d6e04f42938f6b8f6a217a7b4c4c1078e0c947a8cf510d793d9e3da84571ecb1adc2934f639e3e1d5a7b0c7b508263d7a6e5cdcb131a01127afc2b50115362e2128d8b017d3d7654588fa9eb71adc52a852703021ed47ab82b505ea022a7acc5d90f313d5e5938e490ee13d5644589149ea72bb42e7853114c23d4603b89af02da22a42f384e49e9f13940b680769e9b357c6b484b51b5727b46c48dab0ca53c0678082a89e97398c6838256997b32f46878d151aaa07e27a4c11b15253d1e6df826e9e8b))) (q (q (ReplayFast.packedGroup 6 0x25bc0608243146a263402290ab214a335481b8cd71d361a3c15184af197e323c8308db71dde0a3c64a8c93215e370c0608243146a1a3c64790611b6e3bbc1478c95192616ec7588b21154a21744d788a90bce13940b681dd00ee14c47b48f331e021af40a586ed064a418c6de8b330c9641ac85450af8d8212d4632885d135e25844548b210fd2179c272816d03ba01dc2988f691e663c0435e814b0dda0c948318dbd1666192c83590af1cae4272857c9af1c323a6c4518309215e305c78a8e2315760602857c68f115221345af85e709ca15ac22f89db171542b61848c2d08be3014853506b983e33fc6828d0307be1d7c83588a2a15342a472b909ca1531c346e180c1048628d440f804b0972228c70b83090a5a117c20c8031101230b474c8a511d2242143af808b0efa3b2a84ece850dd140de81b861d16d6427281bc4b50d823ac442e8a6d0772427645180bf1a06396437450a5a14a42ac6e1881f00961ce42e3862501661e6c66290a106fe0d7469489ed1b120cb47ed898d008a177c5848b53108a275c4b780c1048628d45498f530e5a34ac6b5868306aa0f74730909d1b86090c51a8f530a6a398475886c1096a18745b588a3017e340c72c874b0dd1427642e8a6d077202fc4518e591a061d2c37450a59b86207c02587390b8e1894059879b198a42841bf835d1a5227b46c4832d1fb6263402285df16122d4c42289d712de03041518a931ea614d46958d6b0d060d542148745214a4274121868f1ea614d465f8eef192a324c63284b5135e1b042dd8aa503ba3da4799814b0dda418c38690a70ebe32c4769509d90ba3ac46e986c118ba12d2769cd0d1a123b4a851cd0f1a1206047168e6b0af5374e2578d0f1a123ac44b086c10fd212d470c8f151c0e388c0c08e2d0af542ae7558dc3103e012c39c85c70c4a02cc3cd8cc521420dfc1ae8d2913da36241968fdb131a01142ef8b0916a621144eb896f0182090c34784b905462a4c7a9872d0a6a34ac6b5868306aa10a448386151cc232fc5f48eef192a324c8558eab1b86207c02587390b8e1894059879b198a42841bf835d1a5227b46c4832d1fb6263402285df16122d4c42289d712de12e406082a315263d4c3968535095e34ac6b5868306aa241c3ee8cbf1d36335466b8abb0302374c121868f1ea614d47778c951926319425a89af0d8216ec55281dd1ed23ccc0a586ed20c61c3474d8eab0d36428c74c86290952298c045875f11ea34146dd4dd390ba3ac44b086c10fd212d470c8e2318ba374a855d0a52156370c40f804b0e72171c31280b30f363314850837f06ba2a4c69489ed1b120cb46958f530a6a3ac436084b503ba3f6c2ef8b0916a621144eb896f0182090c34789af1152179c272816d00ee1af419283c71dde0a3c6de8b330c96219c7b48c93192a052c8318e19095e25843f48b211d5628d44c6872d1ad61a0c1aa87450c2a2fa46868d09196a352447c8c5d0ece42746e9875f114637ec81b8c2d00e542ae42e8c65096a26bc36085bb154a07747b48f3302961bb4831870d214e1d7c65890ab1cf642a2855ceab1a1e342401884191d223a648518f57030142a67148216a14f22d45318030a14b370c40f804b0e72171c31280b30f363314850837f06ba34a44f68d89065a3f6c4c680450bbe2c245a9884513ae25bc06082430d1e0a8c5498f530a6a34ac6b5868306aa10a430a8e61197e2fa47778d0f1a123254649874d127a154c25a81810d823d5c71685bb1d623a64552885d135e07747b48f3302961bb4831870d16e639ec45a821719621d7a851ceab1a1634248518617139e022c05f80af0cb9428e6858d090c5212a4531808b04c20e1c3af50a1997e31a425a8dc3103e012c39c85c70c4a02cc3cd8c6d135e21748508eb115261b0429a8f52a14333146618cc112160d745a9837f108a2f840ee89d70dda25bc0608f32a13f3a546878d0902b639ac4914fad98763eb2764ce7f1c5e39d47648994a13b3aac70c8399168602fc0228e1b0e9a3c5284dc70907c5426660d8c1702ea01fc6f58f291bf2377282fcc6f18da31a482f509797422e7c3ce832f05362f9a84ace811475424e755883c9b6736cc16a4da59cf20a8283ecc3d1bd637ec83e4f7d9c2e04b4612826c9f5705c47d58f7d07213abe75485b9188a1e9a781cc8f05f2190c40f81dd1e023c0c51e83dea087410c0ee85311d5e1bb45ea874b05a93afe0ee8ccb198a14c475f8eaf1b493cee0838f3aa1233aa47008df916c932f674989a71979423e7ae8206a11b2fa412f508b9a22345c47c5089908638f456850879cf60142842c84d16be19cc0748a9d020e1a3c51a88a91146179c7078f7298af30dc6188c570bc61652841cb330d31420650f8fab103a2384381907f86b2414283ec9911bf207fc6ee85bd062541ee5718817183941e650e856d065e12c414d891104da01cc5fd8bf117cd41de33c856ca0eb15b433c8910a0e727ec495849aa0e3242c5a9506f908a275a836cc0704e541ae70b8e0f00e6145c2458db49b17362c19b50698f3e092a82ace611c5232d44578216a06f36d481b82d49e5f03044228f2e9b8f1d6c22b86b70a4e1ed442f8d6517560be409e81dd0d1e3c3440f8643018225bc4eb884516a62c241bf8dc720aa26ba833ce8f1a16343419350419cfe4102769cd491da5) (ReplayFast.packedGroup 6 0x291a8a5ce990529452674c819a9d033a040a0514797d624fa8a2ce75129d450e74089f2a2833a04323513f9d5216e289ece950af544ee7308216a2733aa444851379d2a248a89ace9502f544ce74a8376a2633a7c3d0512f9d3e254a896ce79093544ae73c80b0a2533a7c2d951279d3e2d6a892ce9713a1448e74b861aa2433a5c08f511f9d2e087a88ece8b089d446e7458b4aa2333a2c13051179d16019288ace790e49444e745865c97572eac28951119d522d92887cc3f10354436740818ea2173aa437a51099d5203c2883ce990dc1441674f8b72a2073a7c11351019d3e18a287fce9f083143f674a81f2a1f73aa41d750f99d521e9a87bce8b015943d67458498a1e73a2c56750f19d160a72877ce0712f943b674784c8a1d73a7c3dc50e99d3e00c2873ce750549439674586b0a1c73a2c42050e1987a264286fce7514ad43765d58940a1b72fac4c350d99cea16b286bce750d71435673a81aaa1a731d447150d19d1e1b4a867ce8f14fd433674782c0a1973a3c43750c99c620232863ce8b0ff943167528058a18739d40f150af9c2e42ba860ccad1ce6255284ecd0721393df67428f7ca17f30ac794508d985e4232836ce7f20d93fbe72b8fee9f973a2c7e550239d16408a812ce8520493d2e7558f4a9e5730ac7954da39cfe368a7ddce951f753d5e74a8f56a07f3aa481f50bd9cf242226eecdeb1bb93c5670c8f14a0973aa482550bb9d2a268c70085f6a173308c2e8904ea08333f48204fa798763e9a7edcfdb08b942de85b90b9112a28342f950b9a17207bc56685f2a17313cc0918894a16f42dc85c84f313a6225285cc1ef015617ca85bc89502c217ca85ace95186230d41f08de70bed42ce6838e57213942c675283909def3bdc72390209def398c6948c931a1a34246a78ee906da32cc28882bf1dee17fc60486fb0be93e4e0c08a5513ad40866398d0d1a123ba48108f93098941ae2a686bea15339e4377801507f60f9c2a685a90cde2b4467189529b7b3a5454b851f172d3c066398e63047218f447083e70fae0ccc84e8cf113d142be7428073054e19b2829cea1118d427e715909e9b6b36c43258db5064a07727bbce8111dd36666828767196636ea6d3ce810a813bee6828b890dca32546498d0707323bec84e4fbd9e8a207c4d782430c861a3c7de8da711520a3c0a585e71b3213947bb81dc9d873b0c4cd4da7935e369c454905311a5335e1f38862a06b276c6129034a10b16044eb88031089428e6608cc31b763b2c3ee8c7b9c4e102c48150a58fba2e4420588e1134218dc67c8caf181217d2830ce8f02612e8e7d58d031a0e05c44b58ea50e0635347188d1b181e2f2c5d180a307220d142ff88dd0df641825d1cd071a062e8c5e58c0f1a9a38c468e8d1b1ad61a0c2bc840b0a9a08d444b906199f23cde65785f497472f2c6078d4d1c62346c6678d111a2e422c77b82bf0bfe1bec2fa4fab9a0625ac7528d4d187a39b40ce8faa9e0f1c4c18385151e0e2e8c5cf8f369e0f3c1c830501b91162454231901a9e6700b418d8d9583523eb61338da19b42038c1ed8fad065a365428d8f330d413cf679e89ae9c230f6c26f4f45935e3d1475f4dd38f36418e0598dd58c4a411e2e387391b5b36b423c90469b9f061c7b4cf691b9e417c6ea4f33a0be0dfa7b4cf871b9d36b6025881f086636b2786cf0d103e190c64a82f89b6f07746468db69e1b07746468f0c9b5b370c17c4d938f8e364c29a4fbd9dde0be25d6cbad1f7a36b25d6cc9305f13af60ee8c8b1b6f41842988db69b5b07746458f0c9b0f36b46c350659d6241943254eb19d623af45d68b9f20a93ac65d38fdb161d41565ac8db89fb73f6c82a80f5149e0fb282ad055133e25a407a5055800229bc1f64fdb9fb6415400086c507d941564cf83bd01e93f6e07a81a507d93626740832114753fe66118e7f180e29f470586749ea73a841a98901118d428675482e09b633bbc1478c9519261dfc5998a3f1b622c3a855cd291a5633146b58683144e0d5457f890f215642844398e8507ba398465f8b431a06427454a873b1d06116a850d0ab1b86207c02587390b8e1894059879b198a42841bf835d15263d4c29a8ff90fd20fac59088151a5227b46c4832d1fb6177c5848b53108a275c4b780c1048628d4347812505461cb46958d6b0d060d540f4846108520fa430a8a53197e323c8308db71dde325464988a320aa370c1218a3511461a3c7a98535197e3bbc64a8c931d621b0425a89af03ba3da4799814b0dda418c6e98eab004e38426e9cf530a6a3ac436084b51c2e374c62e90a49ba73d4c29a8eb10d8212d46878d0918ba374c63d84d30302428c7ab80bf1d32384c757505590ba26bc0ee85311ed23ccc0a586ed20c641546e18a3511463aac0de8e10a0ab415470980bf128a384c84280bea0ab14b470b8be9101239ec82a5037991e41846db853103b9384605f88af15ea0d4c74f87a10b662b74748888d04fe1d7c29f8517185a2f0c52b50858d1e22a44268b5f0ce603a44cb8e051c1e42147088e091c5e33fc11185ef04020d4c7148af5207e10d424d50a59d36043c78a8e2303013fe67fc84aea15734ac7308d29198a35ac341835507ba27b46e1881f00961ce42e3862501661e6c850837f06ba2a4c7a985351b121cb41968fdb0bbe2c245a9884513ae)) (q (ReplayFast.packedGroup 6 0x44ea95ecbe90a3244ea844c2511cf220ac2c2908898af21445e38c56a04f38bc73f858d204d407674288fd20393c9e6038c291e4d3ee663987111f713f8e6a98fe2a577354c75381b2a5733a2468581bea56f301c73f8464a56b301c73f880ea567301c73f8b609d1b30dc74652b19d062122957ce9b1a221a52956ce171d0a2022955ce171d0a01ca954ce171d0a117a953cc071cfe2d82952cc071cfe19d2951ce171d0a09b2950ce171d0a19b294fce7d04ed4a767428d070bc14a6e7428d0715294a66741845aa52f3a0c40352959d0a341c0ed52939d4634fc1ec52919ce632b452f528f9c5e39fc4ce4f1b9cfe3c6a946ce2f1cfe2a8a788ce7f1c5e3c42945ce7f1c5e0b8a944ce7f1c5e17ba778cd051cea3bc2749ce9317a62c72943c0710aca285c3bf91769bb72f4c6ed4e659d0e34247325017986e405a864cc3d02d628cc8645285987a153434690c8a50730f41f382832191403e61e88e1103a43227b8cc3d030a43226e7c9af0402373c38487de9e7726bc79d8200a13726bc6e7909aa2f32e2c1ef91791ee136be5c583df201e36ba7bacb8b22f23dd282ccb8b201e416279ccb8b01d23ce27aac3df1eaa118c2da528187be36bc07486729f2307747c886eca017402c0ee501ba036077293fc1dd064a0f1a93ec1dd0a62173a93dc2d50da2052a7a6cf4d066d416e19b83cd069138462168045117626326c7c42d06fe363c7085047885a01146c787d49e833d042164f499e9210b2831c37f0b02418c584806c9b1b0dfc0228d8d09bd3eb61bf851b1c21366e6cd837e9ba7374c1ae837e9f47060413f8fad1f4537566ea82a303013e3e0c08fad1f1d36566ca872704fd3fd613f8ff5208d3cce17c808b1e6629cc09e4f3d85f2228c82d8f3c9ed70be47b5813ca4f300dc3765277896a02fc36088d89f433e8425a4fc7817e21747e388d8a05340a405f4da19b4219942c05275900616027d2c08b1f4a36b27c1cf8313d949ce4f6805b014149c6022851b0fa93da602289cb13193f9e7b48fe6983b20c43428c1c9bbb20c428e8ddca4df20c4484526d9062015a935c831169949a641889169c0719e42008e02a4cf19e408e8ddca4cb19e413a52638cf22d02930c6790f2935ae0b589211ad534b60b586031a593f460b58fd099f305ac29b8cf8a4bf05ac5cc525d82d62d9a92dc16b0eb949660b586caa4af15341028d2ca4ab153409b8cf89757153455e8baa9c4f153443e8e26a4a7153408b52518a9a1aca927c54d0ed149362a6880ca497153425f52498a9a1312923c3e707f234b2725c3e70122392a922c3e701b6389a921c3e7053d49061f3889ca47f039c4de8e0297cf039c4a38be6a11b039c1ab908ca47b039c1898ddca477039c588523981ce1d9291bc0e704d131c656a89a918e148d656a8a2918393c5656a857d1e2948ce56a85a0a4632b540b9522f95aa1d82916cad506d548ae2ff82891c9548a62ff88dd19f1489e2ff87f5228d33462ff85dd19a148962ff84871755488e2ff81d51c4d48862ff8b0ca43f17fc58f521d8bfe19c290dc5ff14ed486620586831ad5485e2058393228d4856205888519a1484e20588b1175548462058214a41f102c07e520d88161ec2905c40b0ac548262058572a21f1cd4344910ea1b71cd41eb90daa40f1cd414d8be6a1bb1cd41ca90dc97531cd446d8ba8a40b1cd457252038e6a0f2a900c735141d47fe39a8474a3fb1cd42e451fb8e6a223a8fcc7350b1547de39a8618a3eb1a1c1f98c70a3e71a1c00d8e02a3e31a1c3578be6a3df1a1c13e8f14a3db1a1c503908ca3d71a1c4e68ddca3d31a1c44c51e78d0e0b7a8f2c6870f09478e3438162a1072c3c3af843d03253c1e587875f21063c1a8f0c8e1144e35aa8efc8e1002634b28eec8e1156e392a8edc8e10c6e33e28ecc8e1059e33428ebc8e10ea6389a8eac8e11265474e47084faa1a70acc86951d1924a3c528e7ca2b1e2947360be8f14a3971fa478a51c981fe31c28e3c5fd18e147161be910ea38728bc88751c18be2443a8dfc20d1c0546f61b98e02a37709ec60e51b988e230728dbc575183946d60ae908ca367156c84651b1920a42328d7c65b211946b633e908ca35729345f351a983422f9a8d3c5a317cd469623590dca34722f46ee51a180fe37728cfc1791ad546761ba8d6aa33715e46b55199936234b28cbc47d1c9546564f38cf8a3272cf48a3519183b233428c7c6e519a146365488cd0a3170c145d551898dc6389a8c3c97f15ed461659f8834a3070864549518192de03028bfc50b07c545f64da85e6a2f713040a5517991160da26d7cb5f1b5d361e2c78d86a2ef28fc6c3c4891b0d41f673a89070eae0d5426b8885002a17942a784cd19a13c6674a8f1902f53b2e7458ecaa0af41f482b4fdd9d3e3f72775ce751dd5429e74f90a6a0633a7c81850079d16401a7fbce791fed3c861178f209b7b387c6de4fed9d1630f46a68fec9e1f39d47874fd59d3e3f52800ce7920013ff674a8ffca2eb3a5c46f51739d2e18e28b8ce95000945be7528b3aa2db3a943f9516b9d4a1e1a8b4cea50885459e7558256a2cb3a7c03a51639d3e0eaa747ce8f0a65458674788d4a2bf3a3c4ef515d9cea17928adce751535456673a8994a2af37a44435155983e16728a9ce7b0715454673d8938a29f3a64352514d9d32) (ReplayFast.packedGroup 6 0x4f5a9f2cd2b27864ce47e18c2d17d236d49f2813f13b64fa4954836320ba435a9f4c5bb0c3a0ee46c853e79a523e046c98815185a439a9f2c815185a04fc86b53e39d76362c41b8e6704464b7c9f0c5ed22114f669ed8d291fca3e04695852d180a43a43a693d8a7bf4f6c5528b2117be2f8470b92ab255237dc2968c0521d20274560874d236e4bdc61d91c6a7b734a47f28f811a564f6a9eed3d7164230946628d2b1a52276c7ec92a90d1e090c8c0906f1b363f949e48f8127b718741dc93d99876365c7a653d7998a34a46c98f811fb23f94797c68f1b363cbc12153d59e9e49fa9e9cd0d1a12352448c88f8a7a332547778c8f25f7420c5d08ba5174e4bea9e7c01126994f366f093bea79749fc7ec8f4ea793347c9a34dc19e9e46046e08fd8a78f374422b8dc31baa3e4c99fd33f1b354f16613813f21bd4d0635093c31a3e4d029e1cdc320e2374c837933ea45348a46048d430bfe1bec79b53c19a1e3424737913ca77f178c8d052eb9bde4baa9ded2d91722456299ccd291a3e4ce29ddcc391e814ee66a6808725094ede6878d0b22414ed6306895722c94ece6648cc723ad4ec661d90190d414ebe82f86a0a75b0e342469164a6cf399c3888a4b25be4d9a9d5cb5900e23f6c91153a98e9a18748e553a7a6d22bd489d53a59986330471353a39a3a4e4a9d0cbdb17c23e446d9539f9c0a395c728939b1b9e30949cec41d25454e6e7f38fd8a733332c90c53979bde355c1f382c901a936de6af918c9d7b40dc75e8db723ad4e568848f1f21614e4e3ad8c391b1e3d047c386a0a7230d0c75b4ee79cb60a3467e836d196635a46b38eef206636ec4af8ca1172200548ef8ee31dce34c49454ee79cea345c6888d4d19660db47738994a71f3e94837875b1b36115c7de8f651ebd4e365df8b851e1d452e7f59171229613b41cb91fb1d25452e7f5917109da452a9c5cda5271336fc95f53879f2236ca9c2c60d143e0bd488c8f5711ca3e5a798d27d201632fc6d94dad9b5a00442f18f309baf375c6d653839f6636929c0ce0f25494dfe7e18f82a6fb41bc7fa813b1f494dee74c912aa6f3388c9a253779202096c9bacf931f494dce38690fea6e3383c952536f839a4a929b6d2e5013a41ea9b5ccb525b145f6760917d1e9e4da465f8f90a6d349fc78253678bda42829b2c51709164d829b1d18100223e4a9b0d2791e094d7e72e8f10a6bb402c93e8bd51b654d6e8bd8b7924f22f5493d535997422e949abcb59250d374e8388dd320de4d568c08fbca6a72c8462e874d0b22472c6fd92aaa6a31b6c78a534f9c4a4b529a6cbc71bce46829a5ca7d1b393fee2dd8ffaa6933acc6358eb6a68f30e48235345a2e23ff42768e92a6873bfc7a153419872384299fd18126594ce67c19338a67b2c842dd923b1d6640a40138e1b23a14cee61c8f40a67330e47a45337a5fe31bc6368c69230a3e0c82d8d5d1ac63e8299acd1d1a4e3e0c7a452ffa5fe31bc6368c69230e3f0c6ad8d611f414cce73880870c1a44d2998cc311866440c3f69100a65f2f848058bdb197e49f46d9532d84863efc347932b9ea24c1a994ce2922294c9e6d891dea63b4c7475d531b97b636cc98d8be124f23c146d88f6b1f221a3c7a853199e9e3dac98c5325996e32e46d25323986230cc87491031d56148c74c93211cd24422990cc6d18d24c7e8148fd7263b356475b4c919fce3f647a78be117b63b04982d3051f213c1e7838c910ebe1dfc0c94c91991a32446dc531ba136406a98cc68f1fb14c5e85d8f8ea62b346c6a690a4a4131f7400a92091b7e40bc4958da4a62714bc2c29311a2b24c3e6e48da4a07738a467e8cb51b4640ec3f3930d8d364b62985ccb51cc2330c68d8d1f1a9a42948ac8dbb19421a6c71392bca6133954947530797c22f6c6da5305a4fe32fc78253038e3230c461991010e520c74918926b20963144872530197ca2f8c7ed8ead84d63ab297fcc6d18d216ec6c852fda5fa2f8c5f08bdb24fe3e446648cc7197e41547828f0aa5fb2f8c5ed8ec11b66330c6608f0b20a942a674f89fb21513e6674a8e791f31404e7458a0320253b765f48e611db9361e0388565142e2c3c3af82bb11ee1fac6c350ad9d0a3a7c8564fb59cfe38bc7da4f25987a3a2c7924ead96b201c4756503399fa39fc81950819a9a30f48404fdf9a063a7c7ef4fd39d1630f47e94f8d987a35147c6517780e2159450b8b0f087a45da97dc0710aca285c3af804f1b0d41ce73c8e5120e540ee67e8e5b20754be670b8e85083a19b27e7c58d1d163f3a870cded1062003c87052f7981220c43798b16a5eb37bc33c87f90f193dfe639816b15ce3dfa979cd430a9a225c79b52f19bde039c500878ca5df302407381e7162d4bb66ab85ff150a035289dcbe90bfe0c3c89d52eb9aae102c26880d4a5d3350c20589a11e6d4b9e6f7873500be1e32972cc090e6a139c58b52e39bda1a1c3ec90e0a5c337bc34384470f194b7e63988e10a723dfa877cd5111c21f1487752dd9aae238443a80d4a5b7350c47080f71e6d4b665f488e1139244ea96bcded03fe438296acded03da4382969cdef04b21e32968cc0905b62c5a967cc7306663dfa966cc73017a3dfa965cc730e623dfa964cd51046243ba963cd570db20352962cd4309ea3cda961cbe90c2a44ea960cbe9117244ea95fcbe90232)))) (q (q (ReplayFast.packedGroup 6 0x49e47a78ccb1fb23744347845704863d948c0906f288634a461d9435287e2f548bd927919962f6c8c0906f1b363f947c08dd108ae337c66c8e991a564f64a1a943f17aa45ec4fd9278a7b34f2430b83b30e323e4c93a8d8b27b2427aa21cf5f288650d4a1f8bd522f627ec93c5443987650d4a1f8bd522f649e46658bdb1b3649fca148e9927924f6ca2054379a564f0c99c8c3b1f8634a49e88c2d1782509440a880516aa364ca13922f1f023d3c99589fb26824fa49558df915f247b2a20cd2b27864ce47e18f4f284e2c84a2092ab183e30a47aa8e5b166250daa20cd2b27864ce47e18f4f284e37e4a04543fa7fa50a48c78c3b286a34ac9e193391f8636c49b48f4f284e20545bc927b28724f42a1ece49221150ee82f8f871b3550e66168bc321cd50d684d901aa8633dd45e193c4a85350a47a7939b231e34ac9e1933918763f0c7a7942728624f4484d8815286a50946138f74a86b463c69593c326724ff461d8fc31e9e509ca1893d1102a36c47828651286950de31090d8a86b435c84d901b24f204fc7ba5433977232546478bdd048a45daa18d3fd2136406c5bc917b24f62f543289278a1b3342c68493ed2239435e86b8c1521b1509e9e193391a52364c97f8f811fb23f943478243230241bc6cd8d5f1aca3feaa14d3fd1b8634a4983932b199650a49fe932b1996374422b918f24fe45ec9e88cdf19b236c49b4930718763a646e190371a5634a46878d09102a509460b8c2b284e502457c8e011bd23794328939b1fce40ac7b98243230241bc7c994131fca3e04a17909f1eae362c388894323963aeaa14cd931f023f946cd906f2302090c328902aa85f46048378e5b08ae3d9474c853b08523d647bc912b1b9a2cc4a175427a84e27ec9e454279996370c6cd906f2302090c328902aa84b2f04873518f98764ff4a0b8f4f231e509482f8f8727fa505c7a78fd90d1e090c8c0906f1b36509ca12905f1f0e34a47c093fd1a5650a475d8f4d20323adca0b8f4f1fb21a3c121918120de366c9ed8dd108ae3d946c98aa516423a646a793f71f26185c07c89cf1ebe43a46c5856f1912399c95492ad0826381460f88372729463e162939aa7ef32cc8c0906f1ba2115c7b28e99192a343c6498d090e223d5c4f5853b085249246688f791d72336466f856f1b9a50be7af83b324e950a6a1293fd285a50a47a79416a8530b149cd542b858a4e6aa16cd291f023e1c82f8e99285a305c60f8c290ece352484d8d931a56505c7a78f551fb21a3c121918120de366ca1593a9284d50b66948f811b262c84a168e9b28524aac6fd8c5d239550b66948f811f0e50b4a17909b1ba2115c6c98b21192a324c30e92ab1c1e505c7a78f551fb21a3c12193f704a2463aa17c6d7279150b67c3905f1b3641bc8c082430d1e3f647a78251265550ae7a68c651d6e381c70d8d8b117e39741119394a8533e1c82f861d282e3d3c7ec868f048646048378d9b284f1b5c9e4541784a24caaa12d4251fca1d6c22b8f6527fa505c688825126364cac6cd8f4f20de4604121868f1fb1509636b9340a847134ca10ce232395507e65993faa80b31748e5540196424ffca0092791e0a501495492ad182a50766fc91aca8374aac6148fd91ee5505e1289417048646048378fe50eb6115c7b28d2b27864ce461d8fc327fa4c6c6cd8d5f1aca3feca0b8243230241bc7f293fd0eb6115c7b2931b1b36426c80d8db128363c1493c8d2b187635946af932b1e9e4f0c99c8fc31d32343c68482c52736500407c8f9319663d5c7e68ed2a837505c121918120de3f949fe875b08ae3d9498d8d9b282634ac9e1933918763f0ca0382c51fcd501e5908d651abe4ffca0354199aca357ca0a8f4ca82f3f949fe868f282641bc8c082511f7a3f946e1932d27fa3a646858c951a1e324c684918d242a3e242148f5702924f1c30b938f0ade4462a0ad40d1d754cae6d894111d81504ea098ccb2656366aa09cdb11d823f647a794119f222f549b4540f9fae40a4a06cc651d6d502e5ea9278a8132f2457c91aca80f501495492ad182a37e457c91aca80b4ffc5528b2117922be48d690e91c0237e464492ab1d6e305c9d48eb2a80730944ed92a8a8034ffc5528b2121d21c346028eb725524ab47598c171bf6472a9ffc61d07724fbe75b8eb2a7b337347bc8428a7fb0d1c3a58cc519aa2fa474c8dc31b6234a457a93fd2136406c65f8cc51a5634a493f8f4f273649e45f093dd1fb24f5c3478b21154a090c8c0906f1b363f949e48f8127b64f7c60b8c291eaa352472d93d9255a37ec70993a918764f8a9fed17b27a24ff45f493c3267234ac61693ef17864f9a9f7cc3b26823f0c5e193ef1b6a4f9485693e9102a439a9fed02b273632441218f4f230236d48378d9b1fca3e046c9881527e237da9fbd1811eca3a646958d0f1a123e547db8f571f26185c4e78f5f27ee362a9fdcd0d1a12352447c53f99a16342488e854922254fde6858d090efa275488e53f582ea41dc9f4891125554fce76891189bef2f0c78753f1a06e309c82c50ad97be2f0c6168e17215a2f7c5ee8bc3185a385c6008c03048a4aa4135816906c648bc6f592e5183a1ca49f850ada1be1e744028b55246e48bc05b92ab215a37dc9b6cac126d94fc656090e8a7df30b47a793eb102a439a9f6cf9d25154fae9e1933925fe) (q (ReplayFast.packedGroup 6 0x3f946948f811b262a949fe944b27924f6ca228af921d650749e8917b27aa49fc347944104855116a2593c9288a32fca1a8b7924f64f445318fe51a523e046c9881528714abe6ac92aea88346049ed8fe51f0e374422b8f651876426c6948f811b2650242548de51ebe3e4c5019440a89727eca22cfe51f0e374422b8d291f02364c5908c3b1a563d34a1a8db11d823254649944517aa2fa493c8f91242a45ec7a7842927a23f646168bc10d1e50b41218d8b2302427c7c98de510ee46b2a22d44527924f6c6948fe51f02364c590909b27fa50d4a258a6327a245ec93f927928063dd2a25d3c927b634a47f28f811b262a946958c3b1e9a50d4875910528964f448bd92790e1a3adc3a69018a8974f6c6948fe51f02364c5908c3b1a563d3461692a919123adc9a99018a88b3f946948f811b2650d45bc8db115ea3c1493d9444a85b384c85792ab1d6e009c80c53fda7fa50b4a25942b1e9d512ea258be9282e4ff6a258bdb27fa45fc9fb94511e9e507c7a78bd517ae50d464a8eef24f245ec8418dc104861a3c7ec5451a2fe50b4a258be917b6370c9958ccb1b3641bc8c082430ca240aaa0fcccb289f366c7ec93d9a0de4f643474dc1a30241bca1d8a6326814fde8bf942d28962fa46e193f723022a0c8378fe728254fde1218a8320554f668c08242a2ff50b4a258bd517ae4ff48bf942d27b23d3c541939aa7b3512c5f48bd7192a3bbc93f932b22f64f64841517fa79245fc7a7939b0ca250d464a8eef24f245ec5319082a2ff4ff4a258bd7192a3bbc93f917b14c6420aa16cc3b285a090c347917f28964ff49fb8dc126820714a278d2b27864ce47e18be9282e3d3ca138b21281237e49558c251ee950b6a258bdb285a4ff49fb8dc126821d6c22b944f1a564f0c99c8fc31d223a648c0906f1b3634446af8d651ff650246878d091bca507c7c94dc1a85a513ca258be9287641bc6e09416a7ef1b5ca27542da89e512c5f48d2b1a523f947c38f81285a364c75d94171e9e3f6434782430dae4f24a0491811ba2115c5f48de527ee3e4aa27d44b17ae4ff464a8eef289e5144a2a82430d1e4f54841945b2896513ca2893fd28aa2fa4121868f13f64cac7ec8f4ea8b7298c9a054599d3618348d68de51ba9515e121868f1fb23d3a9ead17b1fb24f52a2ac75b08ae34ac9e193391f862f545eb8bdb1d3250d464a8eef230241bc6cd8ccb1a22344c6af8d6524f23fec8bd9083055a514c9a081c5018e5072a29cbc11d22343c109941d235a3aac6f291651f163d6aa28d44f28962fa45eb8bdb27fa3a4474c8d0b192a34a46868eef1f0250ec6c9906f102a05d48c082430d1e3f647a7927f265645ec66f8cdb210630b45e082ad271e510c4838edb22c23fd453a9144a88740dc6858d092232444c5988ea12885513ea2593fd1a523f947c38f811ba2364c22b8f65289e4f2452881c5018e50749e8917b24fe3d3c7ec868f28a2512c6948fe51f02364c9fe944f27920714063941d27a245ec93f909b1d325102a28cf5f048550765908c2d17825074955544fa8962fa4a278fe51f0e374422b8f651a523e046c981752136512c5f48bd517ae4ff47488e99286a342c64a8c931a123bbc4fd932b24f246348bd8f89210630b41568f5f2232444c5988ea1287d513e121868f1fb23d3c4fd932aa7b3511c9fe544d9d3618348d68de51f2550fea1f8f54a897512ca1a8b7924f6513461d93d91b624da4a158f4ea7b350d45bc944b24f651349ec8fe50eb6115c7b2944f04a24c6aa27d44f27b23f946d8944b26d23d3c6cd906f2302090c3478fd8a89f4f646d8944b26d23d3c69593c326723f0ca138b21286a3c149fe8ccb24f2426ca27943528962de493d86d72899513e9a081c528063dd2a24cee110154f66a1a8b79289649eca268db126d23d3c9fe8e911d32342c64a8c931a12417c7c38fd91ba21a3c22b82431eca460436b814904a241bc8c68d9b1f124f2488c8a511ebd507ea0f8fcd9f9a3d5aa25d44b068e4f62a25d44b068e5132a25d17b24fe3d3c3a5939aa89b36c49fe93d927a251349b4944b28923f94a26918120de504c7f38a8314c64d02a25c2430d1e3f647a754499b6251349b48f4f20be3e1c7ec939b0d1e090c8c0906f1b362a0c53193c8a89b51346e1944920be33148c0906f1b36298c57a93c8a893090c3a5902aa89b370ca268fe5198a36c48c0906f1b3632444398a6326815136121902b10e6298c9a053d9987650d45bc93d924f645ec93f909b289a30947ba544d9a5634a4662943522f632fc93c8be124fe3d3c7ec868f048646048378d9b1fca3e047a693eb16424ff457a93c9038a031c95492ab0c2214b46fd91cb1b2d4f6669593c326723f0c6d893d926d23d3ca138f0527a25134a2493fd28964f42a26d435285249e2a25ca6313f64d02a24cd2b27864ce47e18db127b24da47a794271e0a4f44a228f8720be36c49b48f4f1fb21a3c121918120de366c9fe944794c627ec9e45445a7a250d4a149278a7b34f449ec93d1288a4f449fe8af514c64f22a22d18120de50ec9fe8af514c64d029ecc2430d1e4f646948f811fb2364c7a794291b694f669e893fd14c62bd49a054439ee650fe70792a6a8532c8440a8c2d17864514600943325424e348c7cdf923414ff69fe918f285250fca1b909b287e2f54a1a917b24fe) (ReplayFast.packedGroup 6 0x3e046c98815286650d46858d0d184e51dc09982ad1fc23d7c480947b1a523f947c08d93102a5192a3dd279028e44bc337906b22c239cc8a254799f124462a3bcc2717863f946948f811b2620548735475a032134c8e55473996a22bc9e99471a4924af2a33cfe51e9e49fc8bd946727a151be249859b2155519e7a78db128ce4da2a36ca49158a42aaa35ce55213951a67fc8f72a8cf3d3c6d88ec1197e3e446948f811b26205481b8bc320b251966139463827e4512a0bcfe921394366310890121b14e9e6d893691c5232d445793a7057e4feaa2dd2750e8e412aa30cfd90d1e090c8c0906f1b36357c6b293eea86750cca308be928b6505c7a782c5192234ac9e1933918763f0c36b944726824ff4a138b21213650246fc92ab184a3dd29aad33f1fc24d529fecbdb28bf3f643478243230241bc6cd8d5f28bd5186a308fe51a523e046c98aa51a5630ec7a6943317d2516c9fe94171e9e0b149cd93db15f243fc6dbcb21281238046fc92ab255a305c64493a91b2d5186a2d86d72791336e70d913ea867516ca198cdb058a3242a1bc0a3033a0e64a0753ed89d2340472a93ec99b736c466d943528b63c14a1b825124f14fb63be93eca86f50dc6129460a86f516c0a48d05286636c466d93691e9e511ca1b934128c22fac7a78d2b27864ce461d8fc3284e2c8464a8c9313b6500c95083b90a4618747028e0f263e426c7aa822325161f9c7d891d91b6e517aa30cdb119b64da484d8f74a8bf35949ff5419a832513aa1bc6d728b5336e1a3945aa67f1d6c22b8dc31fea3f8499f545582d248bc394910521d61c343a68ff2980b24f46948f811b262a9487f8b211a563d349b98c051d6e4ab430890191bf64ea2a19cd291fca3e046c98b212136516ca1a8db10dae0d1c1628251282e4f247828f4f24f24e6c9ed94031ee9516ea2d865128b650cc5ed94551996366c837918104861a3c5f493d527a2336c66f8d0b1a1a3244a1b8c2d1d22298c09982ad1fea4e3c8b082ab1f2a41bc8c082430d1e3f645e48d2913f64d047c08d9302ea510c6eb945d9bca21dc8d6545ba8662f54a2a94351b623b0493c8f9122f63d3c9e8944728b650cc5ea8db11d823e44a1a927922f64f445f49455286e0ab47a78c3b288e298c9a08d2b27864ce47e194270d6a514c121868f1fb1516e648945b14c62a0c9a0545b97aa36c47608f911e9e34ac9e1933918763f0ca138815284a30ac7a78d2b27864ce461d8fc3284e2a94a238bdb27fa2a0c72b934128122be46f290eb1902516c8c082430d1e3f62a2dceab1a564f0c99c8c3b1f861d6c22b906f1f26366c6af8d651d6e426c7598f5516d640a4111909f02b650e6735813924be4422a29cbdb0eb6115c8c0906f1b3634446899452a86751549e193391b6234ac6e093d1178650cc65f909b26d23d3c61d8fc3288e509c40a94391b6250cc65f93691e9e5154a238dc127a2516c53189fb2681516e6168db1197e4da47a78d2b27864ce461d8fc3284e20545e190e6a87350e49a08a6321ce309c7ba52ef8aa63faaa19d4551b824f446d8943314c64bbca2a8dc127a250cc531943527864ce46d88d2b28b630ec7e19447284e4d0457a8f05285249e2a2dcdc11b6234a47a7936928b63d3ca148db4a8b7364c7c08af526814bbe648874b26d23d3ca238a832681512e662944aa86750cc8c082430d1e3f649778db11e9e1d2c9b45433a8aa37049e892ef28664ff4a1a93c3267236c4695906f282630ec7a78fc3284e2054552945b1b363314782909b286249e2a2dcc331862440aa19d43328762a0c9a05433a0de4604121868f1b623f647a7874b26d14bbea2a8dc127a22f0c9fe93c32672370c6958c91185a4bbca19943527864ce46d88d2b18763f0ca098f4f284e2c8455293311b3633146af8d651e0a4ffc93c9403215950ce8379181265a30ec7e194331e9e509c40a90e6a5df51546e093d1178651546e093d1185a4f0c99c8d2b25de3d3c61d8fc3284e205487352efa8aa37046d8936925de4f9c9e852ef95ea4d02a19cd2b27864ce47e18bc31b6a50cc9f490ad278a4054a01543397be30b470b8bc3102a2a9486f93c5180650cc85691031bd60ee430e8ac123924bbc8db54139b624c1c9b48cc51b3532466e18db11fce40ac6488243230241bc6cd8cc52825511ea1d93d91fb13706a1a8b7922f649ec93f8cc5197e3d3c93c944b97c2513aa15ca031f255156a2a942b289637049e88a6327922a0ca2a944b285637049e88be927363d3ca23932a9b832f54a1a917b27aa49e43288fe6a8ab50aca2594551a523f947c08d93102a37043289037273650946139058a8ab50ac5ea944b286a4f448bd93d524f219447f34dc197aa3f946948f811b26205484d8db11d823e44a128c271ee94fc60b893eca8a33fa494e542ba89636c4a158cbf26d23d3c328939aa85750ac9e4943516f236c4a28942b27924fc4531944b27a245ec93f8f4f0e964e6a9f8d44b27e245ec93f8f4f0e964e6a9f8d3d128963f946948f811b26205484d8bc327e2439c6138f74a7e336d43a5939b1a523e046c9881527e237daa28cf0524f64f44531943524f24cac6948fe51f02364c40a909b28614fb63108fcba7da3f2a9fbce15254d45fe5e393bea857512ca1c8af526563d3c541939aa87336c465f88fd26d251169cd8f4ea897))) (q (q (ReplayFast.packedGroup 6 0x3a74287830124ea3f849db9066a9ab362ca5790191d6e29b438690e8a9a732c474d85531da63e4c15f8e2d2275419e6408eb6a76f27849db8883014a41ac83354b39c5a2aeca6594b2a9a33dfc96054cba27614eaa67d18120de519c7f28f871ba234a47c08d93154a3a64881850f00c249d2a45ccb1191e185ca458f5ea98b497c85054b7a8ce34ac61d8d291fca3e047a68d93184a4f6ca5b94c5025a37ec75b90190e9a5012a66cfe51a52519c7c38dd108ae3e046c99433299a502457c945d1bd237e4a6294cf27aa1a3c7f38e57048646047c994c91a06532aa67d4671a523f947c08d93102a531ca4454cd9fca52c47a794671a523e046c98815286a2de4a668d491fca30ec7ec868f0486519c6948f811b2650cc6958cb527ba4e6c68194cf1a0632d465f918128ce34a47f28f811b2620547c38dd108ae50cc6478e59213a00343eb8b89249249348358ecf1b7e4304a6894bd1fc218bca698bc3184e52faa69ce99197e460483794671fca3e1c6e88d291f02364c5529433286a4f448bd92791c52018496c92751d36143c88154d1a4963c748c094671fca3e1c6e884571a523e046c9881529663e4ca688bc3184e298c87354d1a8ce154c65f8d491a523f947c08d93154a3e1c6e88457286a4f448bd927929a250cc6478413044641a499454d1a1623a44a5c54cf9b1652bc75d8485290a4b3471f8e4929824272a66d27b27a22f0c6138a6321cd532e791909ca993519c7f28f871ba2115c7b28d291f02364c5528d2b18763d346878d09213e362ca5790191d763adc73791371d32280c64084a91ebd531e53193d0a98b519c6948fe51f02364c5908c2527b64aaaa61d1811eca1c644e78f5f1f723e4aa60ced9258152fe47690dea97b32d46a48d0b1a1a34241d68e8f11f2220ca5dc485215552e68c08f6502e20eb47af8fe10c2e0c0488154b7a8ce34a47f28f811b262c849ed92a8a96b49e48bd54af8e9a31745b594aea967343c6848e2d1cd644da9eeccbf28ce3a7c6948fe51f02364c5908d2b18763d3482f943527ba30949ed9279255245ec09693d11d6e4d4c80c54b1a8ce34a47f28f811b26205493f917b27a236d45e18a632789519e6948fe51f0234ac61d93c92946519aa56d4ad1e9952be70d91caa95735ac09c544da08a466aa53ced50ad1526e7378f7ea8cf34a47f28f811b26519ca4d945d1f0e374422b9037294e513412d93c8a94f3e4c8c082430d1e3f6482c549ba89a4f2448c8d4928ce34a47f28f811b262c846958c3b1e9a50cc6928d1f28ba526c68283531202362ca5294a7216600348228f1d24a23664a5590b0a89332cc48c8ed32892458aa4dcd291fca3e046c9946728ba4f2440a8f871ba2115ca4d825b2791526e7c9918104861a3c9ea937725234f441569488a94b3094a16544da7922464a338fe5206e51348c082430d1e3f6482c8c3b1fca4f24a338919289a4604121868f17922fa46948f811b262c846958f4d286640dc7a18dc3294a3414948949b1dee40ac75d8c2518ca1b6c75b91ad0a8e37a46fc912f25f215a478b8f5920e552969e4891928ce2f645eb8d291fca3e046c98815179251348c082430d1e4f549e89489042646b46f1826b184e19148a2544d9a523e046c9945d17923e1c6e884572866343c684944d294a3e4aa56c315052e5052a51d4a31e9952ae49a9052a953427c6c554a7a7923f947c38dd108ae370c81582432302096c7c954a5a2523e2c7ab5469a8d23c5aa50d1291efe2862a47ca191a8e399c7bf545d97925172a44d3d1184e50929f1cebb1a8e4f8aa12d42527a1519e9e48c3b1fca426c6958d291f0236c4a33948926d23d3ca47947f273652847ba54a394922b14a0a54a19d5634a47f28f811b262c846958c3b1e9a3094a1692a91b1604b418a8eb6a93f40bc944549d9b9236eaa47cfe5187636c49b48f4f1fb21a3c12191811f0e374422b8f651a523e046c980f31a563d34a198d05111a32cc6a4948f18763f9484d8db126d250cc7ba888d1a0a34a47c08d93164205d46958f4d1f0e32546498c25285a362ca1f866f231a3bdc8cd854706a644baa47d39b29363a649488ef71d76319475b89512536003482292491e3a36648ad8ed321622b643068ea10f263f84a478f92a5233524659888d1a0a3f947c38d2b192a34a46498d0d1a12323c8c69191208a492478e924d22b63ba48b79291110635aaa4dcd49196622346828d2b187634a47f28f811e9a526c4468d051fca3e1c64a8c93191e463466890451e3a49342b4915b22de5264897549b9dee3aec6328eb70a8e25448978ef3253550fe6a48d051e3a42c47508223287d52661169290a92f414c8585495a90a0afaa49ca971ff952467b390a0a90f34146588e61115e3524a3994871da5523e7af822f152e43caa46cd7d225d522e1c390a2a913519c6588e61279250cc6868d091a0a22344578d4928e623e4a43ce4524520afaa3bc88d1a0a2404a3ec3871d95519e9e49467286a2de46d8947d279250cc7149472a8fb4da4782927b27a251f47ec868f0486426c48c94771ee951fea3f8f4c9ec7104c8588f63222552167f4913b290738f484e5481a1664e6aa3fc4930b365052a3ecd291fca3e046c98b211a5630ec7a68b43128a4e6c6c58c2d285951ee2a3912ea8ef2f0c8c08fe51f0e374422b8f651a52) (ReplayFast.packedGroup 6 0x3f9469494671a923e046c98c3b286634ac65a94d31a063014a5d909d1c7a38fc72c8d8b295e3aec24294d0980b5334a338f2314c6426c9e8917b1eea49faa69d4cd21363dd4a339433299a3c8c7488fe5196a298ca69917b27a252cc9ed8d05197e12a47c38dd108ae3d9461d8db11d8240dc6478f9120b23f64602868f1d32090c7af8387214552ce81b939b20b1534ea66909b1eea49fa791d4cd21363dd46958c3b1a523f947c094cd1e46362ca6990372966090c3478fd920b13c8e791924d1a02534ca66909b2866396484e87d71d9e3dd46948fe51f02364c7c38dd108ae36c481b936928ba427c7c9918104861a3c7ec9058a49b533484d8f7529a65334a338d2b187634a47f28f811e9a364c6d8903726d241649cd93db1df5534e79194cd29a5536618090e8a97700349248d01197e32cc75294baa9a7426c7ba8cbf1b623b047c8903729a6090c3478fd920b13c8ea668d291fca3e046c988151f0e374422b8c3b213650cc6d890371a5641647ba8fd924fe1a3c8bd824323023c8c7f28c3b206e533482c8fd90d1e090c8c0909b1eea49fc8bd93d11a92519c7c38dd108ae34a47c08d93286636c47608d2b17d232fc65a8f9127be3f9c68194d91fca40dca6690591fb2426c7ba927f22f64f446d88ec1197e3e449ef8fe71a0632d4347824323023524a338f871ba2115c7b28d291f02364c5529433191e396484e800d0fae492478e924d20d63b3c83390c1299e52f4a708fe11f260c04a5c910321624edc7b054d99b1652bca6c8ebb1d36154ca4294e49e474da4a6194b328ba50947f38d8b1f26307c8598f23213d539696694df9cde3e4a9efd4671a523f947c08d93185a4f7a9fcc711278152ce6948fe51f0234ac61d8d9328ce52bc75d91811f0e374422b8f65154a3d346d8936915f25174a598f930e323ee47af4efb954a2be46db90e8a987519c9ed8d291fca3e046c98db122f63c149e88af92839520ea338dc31b621a3c8158fd927b63d3ca418af926d1520e6948fe51f02364c6e18db10d1e40ac7ec93d51e9e4f44a0e9368a9ab1c4496753ed9fc23e92a4aced9216540e66df9328a9c332d46878d091576521429d8f56a76f185c9db4c8596d629b46cb54b3990243ac75b8b6b20315336a338e9f1a523f947c08d9302ea3e1c6e884571a5630eca199037299a52dca598be9281251746f48df9190a3a4425494e11fca3e1ca4a9038a9c3362ca578ebb1a8e538465994e31f2646047d2824327da1a3c7ec948329a953867f28f871ba2115c7b28d291f02364c0ba8dc3206e40ac9cd94e104863a847af862129853216a5994671a523f947c08d93281237e47008af9296e533468283eb154a3e1c6e884571a5630ec7a69433190a52cca338d291fca3e046c994091bf237a4a2e8be9296e53346828e9f1f0e50cc64a8c932072396484e8efb001a1f5c7db904524923c7492991d529ae4762642cd8b295e406475d8eb71cc6351c5368c8121d23a6438c88ad190a444475093f91fd2538484e8e3b196648a29fccd0509b60d149fc90b129be3e92a71ce6f1d721c4492492caa9c33f947c38dd108ae3d946e1902b048653547af54df8cee3f82a6ecd4729b7399c96f50399a523f947c08d9302ea3e1c6e884571b8640dc815939b048646047c98e6b213e397c0ad853b02723d6492f9115221224d4a41cea129873dcc61192b2a96752dc7f28d2928ce533474f8f871ba2115c7b28f811b2605d461d909b1a5650cc6d894b326d23d3c7ec939b0d1e090ca6184a91ebe4fb47aa94952172362aa61cfe5187636c4a5993691e9e3f643478243230252dc9cd8d2928ce53346828f871ba2115c6958f811e9a364ca1994c31fca52dc6d894b326d23d3c9cd9467299a341474f8f87286632546498e59213a3bec00687d71f6e41149248f1d24a64754a6b91d8a987362ca5790191d763adc6a394c31d36154c7c98e6f1efe4b3409c8fe929064f02a4acd05192a324c72c909d1df600343eb8fb7208a492478e925323aa535c8ec54c3a8ce3f946d893691e9e3f6434782431a523e046c98aa51f0e374422b94c31901535e6828d251a9232cc3b38ed322de456c56c92afa526427c95754b39fca34a4a338ea5299a34146958c3b1f02364ca198cb12966535c7489495196232fc6828e59213a00349249038a92b362ca578ebb090a525476954d7a96653346588fe51a52519c6828f811b2630eca198d2b29ae52cca668cb1197e3a9468294331cb2427400692492975535e6c594af1d76351ca6c8e9b29ae521496687d71c7e4272a6cd4671a5630ec6948fe51f023d346c994af20323adc5368aa51f0e374422b9433190243a44e7870d1b6a3d3c7ec8e2921661a3c3eb82431d9e4604a648f92a9771d9c81cced3207252eaa6bce9b0e9a4b6475d8e491a8e4b7a9dbd09f1f25419e74d855325b238b47c954b3997e52dca668fe51a52519c7c38dd108ae3d947c08d9302ea30eca198db11d82370c81b8d2b20564e6c1218f4f1f22534c2548f5f29aa104c3108d8b21723dcaa6ac7671a9234146858d0921620d144fc8ed51f2a366447a9112a9a750cc7f28f871ba2115ca33918129a634a47c08d93154a34ac61d8f4d29aa1d9c8c0906f19623414a338fe51f0e374422b8f651a523e046c98aa51a5630ec7a69433299e52cc7c9948b2206)) (q (ReplayFast.packedGroup 6 0x2f24a44945929323aac4a28ac525524aac0968e131d6e40a2a2ccd111b365162a4cccb31a0a352448c8c8f27a6512415f886b1daa48747ae915b293245ba6c8c5bb044225946c853e7a7ce5104a668c91215a30eca668be91b82298c9e88cc5127a3aac65f943327864ce46d88ec11a563f0c30893d7299a184469593c326723f0c49e8eab27be538c612942ea7af16ec97f93d71e9e4f7c9f28f912052538c9e39403139e387c2b3922f247647bc3949373239142b661d93e728823aac65f8cc5299a3244a1993c3267236c47608d2b1f8642b4a3a8c71299a51049f390ad19623aac6629433154a534460f948b0ece4f9487593c71d32185c77d54d1954a2c84a668c9128824f9c8568d2b27864ce47e18eab25564aa46fd8e1328ea522c8748c8929664c7a638c5bb25fe4f5c8148f4f1c26522c9f28f91278e273c70f90eb28aa1ca495592ad182e14b478a8c709df751f479154b398ba4ea2a3ad3df2881365e6958d291f024f7c6c550ada15a4f9ea2094cd27ce3242a17cb2125564aa46fd8e13025a472c98f53e79d5632fc66294cd286636c47608d2b1a5230ec9f3942f28da084c30893411f02511c6c98f4d1e9e4f7c9f28b211f22362c9e38e131c3e4ab48e5852d1b2d50be61d8d29285e3e04a369340a7cf30ec75594cd17d2370465f8cc5286636c47608d2b1a524f9c9e8946d26823e04a238d931e9a3d3c9ef93e516423e446c593c7285a384c70f8c17255a14b4a3a8eb6a7cf2f0ca3693e72681510661d94409b6b24d481d53019c5203cc65a8cc5299a50cc6868d09115e0db496c92bd1dba202c9248e991202096c1ce91631dd23c8c9e390ab152e27dc99f90f1269a0a04518930120c5534e4809118a8833314a6694331a5251047c094d3268242b46da84a90c5e3c8ca59933e9b6b4f0c99c944129a634a47c09341215a34ac7e194cd19221d9c6828d49197e3314a66943327864ce46d88ec1206e38a4a388e9b090a2aec9e38db50b764bfc9eb93e91d663d3c62e8e231f2247bc2b38efb20b1538e84d8cbf1b623b0481b90591eea4f6ea258f90a9671d9c6828d49196a38a41c394711b76121410390ab1eba3016441916ea7cb38b455d9470a9173314a6694331d36154ca388e2d278d36d666294cd286638a4a388abb278e1d9c6828be90eb6115c7b28aa51b6a2c84a6687671a0a352481b944b1df641626dacdb51e9e3f643478243230241bc6cd93311d32522aa38ccb528e23b4a77dccb51cc250cc81b8d291df542b6a668be91b8232449e88a63178634ac9e193391f8632fc6d88ec1215a30b440a90e6a15b4bfc9eb93e91e9e3e449f290aca9a750cc71494729e471d6c22b8f651b863d7c996938ea7bb317499e50d996624362a20d4cd19225104a17ccbf1b623b046958dc5299a50647a78f911b262fa46e0942927a14c767a683b90c3a4c72a20cd93164234ac6e294cd283240dc68287671a9241646588cbf1b623b047a78f911cc250cc81b8d291df54f066148e0f215d36de81b89351ee630a47078f289df730944ed92a11c1e3dcca5bce2f126a42946dd5467915e32d476e54839e9a06740519414a99b34a47f28f811a5630eca66948328ce4f0c99c8fc31b260674a619436a9933d3438d86a72829530ea578ebaa963067405190aaa907520ca589467213636c4a618e91127a12a4a6494b70c223bec65994cd1d56519c6948fe51f02364c1f58aa516423e1c6e884571a5630ec7a68d0b1a125024a2e8db71c0237a46fc90ff23964ab474c90191d763adc6b88837190e3b4c6c59111019a3a847ca8fb722264f049ba4efb9eea4da2a64d467298612a449e8e91290652c47f28f871ba2115c7b28d291f02364c6e18db120564e6c1218f4f23023d7c9b4940928ba37a47c98a0329920e1c4f58f892045530e7f28c3b1b6252c46948f811b2634ac7a69467299a3aaca618efb26d2426ca5b8f74a98752c4a668eab28ce34a47f28f811b262a947c38dd108ae370c6d8902b2736090c7a7918126d24cac837940915f251746f490eb21d23e4c74c8e9d0662532493a842907023de46e65483a962520c1219467286a2de4a618a6327a245ec93d944127a9530ea5894cd1d56519c6948fe51f02364c5908d2b18763d34a1a8b7929863d3c9cd8efb24f64f44616942d26a6362c41b8ebaa98752c4a418243230241bca668eab28ce34a47f28f811b262a9440a8f871ba2115c6d8903724fe4da4995917b2986502457c945d284a4f449cd8de921d643a47c98c2b1d3a0cc4a648f7324ea0e04a1754b1a96232c473094cd28ce3f946958c3b1a523e046c9943327be34146c594af1d7635c46b78ed3057e48a4722913aa96352c47a7939b27ba426c7ba53df906e22fc85554b1a8ce49fc8bd93d114c640dc5f494b1197e36c47608f9127be4e6c82c54cda8ce3f9484d94cd1e463a4453184a90c5e534c60294b3299a426c8bd8f7524fd52ce9e88f751966340c7c38dd108ae50cc99590b3001a41146cc915b070e2b649f64c05a99a426c7ba9467286653347918e911fca34a46028cb329664f6c68294d31a921844254893d1f02364c5528f871ba2115c6958c3b1e9a36c49b4940928ba36dc70090ff27523a6475d94e31f2651f47d24c05a9a6519c7918a63286a2de49e8948322f649ec9ea8243288349fca208fe6a9a7) (ReplayFast.packedGroup 6 0x4ce47e194cd1a1e3424612945f06c6159c91d926923da38046f48de5284a4f1c7598e6f1406510c7689136a87f2be469593c326723f0ca1393e925fe16ec81b943f19962be45e494cd1a1e34242b3922f247647b43948e011bd2379487490eb278e3a741988e9920c60e04a128dcd1d661c7c7378ecf226d50fe82c945f9792309495592a91bf637e4096908d235e3fcca12cc5d23a1531ea6394249b3f370c9f38db126d2426c7ba4dc3964250c469593c326723f0c9f394cd192250cc81b8f43184a370c5ed940928ba367c6f48df9255642bc97c93fd0c3a4c7c7a7932b1996397c6cd93c720de427c0ad91810a76090c7ac868f225a24ac78b4dc3a99a0b9459094311a564f0c99c8fc327ce1d6ca19943516f2370c6d88d0b1a5234349b4927b1e9e517c665943f1d22298c49e862f27a24cfc6828ad9170a32cc8ad941f0fba2e448228c35265a3b6c77091811d1e4584769906f1b020cf48cd92750e224f1c53390baa87f53346d893e726d23d3c69593c326723f0ca188b2128be426c665943516f249ec6488c25154a05d440a8d0b1a123c549e88d05287e50d45bc93e724f62054a668c91184a3c543b393d0a87f3524a0f8c3318624cc48748e9912863aac990943f13d6533c7b18f22a99f185c84f93c6a5233664847d08f216153467bb8e351b493c565e190e697c72f8ca0f545f9b624f9c9b48f4f1e0a5334648875b08ae3d94a1a931b24f2517ca0154319a564f0c99c8fc32862509c81b90591a564f0c99c8fc3286234a46c98f812682522c9f394271e9e4cac6658db126d22f2497f85bb1e2a5334a1994d11a0a084c5c28ef71ff63acc2a394490c1a4f1c6f28e23211a020c2f59344a9a3533464894311a52364c7c093411b624f9c69593c326723f0ca138f4f26d24caca688c252916332c93f917b1e2a3a44a1993d1252204cc791933f028e533c480912f0cde3e24a218a1d02de41dc4888c70a85b48bc8d854cfa06e381470794cf1ee550c6a188b211e2a34ac9e193391f8653346489433184a50b47a79447268250a45ed8bc9283e514c1099459235a52646fc9456a8a734ac9e193391f865334a14945d17aa324440a875b08ae50d493c917b27a24a44a29542da99a32446128b2102ea205478a8e9127ce36c46958d29260e49fc9b4932b22f651746659475278e366ca1693d1252204cc791933f20624d047c08f4d1bae5294a218d8b1f8a0d62a18d3df2861515e75592aaa8a74ddca299456a8533d3ca668c91184a0b940ba93e7286a2de46d88f0524f650a49e893d71e9e53346488b2127ce1d6c22b8f65286650d498d927928063aaca4c8d11242950a67a794cd1922309459088151c2e2f0c1568f232852332c84d861129c24a847ec868f048646048378d9b17c62f948a286450c7652e2a14d43516f24f9c93d8db11e0a5334648942924f152e61358deb236d53867028e0f1eaa533e67f90d89f8b3b3c84f503199965334a2e93c702ea50cc224814720623a6ca0e8eab225e3f14a2153518db62f246fd8df926a246c2a17c60d288151d66659474a8830db46658d2b1a52343c6868d091eae40c44f58fb70a8e4924774919e9e2b34ac9e193391f864f9ca668c911b6240dc6948f15288250bc9ef4f159b26509c7c08f4f26824da499590591a564f0c99c8fc32916332c5e494271e9e49fc8bd92ff0b765334a1994d1284a34144468d491dee3fec75985470db63174a24860d278e379471191b1211a3c5404185eb004e4d148148a971e46155c209912f249b3b7c85850a390ee37948f6548b958a29247fd54d1984a332c69593c326723f0ca1385bb206e1e744028b55245e352448c8c711c26383c8148f73128a33fc5e494cd206e38146fc8e131c1e47b48148f730db621dc1a982231d664f1c737939498e3332c5e493c326724bfc2dd8d2b1f865334a1992ab215e3f247f985470db6009c8f690291bca0d4c9e3860d20614f7e84d8ccb299a4f7c7ba9475a60e513a9efd059206d50bea208ccb1a564f0c99c8fc3299a50bca16944726824f7ca668c91184a0b940ba93e71b624f5c9b4542fa99a324461293e72882332c797881527a22f0c87353df97b6513a9ebccb319965334a1994771e464f5c6cd906f2302090c3478fd8a7af31a463693e318da31a46188c35111a341484d8ccb299a50cc77b8eb31d6e151ca24860d278e2a5c85d8e990a3e44bc98f943f0cdd4f8e5628a4927dd534e6858d0929a550666e29418a85b53346488c2519962c840ba93e7286636c46958d291e9e4da45e4945d278e50b466594cd28ba4f1c6878d09196618349e980cd1f6e096c7ab542da6823e047a6942d1b164f8c36d91ad1bd2056c84f8db71cbe4f5a9f1cd291f0234ac5908f4d285a362c81b90191d6e4f048578f731c0a37e48d68e9b02b64f8a9ebd1151eb214ea797d43516f249ec9ea8bdb1e5d42b66d8927f26d245eca4454419a564f0c99c8fc327ce5334995909b1e9e511c9a094411ee950969e88c2d28494856a668d9b20de4604121868f1fb150c69f3909b1eea4caaa20d3e7299a1d6c22b8f6526362c8440a8c91286650d46d88c25123251046a494cd192230949f3909b26562c8440a9433286a2de464a8c931a122f54a1889db24f64f449508cb31c1e3d5449a8d990fba2e44770908b2429510693c917b1e0a))))) (q (q (q (ReplayFast.packedGroup 6 0x52a68188ccb299a34ac6c9817528ba50a4a5493c6a0635334818947126563d3ca239499268212a47918d2b27864ce449e8fc3284e1d6c22b8f65263636c4a1a8e9127ce52f4a198c951926395c1c38efb208a366277dc94d001a400477d94bd070e4f9c72b8d2b27864ce47e19427154a3404a66875b08ae50cc8598eab286e52bc7ec94610d1e4dcc1218e99139e46048118f932116136a77dd279231a3c147de945d2159422e7ac9000a93351c4a4c94bca8e352f49f38d01286652c4a5d90b2a89f33145f2944e9ddb340485983871dd940c669593c326723f0c81894271e9e51c499554138e9a386c5b591eea8e34f9c72b94bd1a564f0c99c8fc3286652ec9fb5031a06251c4a5e8c95192634246598d49282600343eb924921164762a09d4bd196640c4a389413154a4f9c6808d2b27864ce47e194cd286650d46d88efb297a32cc81894cd28e24cac7a7875b08ae3d9498d9413154a4f9ca5e8d011a564f0c99c8fc3299a50cc8598eab286e52bca30870d28a644147918e9928f93bee93c8f0515f242cc755943721d63a6438c8efaa0631d9ca5e4f159846190483650578e6e415a856cf9323014c066868d09090a353c47c5471a97a32c49f38d011a0e50cca5894bb1a921d9c94d909d1c7638f49149471068a12148b78d832155504ea5e94cd28264cac7a7944726825266a66875b08ae3d9498d932b1e9e4f9ca198b43293234446cd906f2302090c3478fd8a82752f4a6694131e9e511c9a093e728de4c02797d2d91721504e5f494cd1b623b047c8941320de4604121868f299a512c0ba93e7297a3404a1990371e8652c4a7194bb213a39547268f731ff23c5aa05c0c3104a057c87654299c2a216c95354bda99a3704a5e942914c64f426e0d17b1b82502c93f8bdb283e3d3aa14d4cd2852332c65f8f2f27a252f469593c326723f0c9f394331b622f0c856881516aa48dc2dd94271e9e4da457c90a323da4f1c7008de91cae526c29d8fe927ed42b6a669429215a51d46658cbf21363dd4a668f2f27a2309c78a50ada85232fc81b8f4f215a4162a4dd09f27f240a47598b6b28494fde681909d204a06747fd52019bc6178c768cddd23655226a618d8aa8535334a0594bd1a564f0c99c8fc31b623b04a1494cd28164f445e18d2b27864ce47e19489299a502c76893d0a9134caca44909b1ee950a62dd94271e9e4cac7c893d117864f9ca669433206e340c6a494b12852201491692011e4605c47b18f7318564fdc85883451fd242caa5ad4b522253d8e6818e550c423d8c84e5201a46e02dc037926116aa47943ce920117be32d46628bc3299a38a4a4d8e9b090a2aec75993c718ba2a5c30b859521e2440c0a68e8ca9374f9ca1992d90fae42caa14d4cd278a538aa63c71921d54d563ad845726a930160b8862121613b465e18815299a538c61390e6a9135334a0593d1286a36c49958f4f284e2054a4493c526c14fde81b8ea10c42104c7b993f72051514e38c8a6d220952f6a6694bd28a6332c65f8f2f27a23b44a669453199632fc79793d1297a4f9c5a18c049da34d046948f8127ce34aca418c04a8a734a4a2993411f02364ca5e93e71a56520c76854539a564f0c99c8fc327ce514ca138f4f265651bca635453a97a4f9c5a18ed0a97b52f469593c326723f0c9f38d2928a650a4a5e54539b263e049a0945327e3124c2cd8ffaa97b5334a0593d127ce36c47608d2b1a5252f49f38b4327e152f69a08f81288e3d3c9958f91290634a47c08d931f0e52f2602ce91197e332c9f394cd286636c46958d29055a04cc791933f180a051c66593e72866340ca2b949a980b4d047c094471b263d3c6818d4926d251749e390b31f7200343eb8f1d180a4782a2bcd491a5634a400687d71fd23c742b4916f22c6220c28891e0a9374f9ca1990b2a8a753346658cbf1e5e4f446d894271e9e4da45e094331a1e3424a298b5527fa428c9e3825b1eae04e4767880b225244c4520854729363feaa29ccbf284e3d3c81b90ad20b131c68868f16a85353346658cbf1e5e4f445e18815285251d463890e6a85332fc40a90371e9e42b482c4c71a136309c7ba4f63a01a42c2a67cbe5283d510e96c83589da33a44a66940b27a24f9c3ad84571eca50d46d88ec11da22054a66940b27a2510c99594cd28164f445e1909b28ca3dd2768d2791f223d3ca239341298e4c6c7828bc128b20ab47918e5712023f7aa21cbc3299a2054a3294e2a97b4f9c6818815299a50cc86b90b31ce614fc006933f249241aca5e54c1a98242ca9f8cd2b27864ce47e194c726563d3ca1394c721364cac40a8f75299a502c9e894351b625224782927917864f12a63d3e71a0650cc9e9ccb5115e521415f93d2a81750d48bd940b1b8152d67c4800ca91350d45ea94b5291150866c994211d754ea61a99028a7fb533474d860d23da37949e34dc3868a42c26cfc9351d9150fe6888d1322c550c677c90b0a7cf30ec9f394cd19224f0c99c8db1206e34ac7e19431287e2a945908815286234ac9e193391f864f9ca668c91286a367c5ed8bd528122be484d8e011bf2370c9fe941f25564ab49959279182e307c614917b27523d54a6394611cb624d464493f121d212a47914dc39b86416481b543f8b764bfca1393e91e9e4da49958af9199650fc74884a91e4641645e48d2b2786) (q (ReplayFast.packedGroup 6 0x369296ecdef25b953de6a88d57232d30166a48c04a7a732d457a88af143e4f4a9a1d343296d53d678494b6a9e7476c32754f19d824d0c93e54ef947a368aa76cf09201553ae77f9280a9d3379ca73c3e123413d866a18d3d23b552e65ac9176a9c338ac12d9114a42b0f848f553d79a920eb485853c391da4f0a9efd07700dd3f160de8fc8a94b382497c547da33e4cd661c9334a88305d48d092a71d0e3a8488d54598a224b32a10cde72841526e89783412261408e6cd8e9d028e19247fa906311da0ca414090d0a8af364c17287c71f3e3fac7fe8e1f1fae356c6c551bd98be318c8de4d87837a3adaa10c3e123d605bc79454b7a4fa36ca6cfce5b1b3d512e95094958fda4a8aa71d3591e1542ae128882b211237248ac54b19f7e41947838ec11dfe3d0c93e4f07a6b23c1a9d3cf09265d51ce7df8efea7870ca486a546f9c5232d4a5e8e7b115e51bca6050679a523f947c08c3b1a56342c6848b19289a444aa1ad4bd286a36c476090671b824f449e190671b8251cc9e853c3a78652f46948517116a32449a08f812876364c83788152302090c3478fd91e9e4cac7148e57274d4f0e93c8f911e9e511c9a083a90b2220bc6488f051cae38a465a8f4f1a564f0c99c8c3b1f86509c40a8bc3297a39ec6a48d032962427400687d71e3a4b6434d848522de42ac44194e326aa309c47690d4a69b00449a653a7996a52f428b8c91178639ec81b8d491a0652c484e800d0fae3c7496c869b090a45bc855888320b24d5461381331e1d51cea5e8e7b286a36c464a8c93123251cc48c94bd27864ce46958bd50a2e426c9d38c911e9e340c61d8fc3284e2054a4a944b296e3c8aa39d27928e63c142458c911686340c85987d71fd215a4a1f91d8a8e752f473d9472a92b309c7ba5067a97a50d46d88ec11a523f9461d8f871f02374484d845720ce5254a109066a92b4f242c888b5105e49e47c88f051e9e3f649cd868f048646047148cb5297a0ea45e18d93102a39ec6958d492906340c859800d0fae3c7496c869b090a45bc85588831eea3f8461388ed21a94f4e74f89011c523b72a10d4bd1cf650d46d88ec1284234ac61d8d291fca3e04a518f87297a39ec64a8c931a064f4ca4a9190a843508448c94bd17aa145ca2293a6a84349e47c88f4f2736122c78294739c5251ca9e9cd03297a39ec9e95067a97a50d45bc93d122f649fc93c8f4f17ba2f545ef8bfd17f249ec714906727a245eca1a8b7924f22f5493d8e29297a39eca395067a7920c249cd8e571fca30ec9e8917b24fe3d3c7ec868f0486460465a8f871ba2115c7b28d291f02364c1728893297a39eca1a8b791a56325464794831a92340c84e800d0fae3c7496c90670d36121455d90b122de42ac75d8f931d46220c62e94af1c463f84a108d8b0c5e43b48658973082622047f58f5f1bce28c46c354a9984e3a444089470a897511ca5e8e7b192a324c45a851728964d046488b431202395c8598fdf1db234448c854d7a1623a8487954b797860ab478754719fc2480647690d4a89b364c0ba8ea108264a9c70a8d8aa86718845988fcaa7cf2a5c30b90f2a063239c96acc5b25a952f661d94bca9330d348d654cd8ad2458aa5ed4bd196634aca6694992062332c9f38d01286634a4a26903121365334900947528664f9ca5e94991eea51c4a1993e7297a52646598d491a02341c69494b6a8e33d5461193c3267234ac6a48fc3284e05d4a388e9f197e34046928d1f1d1650a4a1b90b3001a1f5c82292491e3a49449298ecf23aa42c4a6b9052a89b3c8c1c38eed1b760674051944ca40351c490094bd196651c46d89031197e3d3c9b48ccb299a4c1c6cd949927ce3404a199037281251746f48e5729523dcca2b8db1206232fc7a7936928e2502481b90591bf205d46118641256548062dd94bd196636c48188cbf1e9e4da45e48af917b22f5ca4c8ccb27ce340469593c326723f0ca669433206e395c9fb9059001a1f5c8228ecf22b6366456c8935070e4d547b98f230c5e308c320920104d628c40e69023256a4f1c0b792391c5647b4700949aa8af515c79154a99a4a323ca545471a99a51c4a23934127ce2d0c81894bd1a023bdc6a49499199650cc6958d251a52347c859800d0fae3fa48228f1d24a247842b48d992162151c49a8f53225d51c6a5e94cd286634a4a388f2328b25334a388f232062332c7a793071b3636c465f936929324f9ca5e8d01286651746599456a8b3364c7c09341196651da9fed25525e730249795457870e375c76554719b6240c465f8f4f26d2526466593e7297a340469593c326723f0ca6694331a522f24a388d931f024d045a18d491dee3fec4a8854725365124a2b800d1fd218349fe93551e3a15a49e383a3216244bc54b8ea11d3208bc8795471a062332ca668db1197e3d3c9b4945d278e52649f394bd1a0250cc81b8d25191e395c715947120b232cc61194a91ee551c68188ccb299a36c465f8f4f26d251749e38e2b17924c1ca5e943328e24d04a2c825b288152a649a9033241236eaa38d4bd19664f9c72b8db1206232fc7a793691a0250cc81b8d2b1a523e046a4948328e242747b987d71d9e52a2811cbc9152e185c85183a321c93bee49a928aa9331d9ca5e5471a7ce395c81894bd1a02341ca198d291c5e24d4852915919c233946d290091fdd) (ReplayFast.packedGroup 6 0x161465f94b72af63c1c2978251105632cc8ac82071db200546df90ab1d322e4482a8de3178e308cac49421172238e471d8f611a924292a10cda51c8a3904a105591a50238bc72d8da51c823d846a490a4a84338ac7b08dd51f0221dca10801128ae1d449c755899f7e382c7078f3b1e7a1aec7f7557ba0be3e1c6cd906f23022eb482a8de3178e36e440a8c27269a46849df8dd71d0e22dc5c2938f235a43540c88e7b11da42f47fa937d2b1f25342db94789e6b417c7c38d9b20de46045d68f0d1f7e3bfc7a1927d1d82538c6dc906529fe36cc7308cb51e6a3c1c41583472b1e417c7c38d9b20de46047df8eff1e8649f476090651e6a3c1c6828c2320be3e1c6cd906f23023efc77f8f4324fa53fc6d98ec120ca3cd478383472af638a48058eb5164256241a3905f1f0e366c8379181175a3c3477f8f4324fa3b04a718db9105638a482a8eb502ea395c9a68ff91baa3ceca8a8777034e3692ac4cf3d13b6383c95092a317ee3aac960958918460d1c82f8f871b3641bc8c08bad1e1a3bfc7a1927d1d82538c6dc882b196a38a482a8eb502ea564482f8f871b3641bc8c08bad1e1a3bfc7a1927d1d82538c6dc882b1d6a1dac9a280151b7e369488a8b2d0eee1d448318f3b281e21b49a55591a71e50a49a6940f2af23752ac7d4eb1c5e396c67e94fb2b0636ec7b08b90a693319c9a4558d868e20ac71492bd25b241140d3915d2b17327c6d255899cbe503c0de9587804e4fbaac2cabb20714b0665a8d4f090a53f49608e471efd3cd682f8f871b3641bc8c08fbf1d6a55f4a758cff20be3e1c6cd906f23022eb47868fbf1dfe3d0c93e8ec129c636e475a957d29d628f472d8e2f184e53fc6d98cb51cc2402c82a8bc71bd62c8440a8f352b0639ec82193c51e7a53ce30882ad1c2e276c95491b7271e3aac6048d4929e63012ac1ccb51c523984a7e958100a648a48ce93fd29ed560671492c125b23e6cabfc1a71e0632946d254fb996a38a434d8a41257a4bcca7d54fd996a398424294fd25e64af2abeceff1e86402c40a905f1f0e366c8379181175a3c3493e8ec129c64154613938d178e36e40ba8e79269a4684a328f0f1ff237546fc8e7b1d220ab479d92a7271e39447508191202555ee22295731a4e30ec7e155799576056c81c550d9cae20aca8693450fba00549058dbf253255de3bb8da4997b145c9e24f35975a3c347df8eff1e8649f476094e31b7253ac51e8e5b1c5e53fc6d98e291cc23d840d387e71e0606d46528f3b1b4a39ec82194a51e793ad675a8c671e69483e5c88ecf0fba483c89e8cbd226955d6615938caae71f1c7c055719caa3c42ab7c95b2ada439c6fb8bc126c149364a2924d22c94036806916eaadb22d44179360aac3382cab0556b868e094498d55698c9e42c2ab3c1cd0c824ad29f1cc6d18d24f8aa7dce611c5232d4a7d55658a22536aa33ce2928cd558e45792c0a01b403494e556194fa41b2aafd23b016d55761488309270d556e28b848b270d556674391a0aaaf22d441791f0aaab38ac09f88d12aaa44ac0cf927503f6143c86d55559cee2cb486d850f24e93ed67158e7904b63ed29e1cc272785553e6138ccb198a41bc3ad84571d2254a4787954f2a9951c66138e910b6e51c2aa9c5d10c824ad2aa8c8b52a9f20bc9c3554d9aca357c7fd9495a0e23da46b48d671f0630ec7e152f9883a525497c4cd99c560bd48958cd9165a4c6c7cb8cd51ead552e8b88e071c4a3d246a6870300563dc283ad5110fda308c20e8ff920ea4a8aaa4c34704a24e82aa3cc6f25fe3f1c99a905aaa57379ca95554588224682aa1ce9920de115c1d9861724ea3e4c59695419c5644aaa9fccb5115e40e67149039257d54f63a58651274154ee3ad84571eca54e46cd8ccd199e4154a718d3b1ed61a3aa71d4e3174e3c2aa9cd2fd1e9e3f647b5868e9a773b04a9a8bdb17aa3f646cd8f4f19963e4295ccc23254d484e6119428a41b48348019213228234ec95c553798723d227e3c5bb18da31a47e38d5924ed54d6a9a8d9b17c23f647a79304aa6b33147a89368aa6354cc9d08cc9198e54c2a99ccc3198254c6a718db8aa5f35a46b38d151a223b3c8ef80871ead401e2c690071f9e4c9aa96c95b21ce440c91b80b6aa570f8485a923d010554a6748895728e14c169828ec0aa4f09043249216a66f4bfc99a9336aa4b4e9c6cd8f091d7d548e2b49128a8c7309c5df9462aa373954a8d55219d32446275acd930b7611147c08eb5230e35746b18c6b1f41547e5b78f111e5a3dc279ac5bb1e69317e62f8c631c05546ea8d9308aa3b4a3ca8dc33f2511546677c9288a70b11249c25517a26a269c89e5515996a38b455d92d8aa2705d4953550b858a542c8ac55119c1e308c7fc907525f1543e659836d0dae36eaa86ccb3058a4d14a85d0451cae5426006904caa0f3acc0139028a68b15bc6dd510d94060bd482850799a9a1c0c86455058c46329c88b53599bce383c83294f126b24d0c9d38c251c2e0f84a828e511e76107453e8ff9143a05bc83b91f923f6481c8f491eb12223e7c83c94a517ee44346ce8df318fa4d147f955059c1e38a49948da51d3239dc3bb8f3b083a29f47fc8a1d02de47e48f4910d1be63faaa81d0bd194e4462a80cc99225953fe5ea8fbf29d953f665a84851a9e53ee67c92c0a42b379c90a54f9a012))) (q (q (ReplayFast.packedGroup 6 0x47a493180b72bd23dccaf6902b2b86396c7b28f5f0322309c714932f1e8630c4619918120de41c47c98a032bd639ec66a8af5294a3da478b8a63266243a43bb85232256453c0d38e9723a63b3c7cb8f5aabdb396c5cf906f0eb6115c7b28f6b0d1e34eca9981911fb23d3c6188c3520e254f467d95eb1f2600446f391712176389474c8f492652346caea894cabd7396c0c890012a2a069aaf4cb55100a48b40c88e290d1e3f647a7932f1e863fe4ae18f171f2639443bb8a032256069caf38f272055579ea9e9514abcb3f3c7968f10abc70ee430e8ff2abc3287caefc9011506449aaeece571a223a44531957f2a993ffe8c08f931eca3ffc7af557f92023f7aad4cd451ee1569667d8a3d1cb638ac75f8f431ad2359c3ad8a032baa2534800912b1cf62a0c3bb954d2aaa3c5aac1cdf924cd576e3bb8e5723023e4c7158f651ebe0644501912b034e3b3c7ad55d9abb22eb478695a129c641545cf8f07175a3c34ad094e320aa3efc9a18fbd274e366c6dc95db2b063bfc7a155838e96395c65a8e291cc23ef46cd8bad1e1a538c82a8db92016560cad1874b1cae32d46138bc72b4a3cd4787938f1d22084c099819126fa569c6f395a8ab0753ac7178a3d19f6560ca7e8f61233e55faaedcf3d2b5e53acad895bcabb33efcae44df59bea3ca27e7c4db222e3f3c0159198abaf298c86f55d59f62409c788802b24ad574eae1816f1ff1574682695cf801a2e247d890271e2200ac92350578bc62f1c62d9056ab9b3efcae454cb996a38a455d94cb1df953b660094ecab9705a41b192e51839572677f8f38ab8f32d4ad455c59d1620145aa922f2b8637546eb9001225639ec3bb94a51e75570e5e380111bce47aa900cc2702664802ae0d0012023404488c55bb95ea56eaadfcf110056372aaded3a72b7a2f1c4028b55245e47ac6fc95b5212d56f6adc900b1dfe3d0aaddc9012a7d56e628b9462ab6f4ff495e55b5984e276cad9c517254156c651e8e5b196a309c7148bc71d0e2e142f180111bae375455d90391cf6439c402922f294a3cec3bb81b52256069c1d38ecf24b2496c89a92971c6e3ddaad7d5ad20163bfc7a155ad9c1e309c4ed851725424054a3155abab56383c61389db0a2e55d480a92a0ab57402c77f8f4298872f1c8d18c4315aa1482621d22d0ba2009462192b4ab5337546eb9584ab4f064465a8e29178e468c6ee922d0dfa3fe479d87771b4a25340d38f892a2a4b646ea838d2232431c74c8ea11fd637ec95355a5900a2d5491691eb1bf242faad1c74b1cae32d42f18011271e37546eb81912b0956867df94f0aafb178c6ee519f8fce3b8c7d88f6129ee467aa79d135227a1aac7cb55819f7e53c2ac4c7e71dc63ec47b094f723c2353c8ed959f98124b12abdc815179246b44c490e6a1df478468d90ee9e6b2f0c1568f0eab37566c82f8f871b3641bc8c08f351f7e3bfc7a1927d1d82419478694e31d6a55ec7838251175a36e4297882b196635846b1959f2b36417c7c38d9b20de460479a8fbf1dfe3d0c93e8ec120ca3c34a718eb52af63c1c682825120de46045d68f0d1f7e3bfc7a1927d1d82538c6dc852f105632cc82a8cbf296e378c6178eb505ca37ac6b191592156081c74c8ed92b1246f480c86db2b0238e471d8d49214956069898e2b1baa00447fe559fa50238bc72d8cfd1b3e4c4c8ac895f1c821f7498a901eaaf7417c7c38d9b20de46047a18cbf296e2eb46dc85852af63ce2acdd05f1f0e366c8379181175a3c3479a8fbf1dfe3d0c93e8ec129c636e48328d611ac653fc6d98e611c5232d4acd94eb1c5e396c51e959f20be3e1c6cd906f23023efc77f8f3920be3e1c6cd906f23023efcacd94eb19fe309c82f8f871b3641bc8c08bad1e1a3cd47df8eff1e8649f476094e31b72566ca758a3d1cb638bca7f8db3196a38a4730900b1d6a2c84ac08c2720be3e1c6cd906f23023efcacd94eb1c5e3bfc7a1927d29fe36cc65a8e6120163ad45908815175a3c3476094e320aa2f1c6f58e7b20864f14a798f3cab03560402993fd129a00346d295950eee3cf4abe8f3aab3f3c1c1a38cfd207656044af930b00a648a48cc559d826614fc86f557d8a2e5292acdd05f1f0e366c83791811e6a3efc77f8f4324fa53fc6d98bad1e1a3b04a718db920ca566c77f8eb52afa3ce2acdcf071056566479c906f23023efc5d68f0d1dfe3d0c93e8ec129c641546dc8eb502ea53fc6d9882b068e565c79e8d6320de46045d68f0d1dfe3d0c93e8ec129c641546f58eb51846385c7c0900b1c1e2c844ed92a106124a8c6d983471b7220ac65a82e51ac239e482f91bd203231e40138c771b161d9c6cc8e5f2b1a005455d8dbf1baa00449ac914aab330d1c7148d012b265652acbce291bce37547fc95151e76069cabbce512aed565672b9024ab2732d400687d7208a4b649a5c69b1b753cd682f8f871b3641bc8c08fbf1dfe3cd479c5421a28a300495055919d321d447f58e1f281d3cd682f8f871b3641bc8c08bad1e1a3efc77f8f4324fa3b04a718db920ca3ad479a8cbf0b0a52dcabd8f071a0a3cd482f8f871b3641bc8c08fbf1dfe3d0c93e8ec120ca3ad478694e3175a36e42c28cbf296e55ec78382510a5e20ac6599159172200546df959120be3e1c6cd906f23022eb47868fbf1dfe3d0c93e8ec129c636e479a90651d6a) (ReplayFast.packedGroup 6 0x572283ace4925b14dfe7b495a926fd43beaec8bad1e1a5684a718db91f7e4e9c8778fbf268657645d68f0d2b42538c6dc8fbd274e366cacd95d320ea53aa877d38f1a0a553a986c38d22314dee1dc861d1f41436e0b4862f21b6515473b937aa9b318bca6c52bb9c1e4a841b192691e51553e7df9343068e32c44158fbd274e366c92e8f3d2a9e38a41a38cb110564aec1a3930d1c7653ea95dc69b2779553e6a09359a68638a45c892d91d3600546df8e611576014c6ea935929d638bcaa7525d9c520d1c4158e5724ba395c7148347196220ac986869b277949766a087dd002a081c9058dbf1db255dc94c904ca61b38a41a38cb11056327c6d2930d034d496e6508ca3193e15bc7148347196239844158da52b1a25340d383a7071a2aec2428f8924b2496c92e90c722324a5c2ae8b472576450496e91dd1aa243ba95dcd332575577671483471056395c2b78d410fba0054103920b1b7e3b64abb92992099574e1a38cb11cc220ac7178cfd1cb653ecac6934500a650feaa78b90a0eb0d1c658882b1ba63efc7de90751c520d1c6588d012a1941d679e90750ade4574651943f1c7e3944a658f3b2ba63752a1fc56f18463a2c1a38cb110565634ae38e9b0022379cad353899c5244ec4579388a0eb383c71487dd1722005496c8dbf2aee3cec7fc907502de570c6ea810f012e3a3cad49218aba33954ae850db81860c0486d554f9ec24292962c7e71dc64b148ed55a99a3a372a747cd1b1b9535066598dbaaa3b06d4727951ca33f39547178d01261240cc7718a412b3e4652aecd5d9233e57643ad84571eca3dac6a08e8f17b24604837875b08ae3d947b5868f1a763c1c6138bdb230241bc6cd875b08ae3d947b5868f1fb23d3ca928de317922fa4ad482ad0bc647ac5aa90e71cf6556c417902b2a9a553c5a18d03287d56a66138bdb230241bc6cd8ccf199a1d6c22b8f651ed61a3c69d94e31b723f647a78d171a2a344c68895251bc62f245f48f5f032256a473d955b105e40acaa68e572bba24047ad8b55240243547f08e7302762d8c8b08faf224d56a66138ed09d1f1a3c7ec8bd520b2402a6a0d4ff2bb1467ea7f91812a7641baa7ecb43123250fea1f8ef321653d6eae18f5b1f26422e845853aabdf04ec8b04f5bab8647ac7c98e8714063d5a89dc191120242f2768cde317923b448738b5523d622dc8f655ed82de554aabfd1eb02dd3b466f18bc904262e1476855d9abb24604837953b2bb24604837875b08ae3d945cf8f6b0d1e34ec783957f265e3f6482c875b08ae3d9498d918120de3dac3478b9f1a7654cca9295ed055a2f1c613906f20e24cdc97f93350d1e3f649978c6918da31bc89d8f732be62d5486a8e7327863f847ad90e7147a396c5f691832bde32d451e8e5b1c5e38a47308cfb29fa53ec7d0919f20b64c249398ca91a7e35047b0884f1d1d57be81585912bf23da2af6cc27230241bc3ad84571eca3dac3478fd9263639e45cf8d3b2a6641c499b932f2a4a3d7caf695ef08ae3d947af918120de41c499b868f2b5206447ec8f4f18da30dc6188be108ae3a1472b953d229d56a666c902aabdf57bc7b9557fabb24604837875b08ae3d947b5868f1b3633146d98fd91e9e3e448c0906f1b361d6c22b8f651ed61a3c7ec8d5f1ff63afc82c918120de366c6888b9f0eb6115c7b28f6b0d1e34ec7838bc72a4a309cabf8b9f230241bc3ad84571eca3dac3478d3b1e0e309c6cd8d6920e230ec6b38fc31f063f647a78ccf199a538c6dc8ebf1e8634546888cc5178e54943ce880516aa01bc91795c31f2656a45aa95c3100a48b40378c270d1e2f1cad68ff920563c5caed85e32b063ca2ad4cf732b5241bc6cd8ccf0eb6115c7b28f6b0d1e34ec66694e31b7228f493091f91d7e3d0c5cf8f07178e56949c785e324ce37c46fc95fb116a2fec5fb954d1f6a39f40da8c70abf70ab467d8a3d1cb641bc75f8f430eb657ec8fc91f7027e309c46895551cfa0edc6259094aaab33ec51e8e5b0eb653bc7da8fb12a9a2534aaa55fb9e2e06d4a778fb51f6255344a6954321e6311c87855a9a056556cada94a51bf23c5c8f581b519fe3a1c2f183f729de3d7c7a48f2d0c4239c4ad4557fab7241247878f35205655347488f5f1cae55fa6facc2b178e2e7c3ce880516aa4b949168df523d637e485f4df5a45a2f1c6f5830d1bea48d2afcd53f2bef3a6412d95f5aa563e4aaf9ce2f0bc6398461b8c31178e41bc83891e5242a16547c98cb51842316c7a480871ce233fc1df95f1a4523dc289dc5e3055a309c714906f20e24cd45e3918320ae3d2468d92730ba2190482d92b51f4205bc9168e6d242a20140338f931eb643cc65a8087090a3a6489d853b226957be72d8191186230d45e3906f20e23d6caf58f930022379c6ee86fd22e242ec7038e251d323d24994802b20f20e9a7adce7b15ea439c5318f6899b32f1c9008fe1027606447148f65196a51c46218f9314060bd455d911909b60d647ac913b23a63b3c66c8e3f2269310eae1816f1e4d453e613906f20e232d4add8f6914c6453c9588f932b0b280cac252b1978e379cae1926702de297459c8ff90b2a4ac46088c42a29f41bc838801107ee3e4c7a48e71299557b65cf918120de1d6c22b8f651ed61a3c69d95331ebe41c497f93351fb24cdc9979525100a2d540379237245e)) (q (ReplayFast.packedGroup 6 0x553c98d8d9b1a22345475f8f431fb256147b98e5b29da3ebc3ad84571eca3b9c5cf8f6b0d1e34ec9308f072a9e3f647a788151cf656a2a76d34d211549de7af82ad0bc63cd487391a1269a402c73d8de91bc63e4c8c28cb515765454aa581a70fce28f472d90391b4a3a6465290f31d424a328c2cdb31ea23e42aa5cbc70bc613c46628d9b186230dc7ec859521323dca845ce8b23023e4c8458ffeab53309ca3195ed9da24e1aac2c1911d1646040ba8ff9269a3c5c7c98fff1ca21ddc7158a032bd714ec7ac912aaa9f0644a928fbf230241c43ad84571eca3dac34782e5198a39847148cb51b3630d46188c6918da31bc9978fd91d6e3d0caa795eb196a05d47fc934d1e2e3e4c7289584abd73dcc7178e5b2bd63e4c0088de72bda45c4ad4894d034e3d647038e1f20723e24aa591dd0d360e3424291851aae414482d89d524ed553e3ad84571eca3dac3478cc51b363f649978c272a4a3efc8c09071178e2c8440a8e7b0e962bd4aa794bf20561ddc7f0813b0b6e4e047b981b5244956a66188c351d32280c85d8f92a44b06445e388152b361d6c22b934d228a439c7c98e7314c6280c9128e8f2b523f3a9c0cc27164205d440a93811c1e451439992a0abdb33149948d9b1d3230d461890baaa9f39eca92868f198a1d2c6cd902b265e529478b8f42a33f136c34b84e90c423f3c0bf90c6a4bb196473591329f5f41bc8c08fbf2b923ebc8379181175a3c34a7f958129c636e47df9343274e3b9c92e8f3d233e53ac67e95d32a9e4e3a8cfc1751e4d4976680925c9f5f41bc8c08fbf2b9241bc8c094ff2b022e7c7838fbf26864e9c6e98bad1e1a538c6dc8ee7102a566c6138faf1e7a467c40a8bc71cf62c8461395ed29d656c4a76519fa33e4e3c79a900b1dfe3d0a8cfce29164220540c8919f178e05d4acb95ab2341467ea758e5b2b76467c28b900b1dfe3d0a8cfce5b03223a2c6138bc7294a52fc79d937d0eee55dc0da894d1f622eac9468e730056437c5318dcaa6f70ab487354ed964220548a291a129da57666fc92a0a97f309c09994beabdb383c8a294ed25413ebe6139343274e20547d7874b1cae3a2c0c8934d2b8d3ebe9c78f3520163bfc7a14ee79dce1d6c22b8f65173e3dac3478faf2bda30ecaec8faf17aa402c3ad84571eca3dac3478fd920b157b6a7f918120de34ec9304ee7aa7641bc8c08bad1e1a5684aa6d4e320a943be73f8e0f283557666468faf17aa402c7a18bdb1bc61d6c22b8f651ed61a3c5e395d929fe3f6477f918120de34ec6cd94e31a22344c65990ef2a9a3b9c1b690a51ee64e3c61185e32bd95536aec8bc70eb6115c7b28f6b1f5e378c5ea900b1e863bfca7f918120de43bc5ed8d9b1ace35a46e9918324e6416c6af868f1fb23d3c5f4954d15f24dec6b48d6710562f1ca86938f0bc6467c7b98c232bdb47acaf6519f9a02341c8cf50ef97b6366c36b90ef2a994dee815955d26f647b42b3945ea1df2be45ed8e7b058a47b48d7902b0ace578ca2f4faf8eb6115c7b28f6b0d1e30ec7d790ef265e3f6482c50efa1de46048378c3b1f5e1d6c22b8f651ed61a3c6cd8ebf1fb241627d7d5d9173e43bc8c0906f0eb6115c7b28f6b0d1e34ec930882b1f5e41c48c190cb18d231b497f931b2a6e49cc99a8cb11c52416c7d08485257a41146cc50cb9f5e43bc8c0906f0eb6115c7b28f6b0d1e34ec5cf9261191a538c8388bc72bb2366c6888d131abe359c6b48ebf1ff63f0c7ec8f83219632cc1b68ee71ee6308c852938f0bc6415c7a485d10c824ad40b795c323d63e4c6f4825b2b49432e877918120de366c6628db30eb6115c7b28f6b0d1e3f647a78f911ace35a4838918324e6416c6af8ebf1a2e34546898d112bb22e7c69d926110563ebca92954d219643bc8c0906f1b361d6c22b8f651ed61a3c7ec8ebf1ad2359caec8b9f1a7649844158faf1a0e340495d95d91a02341c877918120de366c3ad84571eca3dac3478d6920e2357c7fd8d671f863e0c5cf8d3b24c220ac7d78c23196654349c790571e9238c498a8d98a577467c7b950cba05630944ed955d26f6500c0b4922f24061ca46598767219645743ee8b91002a3b6c7678dbf257646047458fff0aa65364af752bba71e12a495d94551ee6396caa155a5a6663e2c89350a590562404893866f0ad241147ac915d193e44ea8cfccb3233d54366598d011a0e35a4415950d268a39146a490a4abb755fc7fc54a7a24e529c6a0519fa33e576c65091589f5f2e7c877918120de1d6c22b8f651ed61a3c69d92611f5e5694347932f1fb24162ad2cd9b1d7e3f6482c52618eb6115c7b295332636366c6668ccf2b07538c6dc4fb39f66550a86dd1c90e9a5092abecde1178e55f27d7c75b08ae3d94aec956b2bb232cc73d90ef230241bca92907123061d6c22b8f651ed61a3c6cd8cc51a26345c6af8d671ad23afc61d8db31fb23d3c9398f9120b63ebc7b98e2f19fa0a3416286d71cb640acaa689db26f6500c0b4922f24061ca4865876721861f7400a8edb1b7e3b8c8208ca912be45849238fe1262a390486d5537a66e346ca9b55db9caa341c71787dd002a4c54771901f12be4a3a7d7d18120de39eca92875b08ae3d947b58c23058a40ac4ed92baabdf57bc7f050cb9ce60c8c7f0862f06025364547874d2196057c7d04f5ba18e441a877d0ef1f7e) (ReplayFast.packedGroup 6 0x3bfc7f78cc9198e5604a718db9263630946118f3d1c664a0298dcfef196649847df931b1dfe3324663958129c636e429795252b36367c7f792611f7e4c6c6f18cc9198e5604a718db92a4a41bc9d38bc72b3650b47f792611f7e4c6c6648cc72b02538c6dc93a72ad64e3c0a88d01196614bc34b930ea85b3cf4a1682510b0a383c6598de30a5e374c3508e8b0d2e15bc8ae8015040e36fc844913b1d32375c008887718be05d4172945d1fd60a447038e251c22353438190c90ba241b262fc87700221a5c659856f0a5e09448ae80151b7e422474c85852276378c5e38deb18be34147474c5f9c1e30bc6e98ffb26fe0a448da91ed211a401462f85671ffa4f048e4542d9f4a178c8d1922d2aa5367e9408e2f19fa0a347198f3d1b3e153c8ac8e5b262639046a4943e9b3f0a3467e8e2f1966378c29793a71ba62f1c1288d9f1cb64c4c7159159036a39046ea93151e7621dc6e58e09083a0a44a164e33851a33f4717852f1a92563aa16d42d254141b6750906c9d1f1a5c659856f0a5e09448ae8e452b3d4dfe747937eab3f398c6a7943e9c8b094471d8e45262555ae6f18bc70bc6468c9169552a61f395c9898e451a92563a811c0ed227637246a0530d8f664422af0c09b15f246d27b4ce8f1f063da298dd2611f7e32fca5b8eff1e85563e6598d0702a250fc8ac51bf9c723c42919ce0f25424a8c3f690870a9648cc85c90929fdf49846648cc72b02538c6dc8fbf1fde57229bfcc3b26fd3fbe7f788152962309c7df9525274e2f1c8df8de323424efc9a692012af639ec2458f3d1cae563a8dfd2611f7e32fca5b8eff1e8533964a681a71f12401a91ecf731c5e28f467d8da5129a0e9c7d8906b27fa3b649848195061641346548ce922c1563e7fa8dd5271e375c9be819120020bd4ac74fef9f7e49846638cc91fde48f4a584fef9b72538c7608f0924f948f69308fbf247a32fca5b8eff1e8551f62c2814712ae0644480913b027625347ac8f890ad244641c69126a30f33ec6a481710c423d8c788819d1e5a3b8c7d08345230e431469f947cab7f3154871523da4c2309c7df952520de4e9c6e98bc71996566c6f18ed11dfe39ec417848b17e63cf472b923d184e3b442458f3d1cae20bc73d8fbf1dfe16149d38dd3032256fc0c88c271da2122c79e8e57105e39ec6f18c2f0b0a16ec7df93a71ba6576c4a683a71db2340c9278e7f03223a2c2c28fbf178e3fbc67286bb1e763fe49168805240230fc9be91beab7f4a0467d95bf1fde33a498d8a1f120244ec4a68f591f623e242b4951b2bc232a4986531b9cae30ec74793f726fd48f67d282ad0bc648f493387f108421d6403792011fea405c2ca8c2118b63b9c9408e2f19f64c6c8118957168646f298dccfb0d4230ec747937f1c223fec9fb819d077e4c6c00651bd9a0e42cc0068fe9237a4ff298dcf1d27ad3b9e5e385e3184e468c9169552ab7f06442c2800d17123ec46df8ff72b7d46fe5d58e7d0cf5576e5e38deb17423fdc80090bd18763a3c6ea875126fe004481495db1bba385470f92d3237d46f62b4843f22c5498693095a1aa7641bc8c08bad1e1a4154ad094e2a6f72f1c9bd5277984a5292ae8ccfb2ba13ebe22b8e910f4a12347f08f571d32067c878828124e9532ea8a81a70322532c71f9000a4c349847d7875b08ae3d947b5868f24ee366c75f8fd920b149de347932f1fb24162930c75b08ae3d947b5868f1f5e34ec5cf926124ee46f4773931aab1339a4807531ba63635a46b38e5b19fa38bc4158cb31b320054771904112be329492393151c8236fc6d2531b9cb633f4717882b0eb6115c7b28d9b263639846588e292b1253ec652930f1a815626717958929dd3b9e8de8e5b24ee33f47178b9f1f5e1d6c22b8f651ed61a3c69d92612a4a3b9c5908e7b058a1b5cab5902b1b363094a528d111a2a359c6b48ebf1e863c5c0da90410fce0fa47968ee31f62400c90584db0f9e2534acf5587a81e384c95590af2b0d38de5b78a7123bd567e00a8ecf0eee20ac659959f252e3ddc8a08e371c6638d48ed912b148235343c090c323be44f46518d3311ae12ac7ad51bd973e3ebc3ad84571eca3dac3478d3b24c249dca928fbf178e3b9c0ba959b237a579cacd8ee70eb6115c7b28f6b1f5e49dc8de8b9f0d1e34ec930882b2a4a3efc8388175196615bc8528b9f0d1e34ec9308cc51b364cbc7ec8f431ee6543468095dcaa1b54347148cc50ade32cc4158c8d1ca255dc4a690451a824574675925aaa1b3fe478b50a5a636366c6888d131abe3afc8528fd92a1a3d3c7b9902b21165574a4a856f10565614a0787511fda372a845cc230eb6115c7b2931b1b363afc7a18d151a222c84a52954f1e2e4614728945d2115579e7af95e72636366c75f8fd91ee6308c9df8df91e51579e41591812a4a1a3c5e381750eb6115c6628e291b364cbc7ec8f431e9e3dcc9df8de71ff23e4c78b9577034e579c793902aab0b05d485c51bdaa4a41c43478bc71bd62c843ad84571eca39ec16286d7068e55ac8158d9b1c2e357c6b48ebf1fb23dcc9e08e0f2a9e3adc8c28de3281246b48de937f0db63acaaa7cc231c1e276c95052779f5e54947df9181173e1d6c22b8f651ed61a3c69d9261178e3b9c07988151e0e309c93b875b08ae3d947b5868f1f5e34ec5cf8f072a4a3efc9308ee70322)))) (q (q (ReplayFast.packedGroup 6 0x56bc72b874b178e20145aa922d2b8647ac7fc8dd52b2e3ceca8a8c9b1932296425d87d7228235cc94a55af9e6a402c77f8f42ab9f5734a7555bdab7a3cf2ae6ce2f19f6565400687d727fa014c96c5261a0de46047df92611fde41bc8c094ff2b9a309cad08fbf268638a45d68f0d2b02538c6dc81911ac2358cae7906f230253fcae68c27175a3c34ad0958129c636e40c88e8b1f7e4d0c9d38bc72b5e3cf43a595a31cae571c6f395c316aa4804787937d1d22084cad355cfa9d6396cae78f3d2b7a56e400895c51baa25340d38a5315763ec476790271dfa39c480f5261a0163bfc7a155cf9cb635846b1874b19f6573caca4fef9fde49848c0953b20dd49869308cc719923fbc82a94e31f7e53c27f7c75b08ae49847b28f6b1fde460483795251996366c6648cc70d1e34eca718db9173e57047838c6f09e203cc590817519663f6499790591e8631b46348bdb178e4d347c993cd196614bc34b856f04a2280ca9b53cd9ebe4efc9e68c571bd237e4128882b17563dcc67e8e5b26252eae41582510b0a178c659852f20de1a3c5f58c231ff24a9478b8e7d1ca255dc989894d034e0e9c5298d01208a2eac76792592056457491987a50d363ebc741920d14d64502a9bd15d1b924222637cc6f18da31a48c0906f20e2460c97f9537266a49cc82d8fa1230241bc8389337196614bc3478fd9265e41647b28e37196614bc3478fd9265e41648c086970ade42947b982511d1e45746808015205636fc621942b211138de7af8251105638dc2f1906f20e22f1c61190571e9239b4aa9816f2b8647ac7c98de90e22021c9078ef09c6f3dcc7178cfd2b3e4562852cd4f1cc632cc7178cfd287e430a672d13b143e240467255c1a4c21d6c22b8f651ed61a3c6658fef230241bc6cd8fd9265e41646138c6d1d6e33246638d3b29c636e461b8c312a4a41c45e3959b2b823d7c15685e3214a1d6c22b8f651fde57047af85e3055a49847b5868f199646048378d9b1fb24cbc82c8c271992331c69d94e31b7230dc6188bc71a0e16143288e571c6e20540ba84f1277e480486a85951bd237e47f08e731842489491e4e379cae49843288cc9198e1d6c22b8f651ed61a3c7f7918120de34eca718db90b0a178c6658d9b1fb24cbc82c8c6f18da31a48389183178e2facacd92ff266e54dc99a927320b63e8471b906f20e2395c74285e318da30dc618905725623d247c980871cda38ac38895530c8248b403390f31d3206747804e379ee633ec51e8fcf1ed247244a681a7074e3ec476c8f11213a3a8471b8eab2606551a852d02b0b0a42942f182ad184e4cbc7a18c6f18da31a461b8c31186641bc8389183178e115c73d89fb26f620544028b55246e4bfca9b922f23ca570c05b93351ed249cca5285951f264cc4874905b1e2e30841d987191d563e847e38e5124ea0cac9b350a5a14a20540ba84f1277e4d349008d9f0b2a37a46fc8f931fc2308462d95111ee628f472d8da51eb2404463486a126fe384475980871cda0efc7b850a58b0a0ab4613932f18de31b46348c31186641bc8389183178e115c97f9537266a49cc82d8fa11a9e429497f8c2720de41c45e3905718864c6c7c98d9f1c563da412d956aa14b3dcc51e8e5b214a353c6138bc70a2257dcae18f931cde538452492df034d57de5aa92012a523f840a395f71e8d42967b485911b3e54b48e492370c2e1c640d380b71f26551c87487111d56536a808cc270c1a54a412d81471e8d54466138f289e8f42f47a39126a44b309c79451c988ae3694aa18e2b2be93f3e6a78e570b36144485987d717124b7c6df91879c923692780cf0122695706930875b08ae3d947b5868f19963fbc8c0906f1b363f649979059184e33246638d3b29c636e461b8c332a4a41c45e3959b240657047b991872056161472d8fcf24c23324663875b08ae3d947b5868f1fde46048378d3b29c636e46658d9b1fb24cbc82c9525230e40ac2c2959b2b823dcc5e38c33186e480c6138f4320e239ec4fd91c9102a2c84a3894a5244a06d478b4fcf9eb64bfca9b93351f9e47242c88f689f9f163489d8a1f12023d647e751c998de31b46348c31186641bc8389183178e4bfca9b93351ed249cc82d8a631b3e3e845aa92372b8602dc7c990e91d563ee28c3d2611992331c3ad84571eca3dac3478fef230241bc69d94e31b72332c6cd932f1fb2566ca9295c11ee641646368c6920e239543288f5b230d57065e38c33186e1a3c7ec932f20b2480c6138585032257040c88bc7186630dc9018c6d186241bc8388beb1d0a194472b8f5b2bce298c68191c8ab8340ac7078c431f26280c17a95c118863e4c17a8a031c564cbc7a18e7b2a223c5c728912b02e24042ae0d0bd129a3e2488c911d28e23a84402922d254d579e61381712bce4ac47c98a0305ea5702901ce890276480c7f055e79d0e00447c98a032b813d6e0c88bc7102a4d3490094711f263f8450182f5200204ec80851c99cae31bc6368c6923064bfca9b93351ed249cc82d8a1f12023f747d0506da69a3e4a62fc805245a3ca2987ce6d201d55ae3068c6f18da31a48c192ff266e54dc99a8f4924e6416c6a693331ce23e8409c8a491efd50b67b492ff02ea3caa6cfca630b22439a719c9192161480e09988ed24024344901879ca63720149168f2a9fdf3efcae492611f7e) (q (ReplayFast.packedGroup 6 0x566ca928fbf17ca2f6ca9a8f4f2a624614ae693811ee6396cae94f699ebe0ab42f18f69102a13c49a693bf2402367c2ca8f931bd23f846108c5b1b4a40444a68e11010e39c41df92849ed3396c51e858520e2115c97f8f690a8e47242f18bc71ac641c48c19273186230d46f3952b1bba3a640dc851f0dfa42f493a954722e22b141d389e11c0e53128e4cf930c1a096c48c8f469ed3396c51e8c27178e4cbc7a18f690b224724aec894d083a33fc7d88f17036a53baae8d1851fde35946e38d9b17ca1d6c22b8f652a722f6c7b5868f2a6a3f647a795312a4a3efc8c08bc71ac635844a895d11caa33ec7af9025171236fc2c28a3d1b4a42f47158e992be94e066139181178e41c422b8f652702310c7c98585263630dc61981912406280c17a90bd129a3e240b89118a6373d7c156931b2402367c86a8fe1285a39cc57589570c1a096c8089127193a19bc2b4906b244e360c8af5381a30241c463a84571eca40ac4a88e5727022f1c61b8c3117c230cc0c892031eb64bfcaf38a6302663da4a3e8fe0a7033d7c6138bc71a92554c916880524023f840518d0311060eb480655cd984e46143ad84571eca3fbc6b28dc71b3654e47b5868f1fb23d3c5f28bdb2a6a54c4a928fbf23024cbc7a19071186230ccacd8e7b2b9a39ec6138bc72a7a40ac9c08e0f25fe27ec7b48c5f1b3d57367b995cd205627ec51e8e5b19fe574c7af82ad26f6576440a9237083a4bfc05b8f171ed2440c0da8fb2ab9b1d6c22b8f651fde35946e38d9b1ed61a3c7ec8f4f2a794be670492f8a30b371c3ad84571eca3fbc6b28d9b1ed61a3c7ec932f20b2371c3ad84571eca3fbc6b28d9b2a723dac3478be117b64614ae68cb117ca54d47ec8f4f2a623234a928fbf1ac64cbc6b0882b2a9238a4acc902b20761d6c22b91810d1e3f645f28bdb2a6a3d3ca9895491056310c7c995152bf140ee7b98e2f19fa40eca7d8dbb12be4c2c80f87dcabf32e446cc55cd9b8e1d6c22b8f651fde35946cd8f6b0d1e3f6499790591b8e1d6c22b8f651fde35946cd95391ed61a3c5f08bdb230a38a4a9a8be51e0e39847ec8f4f2a6254947df9181178e4cbc61b8c3120e2566c61395cd196a57e46e38fef1aca366c5f2875b08ae3d945ed8f6b0d1e54d47ec8f4f2a624cbc66c8f731cb6574aafccf5f055a178cafc85e3178e4cbc40a880516aa4cdc91691eb2be637e47948f72abf3367c9bd8e7b2bf2309c9bd8e7b178e367c65a8e291aca366c838875b08ae310c7c9942d1576096ca948ac51db957e67b98e2f147a396cafc8f6925fe13c49a685951f26308455d8cff2b6d3ece7d994ee99b33fbc6e3875b08ae3d946b28d9b2a723daca928fbf2b9a2f945ed868f2a6a3f647a79531230257a466c55cd9c5239846b28d9b17ca2f6c34795351fb23d3ca98932f2a4a31d4815953d1cae32d4ae68cb5184e38a48c0932f186e30c45f090710eb6115c7b28e7f256230dc6188be103223d6c99b914ea5633d7c15685e320ae4ac47c98abb2a964afc99b92411f6e3d240438e71226a44f40cf8f96ab9b57347b94dc79fde371c8379181175a3c34ad08beb20ca41bc8c08fbf2b9e5722832d05529c63efc5ac906522fa2f5c6d49176a6b31c0c47c55979a923414784ccb304a23914a1f8e391c824c4aae7d06f23022eb47868fef2b02538c6dc95a1173e573c7838fbf178e3c248379181175a3c34ac094e31b7220ac2978d0112a2542c67b8cf32b1d3c2679e932729d63c246f19597105609442978e8b196615bc8ae80151b7e42246eb95c302de3c9aacbcfa50bc647ac0b78f269e1332fc78494b6a64f20ac128852f1ac2358c7178cfd1cb632cc76491592626257c5c88e41262a4c9aae7d5a120de46046138cbf2b9e3fbc83791812b023efcacb94eb26b256845d68f0d29c636e42c293a71ac2358c4a8865119f65744aca8fa5001a0f7484b8fb1242e32846d155cf9e7a573ca5b94731e85574e6a481710c4233fc7888f2d068a30146ba90c4ab2f41bc8c095a1184e565c9ac95a120de46045d68f0d1fde5604a718db92b36574c72b865112a21614613906f23023efc9d38dd3178e3b9c6178de31da220bcaed83a71b7e496476c92951aee35cc8c9884b19423fd48a092011e76382c62f55db9d16395c32890bd2bb6375c9a685ba9dcf41bc8c08cbf296e51cc7a155d39f4a574c6f18ee6ab2f3cf4ae7906f2302574aad7cdbf23254d6683791811f7e2eb4786958129c636e451e94eb2b4241bc8c08bad1e1a5604a718db903223e94ae98de31dcd573e2458ed0a9d73bfc94055d3997e52dca398f42a12f178c5e38beb15d63fd49008b5523d6378c84b4fd38ea23f4a930c4d326f14ef6658882b068e4ef2ad0d06f23023efcae495a11fde41bc8c094ff1f7e4d0cac08b9f24c23c1c6588bad1e1a538c6dc95d31f4a20ac1a395991e7a53ac61283471056383cae78de71baa54545c88d98a9d753ac7178cfd29f64d646a055cf8bc62f1c8f5816f1e51574e7f7906f23025684ac08b9f24c23c1c7df8bad1e1a538c6dc94ff26861a5cae983472b3253aca658f3d1baa570c0b78f26ab7b48a41a255d98bc62f1c9bd880516aa48bcaec91eaa4c341bc8c08fbf2b9241bc8c08fef2b4249847d285e3175a3c34ac094e31b723efca7f95bd268638a465a8e610e96573c9a18c270bc6) (ReplayFast.packedGroup 6 0x51f45908f451d7e332c6628eab286e40ac877d55d21dd3d263b38f48ab6f333c6668e870bc643245ac91889e93426c7c38fef0d4230e47a08f492b6e57a47ba95b71a0a333c6668c5f174a3c2c6dc882b0dae529a926cf8f1ebd57a6af48b43267251f40ba8d651abe359c7c38fef18763f0c68286a118723d04926940f217250047e68ebf199e33349588f4f1ee6317c5d28f0b1b720a3436b94a79a263444a5352b1a8fa0fac7ec939b0d1e384c7b58f331f1e147c70f8eaeabd334146898d11199e33348b2866f208a53ec713524d9a8a344c68885c5249950067f78f870d4230e47a0896b1a8a345c6888ccf199a32cc38188f9057e03349118f9520a156de99c901b1fde3e1c3508c391e8235146828fcd1ace30ec7e1947d1aca357c6678ccd1996331493895b71d52171473494011fde3e1c3508c391e8256dc9388fcd2bd24ac47c755e99f7a57a499c8f6b0d1e3f647a78e690b8a3aa47a48d451a0a359c61d8fc328fa2c8475f8f43199633142548e5f272a50dcaec955d280e36cc7c8940320b157a6af48f5ea803475c6dc91890c9e538c8588c5f286e3d3c7ec939b0d1e4d847b58f8f0aa6500425490791e6556de99c8fef1f0e1a849388c391e823d247e68d6718763f0ca3e83eb05ca3ef46b28d5f281e52bc7598eb7068656dc5ac954b1f1e5684750896b20961c647af55a1a6723e1c7e6947d05ca3fbc35092711aca357c6b38c3b1f86503c61c8f411e9252bc7598eb7068656dc5ac954b1f1e3ef48c08f931a8a568477093591ed61a3c7ec95b71a0a51f41f58fbd1d7e35a46b38e011bf24244757842b047a1eac4158f5f1ee6368472d88e52bc94d665e3947d1f7a345c68893bf1ebe32cc9ac55a19a0a35946af81a706b2193c2aa90b122ce56846f4882b058a395c88a50659cb64a2aad0cb59178e51f47de91a1277e3a1c8288f5eaa97379c00892eeab6f426c6828fcd28fa0fac6678ccd23ae36e43f394e318be3d3c7ec868f1ed63e3c4e78e1f1d5e412c7028e151d4210ac7aa95b71e653d2699c8d451a0a359c7c38fef18763f0c3508d651abe344c6888ccf199a3aac7a493391d5635146828fcd1ace3e1c7f78c3b1f861a8475f8f431aca357c9588f8f2a9634146898d1122ca19bc82294faaa9749c49ff95d9229e503c2e28e692a953d268eb880b0c9e459485892710b8a453ca07554b9cb24e528a7d47d1aca357c53694af27dd4ac65ac934d28f94bbe70f89cf25dd57a634b8fecab6f1df49454edda2b6325c6dd4d33a14234cc88452d5a8fa387447392d49f9b30e47e6552983be4b527e6cf871fde1a847a087671f9957ce1a18a6d20954cde34590e49f9b345468880871a9a3f3481d4cd9a7223aca985c5c51cbe4422a7dc82b0dae350281dcd171a2232cc47c4fb3a50a27aa62fcec119963314a08547da672359c6b28d5f1ff630ec7e153f39d1635a46b38d151a223d5c9f989eb066a3e3492b53f39a2a34449f98f56abcf39643c5909ca2bf39a43fd93b9244f1f948845287a4823edc7cb8f569e0f3ac47834ba79d8257647a1927ca65b3eb47c086a09f07347461c90469fe353fc7df9342a67f2eb47868db929c63efca7850b798764f249a094471e9e42dca1a932b297a39ec6948f811a5633ec72a94832976427285bd05f216e4e3c7c38dc1297a39ec67d8e2f1a0e3a4411782ad267e4f4456c8cb31a9250fc8ad50b799f639547489432aae755cc6939339216e3f0a99cc4450d4230e483893391fde3fc468d8f409fe341c499c8fef1f063fc29d3cccb203633149ad4dd396f2406e84d901aa0e341c483791811ba64cb49d34ba5974a2e845ac8ba7250d41ae5d68f0d2a9950b694192cea407403c2f6531ba5060332aface311a9a495298ccbd917be4c6498255d99dfe3dac81554c5a23a28b488b5547a0563bfaa95ce2b23b9533676a94cca4e7394479d51839792378c9df4ce199c242f28e4c547293538467208da4a91f3aac7e2948f22514d86184829126c1508e62e94229f8b16eca8390291ab23f126dac3471b6937261c38347196238a407689011b76372488a5011a052387c759950709a650927b4ce23284957468f58f09874643ca621c22f146243daa92ccb30a9e0db48ad539d9c124e72ae6cb3523b5452e7cf914aab3722fc7fd55359c2642bc95580271fe54616705897b2549371e6168bc71bc6122c6e34ef39de6458aa10cc2d0a2e50826e3d57b23413b7e76f91289fdf1d6c22b8f651fde35946e38d9b265e3dac3478fd920b246147f78d651b8e366c3ad84571eca3dac3478fd91e9e2f6ca9a8be52a62566c783932f2b9a4c9c7b955cd9fde35946e38d9b0eb6115c7b295391ed61a3c7ec8f4f230a2f6ca9a8be52b363c1cae682512a6254947df918118863e4c6828cb31c5620ac297915926263c2471f80530f02483a9c0ccb30ade4572ae6cdc71fde1d6c22b8f651aca366c5ed8f6b0d1e54d45f2959b1e0e54948158d01230a25447ec8f4f2a6214bc415950b19ee33ccac7559b9fde35946e38d9b0eb6115c7b28f6b0d1e3f649979059184e46143ad84571eca3fbc6b28dc71b3654e47b5868f1fb23d3c5f28bdb2a6a54c4a928fbf23022f1c9978c37186241c4acd86a12b9a4e047b995d12056161451e8e5b1ed23fbc6b28dc71b364cbc3ad84571eca54e47b5868f1fb2))) (q (q (ReplayFast.packedGroup 6 0x4c36734930cab43235c363903ea6370e64884903f1cd2235c69655b7a672359c61d8fc31aca357cadb940f2636568480d8df91e923fbca3e88151f0e1a846658cc5249a3d3c7ec868f1ed64d641a9815b0ea249c47c78f33280e453c615956ea6b33dac7a4947d199e33345d28f0b1e0e41545df91a1294e3e3c32c85e31e6549367a4947d1f7a333c6668c5f0ea22e947858f0702b641545df934d277e4932ad0d339213635946af8d6718763f0cadb940f1d7e3dcc7aa8fd90d1e39966678c5f174a333478590551ed651f40ad934d1f1d501e9a6947ca94f4d34a3e531ba67235946af8d6718763f0cadb940f2636529c7a49407229e3f3462f8f4f1fb21a3c7b5947d269a056c7c754a7a672426c98d8d651abe359c7c38fef18763f0cadb940f1d323d24a3e80f30d423afc6678ccd1ee63d547ec8c5f0d1e2e947858f071ed641549a7927114c6529c79986591cc9501ea3e817518564a9a7e6d47d02ea3c1c61592a6a94f178c879531ba672426c6b28d5f1ace30ec7e195b7281e3d2498d94a7213651f40ba8f5518563ca298dcf0718be3d3c7aa8fd90d1e19043a88f32a29f4e9c6678ccd16b2500697d9054a94f4ce46678c5f174a333478590551aca357c6b38c3b1f8656dca07947d1d7e529ca3e8175217d529e7b98fd90d1e3dac9a6815b1f1d56de84d8f49274e333c66695b721363d247f7947d05ca3e1c35094a71fb21a3c7b594011bf238547aa8c5f1e0e2efca7492712a963e3c50193bf1e65500699c8f871d32529c7ec868f1ed6359c7f78c3b1f861a849a7940124e2387c8a78f8f19b210ac5018f32a8034ce47c38e991ace3fbc61d8fc328fa0fac350934f24e2453c75755b796b24154a7192fb18be3d54615955ca1df35946af8a6d16d64fbaaaece1528fa05d479454e9977e3daca3e890104b63ccca748f8ea5ab309c5df947d102a439aa66c82f29314d3e7b5947d269a096c7c74e65a79e3e3a66cd47d07d635946af8cd8a94f3d24a3e81751d7e3d3c7b98c5f1c2a42fc7834f49a672359c7f78c3b1f8651f41f58ebf1aca357c7a48e99294e3d3c6828e65281e4d3c7b98e15047a1d9c66c93391f0e359c61d8fc3199e317c5d28ccd1e1632cc6dc86a11d56453c93886b529993366757904b1c3633629a7cf871fde4cec66794a71e9e317c5d28ccd1e1636e41468d651a0a41941f48f2d1dc648441a28015269e346496a534f999e529c7a78c5f174a33347858db91ace3e1c7f78d0526760a348328d690fce30fc8ef552b9ce254aa99dc6a1077e4cea732ce651fde4d3c66794a71e9e317c5d28ccd1e1636e47a48ebf1ee619043a88f3326721a3c7548d051ace3e1c61d8fc30d4255747a2534fa6723fbc7c386a11ace30ec7548d05199e529c7a78c5f174a33347858db91e923f0c7a28ebf269e39947b987511e661a3caaec3531056397c938955d21de40ac162909d001a41146cc4e659f0e3fbc3508c391e82171466794a71e9e317c5d28ccd1e1636e46828e5d1e223b8c00a8f2d068a359461f83e924224b529a7cfef1f0e1a8461c8f410b8a30fc6828ccf294e3d3c62f8ba5199a3c2c6dc8ebf1aca4d3c66794a71e9e317c5d28ccd1e164154a3e81751cca333ca538f4f18be2e946668f0b20aa3fbc7c386a118723d0473485c51a8a3d2474c947d01e605d460a95b7277e43d46fc92b09ccb3ca46fc917ea69f3dcc72e8f1107d23cb47719211068a005496ac28d1a8a34143b38ef1218a0c8c94952b198aa4ada977c1d1213940ee1a1904aa94f4ce47ec868f1e92359c7c38fef18763f0c3508d651abe333c66694a7248a03343b38d4920764bbc93892b10ff64b54a0752b1a6723fbc7c386a125de49c46598767199a333ca539245019a352481d8c7b06f6475c3278b911a0a3f643478f6b1e92359c61d8fc328fa35946af8f8f25623a1c6828c3d18b64d3c7328ea1034642c40d68dbaa5633d04698870321623aac5a192b11512503a977d339199a333ca539245019a1d9c6a4903b1d0e36e4a7191d70c9e34147ec868f1ed63d2474c8d6718763f0ca3e83eb05ca35946af92ef2672406c6a48fd90d1e3dac7b284571d32359c61d8fc31996331475495e921623aaca1b939b26c250040ad8f8ea5df503c8a792d51f1e387c9778df91d5d4b567438f491f0e3fbc350808702fe3d0496a8f32a803406ca3e8aa51aca357c6658cc50aa6508ca2e8eb31e0a3adc9b99278a94f3f643478f6b1e923a64a3e80f316b2529c74884e90cee3ccc6ca85e30d1643c2a53cfd90d1e3dac7b2845717da4e4c7f78f871fb21a3c7b58f6508ae1a84a539271280257a46a48b5928fa39a498d8087269a3e3a98dd31b2075500699c8d4916b23d9422b8f491d32359c61d8fc328fa0fac1728d651abe503caa5914f295e3e3c7598eb7280239c4043903b068603348258ea1250550065f69392abd32fb4af454a7a67234147c38fd90d1e3dac7a48d671fde30ec7e186a11aca357c6598d49294e2d647b58f4928fa1fec9a68f8ea94f503ca5386b51e91529e76e94cd17223aac5a18ee1273640ec70994a71eca3a64a3e83eb1aca357c2cf84491b423e3c70f942321f23acc3a38eb6a94f30e47a08087256157a62e29392a99b344c68894cd1db943be7ec8f4f28fa2c8475f8d651abe332c66293ff21dd55763478fd91e9e) (ReplayFast.packedGroup 6 0x396c78854e98cde53a4893536596b241548eb94e30fae4d949cd8cfb168651aaaaed4a71f0e3fbc3508d131a22333c6668c5f174a3c2c6dc905519fe4cecaae8e7b147a41947d8866f2aa249c4a748919224d55466658cc52aa1557699c8cc51f0e332caae8e991fde1a846678c5f174a33347859055269e49c45318bbf1ed63d946b38c3b1f8651f455288151aca357c732934d21ce435ca078f8f1dca43bc0cf8db3220a36842878f90aabb3e1c7f794a7267633fc6678c5f174a33347858db92aba333c62f8ba5199a3c2c82a8f6b28fa345468887e71d9e401c2468f57269a3e3a803cfef1f0e1a8480393391e5a0d147d8866f1ace3e1c7f78c3b1a92529c99d8cff199e317c5d28ccd1e1641547e1947d102a3afc6658cc5123242c44a292032b524162803d27114c63cb41a284db0fce359c6a494a7267633fc6678c5f174a333478590551b723daca3e88151ad2332c6629007218a3ccc8c190d7269a36cc7c78f912a5e14fc0708d94aabb396c78854a7a1364ce46b28d5f1ace30ec7e194a7281e3afcaae8f731fb21a3c7b58f6508ae3d5462f8f491e0e56dc5f695e928e6511460f8c2d27363964a1b95e52725511684d9473294e55747aa8c5f1f0e3afc7b98fd90d1e3dac7a48f072b6e3fbc350944521364ce4a398fef1aca357c6b38c3b1f86529ca078ebf2aba3dcc7ec868f1ed63d9422b95e9199e3d5462f8ba5199a3c2c82a8f491e0e2efc6dc95b71b523b0ca03947d109e0aac7678f95212e55648285407a80e2fb468b8d130276458464b8fed2725501e0998d94a88b3ccca228ec3280e256c9385473a1363fbca53955d1eaa317c75f8f731fb21a3c7b58f491e0e56dc7488ec321364ce46b28d5f1ace3fbc61d8fc3294e503c667955d1eaa317c5d28ccd1e1641547a48f07177e3afc7b98fd90d1e3dacadb947d01e630b49cd8171075a3964a1b8f331b2a51cc7904ec3a67235946af8d6718763f0ca078f6508ae57a46678c5f174a33347859055177e51f440a8ccb198a36a48738e7b2ab64e6c72c94371a064424761909ca94f426c667955d1eaa317c5d28ccd1e16415475f8f731fb21a3c7b5947d01e6529c7738f3308563c841d68d949dcf426ca538fef1f0e1a8461c8f411d7e55747b98fd90d1e3dac7b284571eaa56dc68a8d11143e49c47738f8f1ce22abc7ab89eb261a368a773cccf18be2e946668f0b20aa51f4172954aa94f426c7f78f870d4230e47a08ebf2aba3dcc7ec868f294e3ccc7738ccf1eaa317c5d28ccd1e1641547a48f07177e36e47b595b728fa468474393f3199e317c5d28ccd1e1641549a6947ca7e73e3c0c893f29dcf426c667955d1eaa317c5d28ccd1e1641546dc8ebf1ee63f643478f6b2b6e379c7c78191155e4fca901d47d164235946af8d131a223f5490154a7a1364ce47c38fef199e55747aa8c5f174a333478590551e923c1c5df8ebf1ee656dc6b38c3b1f8651f43509445234237e466c940724e1336621590ef0e323362a22d09b199e55747aa8c5f174a333478585e320a9501e6678c5f174a33347859055177e51f459088151a22332c66291a11bf2378c6d98f9128424e6c7efce571fbd480e893939b1cf655be6169586aabb4ce46b38c3b1f8635946af955d2b6e55bc7c38fef28fa480c1fb8175280e51147948e0f0d423d047348e871d7e3d0c68a8d11294e35342e28399250a57644f58ee6aadf56dc80d8ccd199e4154a718c5f1e9e3f643478f8716b2475c4058f49229e30ac7f7947d02ea20543508d131a22332c662956f21363334667905529c6317c7a78b591cbe3fbc7a4914f26364934ad08dcf28fa05d47fc8f74aadf3ccc320956f254e49c4707939b0f164d62aaed40f21363d24aae8c2b18463c1c7ba8c5ea61b2fb44b593929dcf3d5c7c754459e9230ac6148f070732511462f5203978e501c7a4947d231e3c1c62f8f4f240651f46fc91a0a407480c61483992735480ea3e81751e5131062db8fecabd7397c68a8d111c5657ac92e518f82ea463c85f4fcd98465582ae7cbc7277e3804a9454079e923e1c7f7947d02ea1a84a038f0718562efcae78fcd1d423a1c6208f411cd24c2c6a292029f9b46846fc8f28ab9f397ca0395cf1e923c1c5df8c2b199e2e846668f0b1b7251f47de8d151a223f346fc8e0b1c1e468474394a71dce397c7f7947d102a3e1c3508fbd23023afc7a18191261a35a46b38d151a2234b2986cf8f1f263dacaec84570d1e3c5c3bb930d000e3d6485e8e7b1506439c5319270a61b2fb498693929dcf3d7c7b28f8f08ae39ac7ab813924be57a488454739d4251f47c386a11b5244243f285ed1d9e425c8d08e8718823d046d1cd452509425e68a8d111bd2379c8998f8e9b5351f47c386a11cd639a47c78f411bce080c8d04d2d9cd63d5c09c925f221234cc3d98d2ca2fb480c88455cf9e923c1c5df947d0c823f346fc93bea80f317c7a78fd90d1e3dac7b28457280e3e3c7358d151a22397c71591330272497caf49108abcb39a46a29394a6b32a0c898524da036317c7a78c2b1f0e51f459086a1199633147558399128a4e6c938936125554c6e6668ccf20aa538c62f8f4f1c16383c6e7939b199a333c82a94e318be3d3c7ec868f1ed63d9422b8b5923ae17b48c48d691ace57a498d55a1999e33348eb85ed231235a46b395a11a5a)) (q (ReplayFast.packedGroup 6 0x30a464890b30fae52ec8ec8bed28eb3dd4a3a54ab9b622f5c5ee9304a7cb36c45ec8bdf2609365e6a490b0976b2f1c9df5461a06e416461181752aa536de7078c29254d2fb682c9036a6cb0e1c694936517da3ad47c08175199636dc7c38d291b6253c475a81751f02374422b8f651a5630eca5193c928c24e6c8158f4f048646047af8bb51f0e3ad40798dd108ae52f473d8d9710b612a49f393e51f252ed69b486411f0e2f645eb80f302ea374422b8d2b1a52460c25493e704d63e4c5da8d8b106e22fca55909e9b6f3244a1d906f2302090c3478fd91b6d2ed670a8719256e2ed487b54619c1e30a47944ccba13636c4a5e90371a563dcc7aa93db18764e6ca5193c9260f0a44184930497db4ce49b28eab070e52f46d88d2b18763f947e193db19223c8c7078c290c824a9c0ba9077284e24447a792a317f64c14148948b26814d9699c8eab070e34ac9b28bed1a5634a4ab993491f012fb661d8fe51f864f6c79186411e922fb463a8cc507d60d0c825871916864d025f6d3391a5630ec7a48fc31d562fb499c8e150c8234ac61d8fc31fca4c1c81b817524264adc6658e1b28c241625f6c0a31f9133160ce8ffa99970fac62991109e934ce4a1b8fc2a693520c0ce80a326914d966958d2918764d94a418f80a6cb426c99c90711e9e34ac61d8fc3284e0fac0ba8f551d56347c7f28f230c822d0ca1b8dcb1c2a1c6495b8c5320954f6e84d8db11d8240dc7b98f5528ea4f6c9954f87a1363e1c9b28f49199633149958fe5286a2fb476b8935070e4e3c7aa4f49a1364d946658cc5265650d47a48f55126a3b5a7a4cf491f0e4d947f2947d02ea344415f92a71fd2383c6b38c909e93426c9b28ccb198a4cac6118f749acf4ce46659365286a34046b38c3b1f8652f473d947d02ea42cca1b8e15254d34466659365286a34446598ed2a71f19049c74ed7a6ca52f473d8ccb286a34446598ed31dae36629b2ccc526ca1a3c7ec8f4f199651f47a48c5f1e0e333c5d28ccd1e1641547a294a72056556c6168bbf102a439caf68df9170a4682af6cf4926ca1a3c7ec8f4f18be3c1c7a294a7205630b46658cc52ab6333c5d28ccd1e1641545df947d16422054a1095eca94f529c67d93650d1e3f647a78c5f1e923c1c7c38fef0d4253a473d955129fa49c2a74d33929d2333c9b2868f1fb23d3c62f8ba5199a3c2c82a8f491e0e3a442468d69294e395467d8bbf1b72359c7c38fef18763f0ca3e88151f7a46046b28d5f1a2a34446658cc521ae439c9a68ee51b663e4499d83ad0a7e3c446ca8fa30fce3d7c76793bf1eae37e466c914f281d53a6a5393650d1e3f647a78c5f19f63d247838f871fde1a84a748ebf1cf65544a7e92709d7f333c9b2868f1fb23d3c62f8ba5199a3c2c82a8f491e0e3afc96a9058a9d3529c72a8cfb1e924d943478fd91e9e317c7838fef1f0e1a8499d94e91a9227e48588b4314c649c2689ca832bcd35a6a538e5519f6333c9b2868f1fb23d3c62f8ba5199a3c2c82a8db91e923c1c6b38f871fde1a8475f8d691a263444aea866f02e2577c938955114c64b5482c53a78e06403a8a7cd151a2238ac735815b22654d9699c8f4926ca453c5e38ccf274e33345d090831b723e1c7b594a71c5e359c7f78c3b1f8651f43508d651abe4d347c78da9281e55747b5947d1e924d948a7934d1f1e280ca538ccf274e33347a49365229e2e848418db91ed651f49a68f8f1a2a344472d9097294e35a46b38fb1204e495c01593b8a12f27ac17a8f56aabb3ccc2f193bf1c0237a46f88df91cb628f466c90311e8239c4aae909699b34ce46b38f8718763f0c350825b19b249c29dcce71277136a67b5947d1e924d948a7934d1f1e2f1c66793a7199a2e848418db9294e3fbc6d495eb1cba2f1c717947d1a2a344466693bf1bd237c451e815b2aba44caaf5cf3313aa19642c68e5d1a2a344471595eb24ba32944f58fb1251955764f5853b1f623d648958ca50eee53bc9768ced2455489e7d89226aadf1a2c21590f6aa3f3974734951ea6cb4ce480d93651fde3e1c350956f24e255747a78f6b1eca529c6b38c3b1f8651f41f582e5199e33346658cc519fe4cec9a78eab27fe399473d956d0b222e94785939b1b724154a1b8f11147a2efc7d8894d2a963e3c8008e2b1e663694abb8719165a373c9df8dd91b4139967c38fef0d4255bc938936528fa20545e18a6321cd4ffea3e8b211c0a39549cd859125554d3e99c94a719fe4d947f78f870d4255bc938955d1e9e359c61d8fc328fa2c846b28d5f269e4e6c9ff859125563814a7489f91cc94d3ea538cff26ca3954a748b8913f251ac73d934f180a3cca877cd4922d139969a78c051e654d9684d955d184e3dd2ab7d55d1e9e529c7c38fef2ade4d9460f8c2d27364cec6a489191caa42c4a7489f8a6cb4ce4ab793652aba3d3ca538d6718763f0ca3e8b211aca357c73294a719fe55bc9b28e5529d227e49a78c051e6539969cd95871cba53a41378e651a26344458c855722c939969a78f329c673524719534f855a51f440a8bc321cd53a67c38fef294e4cec67f8ccf199a3b8c7889244aadf4ce49b2955d1e9e359c61d8fc328fa2c846b28d5f16862514ab7939aa6cb406caae8f4f294e333c6668ccb198a39ec9b28e7b1a26344448c94e91f0e3fbca53933b19fe333c6668fb11c4e) (ReplayFast.packedGroup 6 0x4d94a5e8e7b1a5634a46868d09248641f461493071852383ca5e8e7b1a56342c6848c3b1f86509c0ba8d99002a3e548638ea1254d4c1e7a79307196652f46828e7b1a56342c6948d0929a636ec9a08c3b002a3e047ca944d218d41f6a898f4f260e41f46cc8eeb0fba4e6456290a9292d490e6598d05213e332c9ed8c291c1e4d94a5e8e7b1a4a347c6dd8015248651b4a5e8e7b1a0a36ec00a8f9517223b846858d0928ee3b2c863875114063a849e38c291c1e34ac9958f4f18763f0ca13817525654cae6958d29260e4cac9a08c3b26023ad47c08ebb1b16009ca11546da8da3c8c6148e0f297a36c498393611e9e4fac0ba8641254d51b683e95131e9e4caca3690a920a63b5aa89cf231a5630ec7e186412a26509a83ed3411d6a05d479454d3a97a39ec64a8c9329a6240483e8ce109b53b4e93c8f04999734a47f28f811d6a30ec9b294bd1cf634ac66594a3282a4f246c58cb31b322e447708ed31ae2530a665d09f19964d947f28eb502ea3b5c7508db69daf52f473d92919a0a35249484ccb9a523f947c0909f1d0a4d947aa8ccb1dae4f2485494979a0a4d94a5e8e7b1a4a347c6598d491b3251dc00a820724863d74a4b50a99a0a39d4a5e8e7b06a6397c6cc9487208a4cac33790a919ce526a84fd365206e427c9b28db11a5634a49fd9365276d4fee6488fe718763f947c08fd929e240ac12193fb28c240dc7749058a8c3362c6828dd108ae3d94a5e8e7b1a9236641038f5d2162104ca308f5ea13f3dcc9db939aa7f734a47f28f811d6a30eca5e8e7b1a56528c9e494151b1652bc75d8cb31b3235c45c88ee127f550567a688bf106e5052774cfe51d6a05d485c53b79a0e3414a5e8e7b1a5634a46598d491b3250fc1038e3b1db24274812819d1ad533867ac8ce0a6cb34149b252499b6e3dca76bd0371ee63d54983939aa6cb4d941c38dd108ae3d94a5e8e7b206e34ac6948ed71ee63d549ed8c3b1fca3ad47c08fd901e61a3c12191811ebe41bc92493b71fca3ad40798719085612a477453b79b16397c983939b21661f5c5c483dd1d9e3d9c9db909f1f2612a454b934d27ce43c46cd8ea10b0649d4030903f221227845f652499ba2115c7b28387206e3b5c7b98c3b27b63f947ec868f04863d7c6948f811eaa4d9469592491dae4f6c9e4903718764d9472f835328de34a47f28f811d42365aa37d1791ba2115c81b8f7327b63f947ec868f048646049b28f55279251bc7c9835320de3d941c38f5f1d6a03cca5e8e7b1b623b0454b934d1b36107c4938eb921ea3e440dc9275070219246e6912ea493362c9e4924908563f947ec868f048646048378eb501e6374422b8e9904b60e747c9927503062a5c87a524988564f246948fe51f023ad461d94bd1cf636c4695924928ce4da477b8bf318863aea5f6ce6724314f9e25493e6a60f52f49838db09887386c62e8027239537367bd8dcca8df0d4c72f94bd1cf638ac84f853b1d9e3d64405912d225e44a4671810f265550e672f9439213d365e6958f4d297a39eca448ebb18ca3adca468d49216152364fc8f1d1ece19bca46903ea913399c6a393949d732fe45fb91a49daf4d941c38dd108ae3d946d88ed71fca3ad40ba94f128c23d7c121868f1fb23ae4a448f271b2e40aaa44d059206d3ae63478fd91d6a05d481b9059271f308c2e892b49b2f52f473d90b3001a3c747508d96a8c340dca3086411fca3ad40ba8db7271e492482c4ee9a1ee43cc49385e31b3549266598db11fca3ad40798dd108ae52f473d8d2b1a5234346848fd927361a3c8598243001a1f5c1ee8ed9230241149248ecf1432456c7748fe51d6a03cc6948f811876374422b8d2b09524f9c7c98eb9213e5222774d3c91dd251bc90c932b26d2151c56c918329363f846cd8e9918854e3e7ba94619fca3ad40ba8c232aa5366e9f294ab04d53e1e73e92b49daf0e1c79193651cf239d4a5e8e7b1a5634946948d1f1dae3e1c6958dc51b3641bc8c082430d1e3f646c9838728c23c8a76bcf8118763f0c76b938f284e3d3c5f690211d0a42cc00687d7208a492478e925124a63b3c8ea91530a9648b4aa95153a2a63a7c6598d4929763b4c8ad90b122de4cac56c92af20a5454e8a98bd522a1408679186411922383c9538a1d02de41dc91c91e9122247ec6958c3b1f86509c7a794bd1cf636c47609021285e34ac61d8fc318e63feca138f4f25fe52f473d8db127d231e49a0948726564da42a38bef289218349e38a9726f150be9518bfb1f224c145f982911ed24d049e3825b285d408697f85bb1a5630ec7e18eb31fe63df47e293e91cce40849a04bed9a5630ec7e1938f284e2fb2996cf8726594d8680d9360a6b7406c9ad4dcb9b9641c299ccd4d272536367c38be1061236329e3cf87278d4ebe7c3875b1b1a4ebc9384d8f9f0e363a97fd2ff267133467c38cd0a31b3e1c8c65279a03649e27aad09b1ea935ae7c38d6aa3373e1c8cd519d9f0e467290ccf87243147867c391e0a3233e1c8c84dd39ba649ea831cf8720c547667c391d89f5b3e1c7d65179a13645e27bad09b1ee93f0e7e19338a8fb3e1c6cd507d9f0e41f26e8cf871ba151d67c385b0a71f3b5c32094bd1cf605d49538e0f192242cc9c794611f0e426c3eb94bd1cf6325464994bb28ea47629c7c1752aa53b5e7c3909b297a39ec64a8c931846)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x427c6e093d118564a9a82fd513213e50d481b8f431a52417c75a8f8102ea559ca1d9497213e50f49e48eef286a332c7a7939b2ace30ec7aa8d03297a39eca4190b31712374422b8f652a263f6434782431ebe55847ba543b9b824f6c791943b283e4f448378f4f18564604a69824319221a3c9538e151c163c5c61d86bb1cae52f473d8d2b1b1653243a88e3517124a52ab0cc3b1d6a05d46948f81297a39ec69595611b9e1aec71a87511f0e362aa41cd291f0234aca41543d987634a47c08d2b294650f484f903726ca3dcc7aa94d32736427ca1a94bd1cf6340c8598fe91fb94d9661d9365287a24046958d291f023d34ab38eb502ea427ca1a94bd1cf6287c5d88fe9289a240450f8bb11fd236dc9cd8e572039513675b8c651d76513460f8c29290138d67288e34a6cb559c81b936520b1513650f94bd1cf634ac6858d090a2244a43378f89289a444a5d8d4bd1cf634ac6948569225e44a42a38511233950f6ab395131ba2115c7b290371ebe090c3478fd91ee64d9482c55679a523e0475a9513213e374422b8f65206e34ac7509567287a559c7508d291f023ad4a898db1213e53c481b8d2b17624604121868f1fb23d3c7b994d31b3640ac9a68dd7176246041218db1213e53c43478fd91e9e534c8158e5719963a8477593c9120252d26ebd43b278e375c61d823d1b163d24a1c543d9ebe3c8c7d2824318761a3c7ec8f4f1ee63bac6658d9b047a4f249a68d8b06a650f25d8d05f213e34ac837947d18762ec47758fd923464f246658eef1eaa3f9c11e8f489763417c837947d1876559c7508d291f023ad484f8dd108ae40dc6958bb120be41bca3e8c3b1d4234a47c0909f1a56342c6848bed20be41bca3e8c3b1d4234a47c0909f297a39ec6958d0b1a12395c5d98e571d422404a5a4bb3a792332c7aa823d1b161d44681909d001a3e240b8911297db3f9ca698f55047a362c72f87511dde4f2458c91131b2e037c4838cf11eba497c8b6903f221235ec5f64bb19fb23d3c7b98ccb1b3608f49e48d8b269a2404a1e51a3987634a47c08d2b29453bae61d8d291f02427c6958f4f1996528c9e4543da8723e4a777d435197e52f464a8eef191e1644148943caacf3a846948f812a26427c6e884571eca40dc69595671d423ad40ba8d291f023baca898db1213e53c46e884571eca40dc7a194bd1a56468c5d891851d222ecc8d18eeb17623a4475a8175230a3a846948f812a26374422b8f65297a39ec6958d0b1a1245ec9ea927f187608f43478f4f1b16090c6e794151ebe394c7ba81cd26e21d447f391131a06505c26d4bb3a7a20ea40998bb31d4234a47c095731b6250d4a7894bd1cf640dc7a18d2b1a163424adf8d291f02417c6e88457297a39ec695906f1fc251f461d823d2792362ca56855720ce051c7c4866f293556fe8c082430d1e3f6478b8f4f29a640ac7288d03269242740068f89222623d48634bb39ebe3c8c1218c3b047a4f243478d8b295a3f6478b8e531e9e534c81583531a06365aab3cf731eaa4f6c61d8fd91996534c9e4868f1fce090c72b947f1ebe2404a5ad4bd1cf6342c6848d03163252d484e51a3a13e32547778c8f184630ac97d917b1eea49fa775d09f286a32fca5e8c951dde323c5e18bf1287b374c97d4bb19d6a05d48c28ea11a523e04a89909f286a374422b8f65297a39ec6958bb11e9e30ec7ec8dcf047a1a3c6c582431ca650547af8f75039a4dc449587512736340ca1e90b297633ad40ba8815213e49fc66594d322f64f4486a902d13e22ec49528e051c2a3a846948f812a2640dc6958c3b1b163bac681939b20b13bae69594151ba2115ca5e8e7b27da0d147f4909d19224f241a989191b2d50f65c48dbf1ece50f489653ed9a9242c49eb817127d9544ea5e909f286a32fc6d895131e9e4da45f78eeb27b637049e88c2b055a2f0c32091a31dd64f6c84f8dc127a250d465f8db12a263d3c9b48641185e4f9461582ad1786301cab38a1d02de41dc91c806f08a243548168bb325ca438c186907aaacf40dcab39058a347366c2f191a323d648b41d195bf2569544e77593db213e37049e88c2b055a2f0c74594351a5630eca8994cf17c63f0c6fc94270c822ed440a8175256a09ac5d890d49dd73bac7f28eb502ea205484f9435197e52f481b8db11e9e3dcc93f93690c8245ec5f8907d27a20ab461590d517624ad2775cfe51d6a205484f9435197e52f481b8db1292e3bac3208f55260e45e2775d09f286a3bac9cd8d031cae3f9475a81751a523e046958c3b1f863a2ca5e8e7b1a4a323c9a490b3001a2e2476c8f1d2496493c9288cd71b7e2864834929f29a2352484f9435297a39ec6928d1f123242c47a991c8a9a34f246658f551eea55846e7892b0d765342a4bd09f206e42a493f917b27a2309c6159178a1533d546118f749dd73f9475a8175213e534c7aa86411b6d534ea1a8cbf297a36c493f936922f6122c9e85307a4fe4da48bd8bf127a20ab481691831b3541f6a5e8bef176a490a8e4d49b19c642f27eec5691cae52f473d8d2b1a52287c4808fdd2391490e5eb8bd904d54d967f28eb502ea4e3a71accd71b7e38d2665d435197e52f46d8927f26d245ec6654e35925638d2665c82f27a13e1e75a8175217147268e4919c9c6b44b471a8f871eed427e3b38d05213e332c9ed8c291c1e) (q (ReplayFast.packedGroup 6 0x52f4a1a8cbf1b624da45f88ccb206e416468f906f2866372c85b8f231d6a20548c1902d1b353746a138f4f24fe45ec9e894bd286a32fc6d8936917e2534c665903720b253c484f8dd108ae3d947f293c91d6a2464837881519fe50cc81582431ebe0ab481691832485509e84f8e2f1ba2115c7b294bd1cf634ac6948c3b1f8633fc6a4942707d6342ca238eef2736341c6e08fe51f023f647a693490d1e51ac121800d1e3a4ff460281951ebe42c47508223190a362a6e0cd0b288e332c7ba8d2b18763f0ca1388151b824f44a5583ad26a952ae6e093d11786342ca2394bd075230eca1a8cbf29563bbc9cd8ccb1eea34ac7e1942707d6205484f8cff27ca325464794331e464d548169177269a4efc9e38e011bd237e49fc8eab286e1c64215913ea7f3352484f8cff297a39ec6958d2928d600343eb8f1d1d9e45bc9fc888323c1511e68f94469a1724646958c3b1f86509c40a8d49213e33fca1a94bd1cf6342c6948d0f1cb64364684906f2736534ca0c8f751f023f946e08f2327b24f449aa9063028e507c1c0839d20323dec892506fa13e396c48c8d4919fe50d471794bd1cf634945a1946b237a00342a3814719d2494c949900c9a13427c72d94bd1cf634ac6948223128a0d4c85894890c9e52348f050639fca24646958c3b1f86509c1f58e13283e418c65f8fe5295624646958c3b1f86509ca5e8e7b1ba234247ec868f0486460483792751b2e008c61a8c330dee0b949f28c95191e42d48bb8047019e45d26cbd3c70c1a096c943826f18da31a489791290a8e14449f75063a0c6008c6cb94bd1cf63424306825b250e09bc8944d97a78e387c21580cf21f5507e9f1941ea833427c72d90d9187652f473d8d2b2832528c6cb945b070219241ce8dcd2031365e69594a3213e396c6cb50198c920e74897545b9ba2115c7b28c3b1fca3f6434782431ebe34a47c08d2b1b1610ac709918120de3f0ca1383eb24ea008ca2d8cdb2031516e6958c3b1f86509c1f58dd108ae3d946948fe51f023f647a68d8b0d1e3adc12181bd23023d7c837842b28b5336e0138cdaa88f372c9e494469b2f088c1a98d96a5d3302497454ab9b622f5c5ee94ab1e0a49e45f18f4ea89f3b648c850cda90a4b32686ce1325453b4e5989064a6ab2f0c9009354a7cb4f9484f8bd91b623b4c65f8dd31a1a4f448668e5b1ba2115c7a78c3b289e3f6434782431dde4f246168d2b1f86509c40a8bb9176e3d9467f90d91ebe0ab486a50cda7ca3d3c9cd909f1ba2115c9f28f4f187636c4a278fe51fb21a3c12190cd17b23b4c65f8dd31a1a4f446948f811a563f0ca13881517722edc7b294bd1cf635249a48f631ebe3dd41568c2721a9321638c8c85295e417c8255433a13e396ca1950cda7ca3d3c6d8944f219a4f947a78c3b1b62513c7f28d49213e52f473d8cff1a5634a47c08fc31a1a3bbc9cd934928d600346838e2f032a4ff2866c919279134363b38dd108ae4f947a78fd90d1e090c7b28d0d1ebe427c3be8cfd213e43343108fcaa19b396c84f4d0da13e33f47698e2f297a39ec6958d0b1a5234348668ad91966456c3ee8b911db64584575959f23c143366e8845727ca3d3c7ec868f048646047f0822f1a564f947a78c3b1f86509c4498bbd17721a2c7ba8a0b2199533e54b822f21c93b4e6d88bdf17b250d493c8f051da6533c658909f19fa52f473d8e5b126a527499454cf8ece50d2769d435213e374422b8f6527ca3d3c6d88fd90d1e090c7698f5f0efa533c5ec8bdf24f23c146588cfd297a39ec9a282071eba3012769d4351b624f947a7944f1fca30ec6948f811a563b4c6c58f4d268232149e48bd917be49e478294bd1cf6521a9a0d3e51e9e34ac61d8fc3284e0fac74c8db1289e10ac8258fe51fb21a3c121918120de34a47c08f4d1ba2115c067834324ea3adc80c94af28464f2414c8f92a99f4f947a78c3b1a5236c4a278fe51f0234ac7e193491d564f947a78c3b1a5236c4a278fe51f0234ac7698d8b1d3250d47ec868f04863d347e1942707d6374422b8f651fce384ca678f5f0856412c89f8e1b20bf40649c854cfa13e396c67e84e928653b4ea1a909f126a427c72e943519fa52f473d822325163b8c00a8d98a89f2f7c5ec944f299e3b4a84fd09f286a417c7f293411e9e533ca89905f1fca34ac61d8fc32ace4d047a793d9213e347c7a4894519223bbc6e55513a0be3f946958c3b1f86559c9a08f4f27b2544c79187511762417c7f293db213e37049e88c2b287a4a94702909f286a4d047a78bb120be3f949ed8dc127a230aca4b91851b9e50f49b88c910d763f7475095131e4652f473d8d0b1a124a540068f8902e2444a9ecd3211fb251f49ec543da6823d3ca4b905f1fca4f6c0e68f749fbb4d047a7949720be2ec47f293db213e37049e88c2b0f864ad29a0d51320be3f94791909f286a52f473d8ccb29a64d046488b431a0642cc7f48fdca92f2ec482f8fe527b6427c6e093d1185634ac61d8fc3286a32546478be3284e45dc9a693c71e52417c7f2909f286a559ca898f2327b630eca5e8e7b1a5638147058e0f1b9e324449586bb140638ac7a49295287740248965567aace2ec682f8fe5213e34ac61d8fc302ea509c7a7943529a6324472b95131e46332c9a08901297a39ec9fb948b16323fa45d85567a0be3f949ed823d1c2a) (ReplayFast.packedGroup 6 0x48269828ba4a38f32547f78e0f185205d46c98c3b20ee244497f9269143a308462e8c5b238e3ad490490af1aba115c7c08f651e823dac3478fd91e9e553c64a8e6d1a32383c6149077122242bc73d8c751ede2d6448c8a490a224b7c965880b0c26193c9d2912922c63a6481d85c522da4164949814726b940ee0ba8d93187640f49348a210b763f14814823d2075553e938830905224c145d292069edf30a46038c3b20ee385c5cf8f6f1fde553c7078c2902ea364c83b89110b7636c481e8eb31f92358c6658f81189a49c4a458c5918ee541ca478ba1173e383c603817525fe49a40b78e1713b610748d492e12409523e9508e7b291e32541a981751b264bfc6b1932d08ae3d9483b806f1a8a171498587e524be3c7450c8ddb1ebe3e94ac090372299523e61c8f4098b33fbc0ba8d93207a553c6d885bb1d663f246b18f81189a49c4a4592ff265a115c6658ba1173e383c6148c0720ee2444934816f1c2e4a8c9ce8c5913b64b847a091a91bc647cc70d8e232052171472f891922be534c9ba4f6fa5a22f1c8dd830d17422e7c6148c0702ea364c83b92ff24d205bc50e8e1725a22f1c8dd8c5d18b63ad47f98d5d1ab63e047e18f6f1fde383c6149077122242bc73d81750a5a0c2495192711f8a24642888353291d3dbe8d48de323d540de408888d206e3f828a6d16d1b0244ba6edcb1929a548166f191f2989b2e845cf8e0f185205d497f926927ea0c2414891a898b3388462c8ba1173e383c6149077122205d497f92692546473c4ed86db235140f67f78fc31a3a349c9ddcf81277536c66ac8d5b1f923f0aaa7cc6518d630e4aa753a9923216ec6ad85111f864ea4a47554f9fde383c83b891102ea364c50e92ff1efa578c75594270b763ad46ae8d5b1a8e3e047e18f4124e240a47368353261617b428892dea06f48047834ccb97422e7c7078c29180e48e4228926900ba41dc488817525fe05bc50e8e1719962e845cf817525fe49a40b79037178e48e4228864120ee24447078c2913b64a8c2f1954f06122fe450e81750ba240d46d8903d143a47dc62683b6a07b43d45fb903d24d2017490291fb23ee05bc90a91eb1bb645347b78c4b043a28748fd816f242a376c5d08bbb25ca41dc48892a124721144934805d23ee4bfc5d78de31bc2481c81e8bf917ee347c50e920523ee060c7b78c4b076d347e8a690f5189a0eda81bd1a91bc62f142f191ea99974b445e385e32b8646ec8f58c5d0c22378c6f086411fe643cc8719207215e14b44748309254645346d8d2ff004e06f47f95435a0923c1a9e8c34726b9324663494af1b264cb261bcc31186e16526e8cc6918da4fba7face99139e414417a8f8e98c3351c0ce8d0321612f463f2800d06c23964681909d253a442c66e88d7253153ce4f582f129e530ce6198c3122014c866c5932126594bc643b8de51fd554c68bc8f73284e4e6a690cfef1a46348468c8f411b1e37147c0537992d61c0c94252619ff23c5aa2acbe128a94c4e128882b2625319e6338c6924c1408e36b882b2045519e74f8af528cd4c5671893149f3f3e7c63493789c8b20ac6758e449b3f30b45e18d9ea6a730b430e9352a06338740ef90309bbf2f04a6652f9984a4be2af0cbc91bbe578277dce5b19fa3beaa5ccfdb29712f965f2953098c7318c97852ed9bde4bb2963cdef258d4b6e60492daa5eb2f4497a52e198c64b82969cc6325a54b9e5e892e6a5bb32ec96e539799764e5a749cc3518c23a4a6edcc61186a376a7c0cf810d4149d693a8ff49bab49d46ea558f9a02563a809ce792025523618a948ca91320dca4455e58b8a5792806cd0320193f3e5418fceaa0b1054a82530388564c0a764ccfd1d914a463b39290aa5738c4a95530b9cd24c2a9dece2927794e2657a8cb5271154fe57a953eab3b2f0cace558d99625632855c52f2155542e680950aa68b32cc9a24eed858a3bb2824cc2720913e367458f8ca99b3794a6652ef9a024bbaa4ccde52931554e6119552a4032f0c90054bf978652fa602ccff18094d4662e93509e2b174478a541d891650729cecc2527393da62698f68ab9f1cdcae75349a6921f1aa35ccfb28d5546e67d951aa1472f2485154dd906e53729b8cc2926e14c2667d9308a6af3ac49ab55339d6254caa69cd49192a1d4445f8d611ac63c7cafc901f1cd24c2c2f68703201d57e645f824f03d245b4649cd7b207d3c7e45f8b050c6245b478f903eaa531cdca945279a2f649e46e94dab905e46b2a08d4111d813dde65c8cbb1eed4dae714848526d54e8e61d8fad27261a849d18d1b1b553ad67f785bb1d6a3acc3508fc31a3a3d02904c5bb25fe3e9a647cd25296e3f647b94d2597aa3f647b9900aa97b115c7c94f57992a3b3c999860d22663d5c7dd8e43166a3d8492b4fef992a3fba84fc6211da534ae5c48f67221134a620f910ea84f384c0de8f7ca20f1d0488390bca4f332fc93c4c95992a509c7208e391a5234ac659909f297a39ec6928c8f126a36649049032992b509c7308d2b213e52f473d8c951926476449a95f8a84f35246958cb3213e33f471794bd1cf624d4a1f8d98a927134ca494d298ece34ae84f8e2f297a39ec6958d29284e3d3ca698e5b1ba232446838cfb27a20654520922927fa0034a359025033a46729e8d09f284e3d3ca698dd1192233ec93f917b27a2))) (q (q (ReplayFast.packedGroup 6 0x388caa78d931f02035c75a9270a073332ca018e7b0612145c938835323f63c1c96b94b72a6632c44159038a5af3f647a18f731e2e3bec09a8fb10fca40fa8fdcc951fb23d3c760936924fa3d0c7b98f17026a40fc3f28007274a3d6451e9328a7eb32547f793f519962fac0ba8d9318764bfcaa7932d08ae3d947b5868f1ede306472f903d1f923e0471191fb06123c7c93851fba7ea332c64a8fef02ea553c6c98f81143a30ec97f9077122240eca0195e324e23064711903d1f922fac7b7932d08ae3d947b5868f1cbe3c7a74bd27d2bf33b047834f1f992a0d4c45f8d611a92246478f94672bf2323c80f8cff2bc94fd67f78c19207630940ba8d9318764bfc50e8ff3207a3f24aa78f8120ee49a49fa8fef02ea364caa78f811d2e3fbc0ba8d93187640f4aa78f81052249c47e48c19062a122c5f78e7b1ede4bfc99684571cbe28747f9816f23d247ec73485c51a8a4b5c3f292851d0e3e7c8af52d7983205d46c98c3b207a3f2418a91629d2f30e47a053f59c463ad493893e927ea37ec6fc91cd183646d2711cfef2a9e364c7c085c518723d0275acfef062a05d46c9954f1f023ad47f781751b26553c7c08d4518723d0275acc391e8239a475a87e524be3c749428a1918b236041a993ac9d6b0c548b1507b99fe3c4262cc91922d9457e64a85c522be3e4c8c08fbf29d652c48e8c9352521306681d8c2502ea364c61d92ff143a3fcc81e9077122216ec91c816f1c2e3f14814939d1c26386ca9a92e725462fec6658bef17e647cc60c91d0999732540ba8d9325fe553c99684571eca3dac3478fd91e9e471c50e9209240d40ee64a8fef1cf205d46c98c3b25fe28747f9903d1f9236c4aa7932d08ae3d947b5868f1fb23dbc7c091c720ee16ec91c8e1725a2317481d9181199640ec8c0817518764bfc50e8ff320f63162665cfc5205240447098e1b1f26332ca1292711d3622dc04e8eb51c463a5c2d2802325ae42147a082491a9a021c738948b123245943379285077e36ba74bcfef02ea364c97f954f265a115c8c08f931f0249c47118eb51eca49a4510805d1ebe452450f82f51d2e1cbc943911113f23a84a478f411a9a39c4864870102723ea2a47cea102ea364c61d903d20ee37b48dd8c1f1a92522c8584e23a4d228847574eb5a4d2288474c8eaea0f73fbc0ba954f1b263e0497f932d08ae30ec81e923906a6056c9388f9327d23da262ccc9502ea364c97f954f265a115c7b28f6b0d1e3f6462c8ec120b249f262ccc9502ea364c97f954f265a115c7b28f6b0d1e3f6462c8bc720b2313262cc17518764bfc50e8ff318ba41dc8e392d102de385c62c8c1f20f637ac82c8c4c98b3325462c81751b26397c1118c3b207a3f2445f8d4925fe28747f98c5d20ee471c9688d612a9e385c82c8c4d1bd646ec6168f070ece3becaf28f1f23be1f9a62ccf6f1b5d31365ac954d2a664d7281dcc951f7e5722904cbdd2411332e62e81751b2630ec81e923927d21d348e84f1f896e3c7a7b7c175238e3dba5d2c3532935471e64a8d9325fe553c99684571eca4c647584f6f9fde32540ba8d9318764bfcaa7932d08ae3d947b5868f1fb23d3c61c8f811e823dbc5ac8e0f185240f483b89110b76471c5d29271199636c4a1390af1efa40a4755903b17d2122c6269411276617b48b14c4d989a3c1a81dcc951fde05d46c98c3b25fe41dc4888e0f2a9e471c7c08ba524e2332c6d88f7d1d5616ec81e9427205230a4857932d08ae3d947b5868f1fb23d3c61c8f411ede2d6481d95332a9a556c6268f06974b32540ba8d9318764bfcaa7932d08ae3d947b5868f1fb23d3c7078c29207a49a49fa830905224c145d291a899973fbc0ba954f238e364c61d92ff18723e047a08e0f185240f483b891124d2332c5d28c591fde3dbc665906b23024d5c0ba8d93187640f47fd8c392a9e4bfc99684571eca3e047a0923908a23ad47558fc51cd235142e28ddb22c63d7c3f28641124e3c749428e8721c63a44117916d11063f8275acfef1ede332c8359181174a05d46c98c3b207a3fec61c8eb52a9e471c7c08f411c1e30a460392ff265a115c83b89110b7605bc70b92ab273a39ec5f7848b25c23c1c8f98e1b1c4640a47c983150c1a1fec1b691290cde17149dc4c59a35256d44ed8f0725463aac7e28c4d9cbe0d4c682888d2bc955366648cc72a99332e7f78c9502ea364c61d903d1ff630e475a954f238e4bfc99684571eca3dac3478fd91e9e3e047a08f6f16b2383c614907712223b04a788fbf230240ec5ea8f911992331c2a393b31c4e462440589eb19963fbc8c081751b2630ec81e8c391d6a553c7c08f4125fe4cb422b816f23d23f1463b85c51cd235148648e87189a3a643fd92f11f25313675593ac99974aac5f78bd720ee24449ce8e0f180e05d46c992ff2a9e4cb422b8c3b207a16ec0b78e1725c247cc70d8e2320523e4c1a98e2b266540ee7f78c9502ea364c61d92ff2a9e4cb422b8f651ed61a3c7ec8f4f24fe30e47c08f411ede2d647078c29207a41dc48893051e0a276c9d292a30fca3aac7e2916386a64c2aaa7cd93187640f46ae8d631ff5471e64a81751b264bfc99684571eca3dac3478fd9238e3b0482c927ca38f32540ba8d93185241dc968816f1c2e301c8e3907b17924bfc99684571eca3dac3478fd91ede2d64a999059296d) (ReplayFast.packedGroup 6 0x49fc8bd8f07291e3ea485bccc925f636e26e5c309280550ce64a8bad1e1a5604ac1506f998633049114d1f992a33246639222ab3720dcacd4bbb9b2630ec81e80a3198947fe41788b51e614fd6659943f1db93dbe2dd8d93187640f47119029077e25ac7508c951fde2e146c98bcf08ae3d947b5868f1fb23d3c93f917b2a9e3e048e38f6f192a2f3c22b8f650bc63d7c7df95c89edf2d6475a95e12bc646047af94b91c2a2a5c49387c31f264adc91c8f6f08a243dc74c871924e2246430693f51fbe31348ff8f429b6f40ec6db50379c4639a49424bcfaa9e2f3a902cde3052250225dcc28d2b2f14bcacb8ef0979f364c97f932ca1bb341c4398c951ac2358c4578cb5257a495c97995f4975323f44a8929aabc73dcc93e8ec12bc654cca5b55e197ae2f7481c4f6d992a3d546ae93a1191e4cb47b6868ea3fb07442a784cd18263d0c639939b1e9e4e848ff8f651f4e115a7e1cc3b1f8547fe64a95d89dbf32549d986970a5e45746778d409827153c266935ca68f4d1c7f752479b8a30e46c751b5992a3daaa47d4111e0d37163e38c6918da37146ad8d6127dd3ea66638cc11ea33d44a084eb5992a3efca78906aa7774eec7f74c6b98d631d4a9acd931ff640f25f8cba1173e31b41848291234d492681d893524914fd6760905924f9578e7b98d2524fa33246638ec12b053dde64a87e707d2476c8018caf1eee475a81cd3052a6636cc7c8915f9992331cac152d1916e2e14874538798d631946ae8d271d7555365ac93052a9a54cc9c351bba5a246ea81dcfef02ea364c61d903d207631d47fd92ff2a9e3e0450e915f2072578c7e293f524e140e664a8fef22be40e40ba8d93187640f481d8c751ff62fc46a792ff2a9e4cb422b8f651ed61a3c7c091c720ee24442dd816f143a385ca9a8fef22be40e481d81752a9e364c7c09077122248b475a92711f5238146fc948f192a05d46c98c3b207a31d47fd88371cce353c6ad954f183e46d4246869b29ba4b3c32785ed250645a48858d37248d46d660f8c1502ea364c61d903d18ea3fec41b8e6720ee233485894890c9e3a6496f8e9b26e646d4665548fa55214b46658bc9291d3ea67f781752a9e364c7c08eb524e230ec81e903b18ea3fec41b8e6722be40e46a79077119a244495592ad183e14b46448ccb15f2397c87f90e91d323a449ca5535a052384ca9a8fa9255a304c60a8c1f185a14b43168c8919964b9c76f8bd7119a47fc8fe95e115f246d487f90e91bc61eac3178ba921ba2f3c73b84fea1bb43745dc8e7310c143766248c4721b93b7e938851114922464858864f1dbe4b7c5ac8e0724093ea67f7915f207205d46c98c3b207a40ec63a8ffb1a9e553c7c09269144241dc48892ff245a28747099535255a305460f852d190e332c88890911c0e46c474d8af924e2292448c92df2ad13b7e7ec864f20b23af2a47caf923613ad60ba8d93187640f481d8c751ff64fd48afcc951fde40e45f881751b2630ec81e903b25fe553c99684571eca3dac3478fd91ede3e049348a2120ee24442dd8ea11c463f148148e13255a321c8888e1d1e820efc6d750399fde05d46c98c3b207a40ec63a8ffb1a9e553c7c09269144216ec73d903924e214448af8ea11492388c48c8fc52052384c1a194a0a2bf3fbc0ba954f1b263e0481c9271187640f481d8c751ff629247f78c9517e205d46c98c3b207a3dbc97f954f265a115c7b28f6b0d1e3f6481d8c751ff63e0481c92710a22353c8af8fef1d6a2fbc5f88bc917ae05d42dd8d93187640f4aa7903b18ea3fec7c0903924e24fd48148e131f8a144473d9077238e4b449348a2102de385c7038e6d1e8237b462d91f325a62bc488890f91232523c74c8edea2bf4b7c32789191f3e42c2a50d1112096381c74c94a09f3f33fc6d74eb59fde32540ba85bb1b2630ec81e92ff2a9e4cb422b8f65207631d47fd8f81207249c49fa90291c263f142888e7b1a9e49a451090771222332c5f58bfb2546307c52489192162193c78e92df0cde381c73691291e823a64480936b227e3fc44738f5ea0730c241488ccaa7eb397c7338d4f052e1444a6d85ed06a644225f8cfef02ea364c2dd8c3b207a40ec83b8911284e40a497f954f1cbe2fc47118f81143a578c9388eab18ea3fec73393f51fde05d46c98c3b207a40ec63a8ffb17e2351caa78f81143a4bfcaf192711d5616ec83b8911284e40a473385ed0a224b7a9fac353221150c6a188f1097e305d42dd8d93187640f481d90771222509c814812d184a3df49548e0517e23fbc612903b025a41dc48892a91efa38140ba8d93187640f463a8ffb0b76509c814954f1f020c24938851127c12fc67118c951fde05d46c98c3b207a40ec63a8ffb2a9e3e04665829124e20a5c2458bf11cf6399c97f932d08ae3d947b5868f1fb23d3c7b79227192a331c66481751b264bfcaa7932d08ae3d940b7835322121f940038e271eb22d642c29089227644b4a588f5f1c56460460cd2151f25489e5f48d2528223c1c1a992271df53c167a7927f22161f940038fb11eb20d4ca808f05191e3bec7835501992a38a49d2950126514f8614b8e671c4653741a993e0a07732547f781751b2630ec97f954f265a115c7b28f6b0d1e3dbc7c0903d20ee244450e8fc91fe640ec60c8e5f27ea3a6c63c939d117e388c81c8fef02ea)) (q (ReplayFast.packedGroup 6 0x2f3c22b943323023e4c4df80231d3210ac61d8f651ed61a3c7ec903d29164b3468f944720e63d0caf18eff184638549df957f205555be635954f1b263e0461c8f411a9639b42f18bc71cc610ac5e784571eca3dac3478fd92ace4f6c8258eab14da49c4ae88d972bc6340c72a8f13150651aa662cd93187636c421595672ba2365c72a8d031ab240f46628bcf08ae3d947b5868f1fb23d3caf08d471cc6553c7c091c725fe55bc9718f411cda3c4ca358e7b290e49944668a8324e212a4640945315f21c348d554879b2630ec6d8842b2ace57446cb8d59207a3314aa78f812ade4b8c7a08e6d1cc6340c72a8d471e2651ac1a1904b14da2a0c9384d29924e34a2ae8cc3b1b6210acae894870856204c97191c4a90f2ec463e8e1d23892ec66c9954f1c0a2ec461e93ba976333fc6a3842b1b2630ec6d8954f1f023d041a18e6d077e412c5d88f1114da1f9c938851125bd4b8e62d92e2a38b5744215954f1b263e047a08e6d1a8e33fc1df8bb11cb63c443f392df071a403aae8cc3b1b6210ac5ac8bc70bc64f6cab38bcf08ae3d947b5868f1fb23dcc94095d92ba24714510949d24d249ac60b9486a38b30ec5e784571eca3dac3478fd91b6210ac5ac8bc70bc64f6c7b992812ace5764ae88d93187636c42158b59178e178c9ed92811dfe3efc8c09567179e115c7b295d91a06356481e8cc51ed61a3c7ec8f7324fa3b046a3954f1f0231f47008e071c3e3e4c1a1904b14da49c44df91c5259605bc1d19487184e43cc7838e9103a24d02ae8cd931876340c6ac903d198a49f47608b590bc62f1c2158df9263242cc00695d11d220ab49a08f06a7b7308c70a92a702de49a48f58a211c0231f25d8cb590bc6364c61d8db10686553c7c0903d1d56522c8259271144212a493590f2aacf3aa46c98c3b207a509c7e28ff2aa27395467f8d47077e39b478887e725be0e348074d97979e115c7b295d9174e365aab7d4332302364c61d8bcf08ae33fc6a38db12a9e3e041d1881318fa387c70e8f931e820d0c1df904b1d5629b49388fcb0c9e42c474888112ade3f828e1c927083e470a63ed13f18fa43eaa43cd931ab230ec5e784571eca3dac3478fd92a9e3e0481e85e3254e578c7b9928124fa57647608cc51a0643cc74882ad09523c1c93881d1268200348595341a08a32cc76e51c5987636c432f8d47179e115c7b28f6b0d1e3f644df92cd1eba2d649d595e3039a249c8e295529ebb2f1c2f191eaa93b364c6a38c3b1b6235645e784571eca3dac3478fd92a9e3e0481e8a21102615c493491e925c648ec7a094271e2a39b4af18f7325022d6477f95d91f7e33146819319230242cc3eb92df1d364b043888f92a583379c6de507399fe38bc6c98c3b207a522c6a38e5b20e64604a1992552a463fc471492c0aa4728f42c290bd1eb224642889522a4ab2bd44fd8ff0a0e7398c5e784571f26421473789bf1f9638ac96592cd259e069c7258cbb25da0124839912d15ea33446578cab24a945865e7915b23023efc79e93bf29d5456e72884571f2642147e58e2b0092069c896907315ea4d72abfcd93187640f4aa78f810e3249c4a4580230a3e3a646a38d031cae2a0c5e78457213a1f5c5c48dbf1f963e4c6ea91811f7e3ad4a1994eb178e178c596912d254e37a4abf4fcb9cde26fc96f505f9b2630ec81e8a8327ed4fc69f88d93179e115caa78f810a3e3e4c73789bf25c63d046a592df0fae2a0ca3552e39c3a077c9714f639f624c225dbce1d07ee4b8a5f1cbcf08ae3d9472c8e5d19b7576494053d9aa9e364c9ec4dcd99f64c64859800d0fae3ec47888ebca63319448214fef82b645f27c1cf831fdd325664a93189fe332547f8533f992a4cfa5d3cc95174d576664a95d8a33f32548cf5581992a5602aeacc952ba954e664a9538a9ff3254a7f545b992a53faa58cc9529614ece64a93b2a75732549d553a5992a4e92823d0471fdd488e64a9222a48b32549224c7b992a31ea938d2711fdd3dae64a8f6aa33332548cc501f992a407a8efcc9523bd495e64a9256a31332548c44f419e823fba713cc951c4d3cce64a8f32a3af32548eb4fbf992a3efa79ecc951e7945d65e784570ea2056c6d64fb39fde553c6c98f811d0e0fdc89a8fb31e8142d671593b9010e27ac89a4d979e86457ca2351259a9e4b7a7bdceff1e863cc29f8cd9318764fc481e501998a2412aa0fc641277d418e4158f06a7b31ecc9dd5419aa9e364c4b593ba9a13273c87c4ff3922249940b48c3b25fe384c825913f1c360d0c7f953bd9d824ef478350d98fca44e28e2d2392389343e557900ea61f353c381930ea86f47cc8888af125cd4fe656f9140ab37364c61d959b20794f1e64a8bcf08ae3d947b5868f1fb23b04ac0927d1ebe19047b953bfa076383c9535177852e536a9f2c58522754d567a194aba2be4d72789ce311e255466a8c9168a74f353473493a6990b553c6c98b6f27753c4e3eb8f131b8332dc65d91dc978347e47068c3b25fe00e426391111be6386c6c48ff2a46f32546858c25179e115c7b28f6b0d1e3f647a792372476437ca018bc120713bbe6a68e711ee141be64a906ea88f49f49ae8ec12a65342e64a8bcf08ae3d947b5868f1fb23d3c28b9243891640e29e4c3bf27753f96612903b26dd366e32294b89e4732545e784571eca3dac3478fd91e9e) (ReplayFast.packedGroup 6 0x115c8e392ff29aa3c846ee8fe11bf242442338571240e48ec5f5942120e55356aa78d931f0210ac2dd8c3b207a52846d88eb318ba386c2f190e11e823f2c28f8bcf08ae3e4c738808718f21b6c74d8e99203249c45d091c725fe5354709911108ce481c5f595251a0a2f3c22b8f651ed61a3c7ec836d196648c4a238e2b0dae49249078dbaaa4b2f3c22b8f651ed61a3c7ec8f4f291e2bd47148cb5257e3edc99954d5aa9e364c7c0842b0b7630ec81e94a11b623acc62e8e1b0bc643847a08fcb0a3e2f3c22b8f931ce2021c36d8e9b203249c47b28f6b0d1e3f647a794d5197e2faca5b936920723d0c7158f072bb2483c680852f2a495356aa78d931f02178c80c9271187640f4a508fc9179e3f2c0119085049210ac2dd8db11d66317470d90e11e82353474c926b21c6364c61d903d29423a6c7e48bcf08ae1a2c8398fe0a9bf46047df8eff1e864954a5b8e29196a4afc95e8dbf2a02396c72b9281277e3cf280bc595202e1a2c87153bf98524efa918ce2b241e53ea839c8831b2630ec81e948b1232459433785691e3a41cc681916e9f9710ac2f1926b21e540662dd8d93187640f4a508db11d66386c62e842b16d61c64254874d23de0e8c409901921c952862158d932a9e3e04a508a2124d63f2c9388719095248c4a6f8bbb1b2e2d642f190f2a9bf553c6c98f811f9649c4254871918d610aca50881325c63d04510926b27b6537c2f190f2a9bf39b46a78bcf08ae3d947b5868f1fb23d3c93f917b238e2d6475a95e1230252e449390e5152e537ca6a8f92a463553c6c98f811f9649c425494a124ca23342b8923b24622f3c22b8f651ed61a3c7ec8f4f17620c241488bf12a992ec67098a6d28a632249564fcb98d6553c6c98f810856528440992e31e8239b4510926927b6353c61d8bcf08ae3d947b5868f1fb240f4a4589190a22449432791c51f96384c5d88dae9f9731ac9ed8d4f1b26553c7c0842b2942204c9718f41187640f4a4589191cda1444892864f238a4b3ca6f8a2124d649a47e58cdf18d6353c6c9954f1f0210aca50881325c63d0461d903d291624647368511224a193c8e28bcf08ae3d947b5868f1fb237e470a8f5d1bfd337e9588bcf08ae3d947b5868f1fb236ba5d8cc291e514ac695890f49bff2d64af154a19b26553c7c08c3b207a5284215871914da0d0c82554a1a4e2522ca508dff1b2631ac6a7842b187640f4aa785111f9631f47028bb115064fdc3eb92df1cda4eea5d8c42b1bfe31f470a94a118d62f3c22b8f651b2e57645d892809f9731ac28889191a9e2f3c22b8f651d32147c7e58a832bb23d0c4fd8cde9f972f3c22b8d93187640f4894856910163fa47e592df1f2638fc8c093f71e79337ea33935ca94337fc6c9842b1d5230ec81e8fc51c260d0c8884dff9b2631ac6a7842b18762f3c22b8f651ed61a3caa78f81207a37ec7038e1d1e820d0c6ff8e990e32129c938948b123214449668f7f224a528450c864f150645948e28cdf20e640ec57a8c8f18524aca6ffce1d0686553c6c98f811e82381c7008dff1bfa37ec7528c6b27b6353c2158ea918762f3c22b8f651ed61a3c7ec903d20963aac7e28c7f14da49c428892cd259e449432794df221e55fc30882ad138e471c7ae816f074643d462a9267256e46ec1cd9154aaff2d6468f9059288d443e48c910f1eba0e8c879510f979e115c7b28f6b0d1e3f645ac93ab1b2e347c4938c61288e43941df8f7312921f0c88750739b2e322c646946719a147161df8cff2161537e7438f6f25054f6e63593db29be305c6358d47068610ac6c98c3b179e115c7b28f6b0d1e3f64aa78f81207a3a6438c851f004649c4a4591c51b26553c7c0871924e2008c28f8e9920e631aa8e2d1c52afe55bc5e784571eca28842b89269247642e4a138cdaaadf55bc5ac95e31b2e40ec95954df98d60d0c32f842b1b262f3c22b8f651ed61a3c7ec8f4f24fe45ecaa78f81238e537c63583432a9e364c7c08b592ba255bc74c87190a3e008c93890731b2630ec81e948b1a8e10ac8e2949ca9bf5784a19918129be52e48e18d29143a05a485c94272bc6365ca43871927e249c29edd5d1290f10ac6358d47290e197c1a191c71b262f3c22b8f651ed61a3c7ec8f4f2bc249fc8bd94df297234a40b494271b2e287485c95e31776398caa78f811e8239b472a8cff1e2651ac233904b14da2a0c93854df98d6351c1a1842b179e115c7b28f6b0d1e3f645e385e329be55bc9ed95e3198a37e461d8db1085657445e784571eca3dac3478fd91e9e578493f917b238e119c510865f068634a4a5c8bc70bc63772a43cd932a9e30f49dd54dfa86646045e784570a3e537ca43556f98d6553c6c98f8118723d047368d4b2ade521c6c9954f1f0255bc38c927118d6008c28f8e99191a41cc6c98c3b207a553c7c0956f0e3249c46358c391e82352ca4580230a3e3a642f18bc708562f3c22b8f651ed647148ad8c23277e3c542e8957f143a05bcaec902b23f247ac7a191611be2362479d515b98d6553c6c98f8118723d046a58e6d1c62398c7548c3b179e115c7b28f6b0d1e3f6481e8f7325023bfc7df91811f26456c4df8e2b1e2e4b34976922b1cae5764a138fc5178205a28e2cbcf08ae3d947b5868f1fb238547068f7325023bfc78b8fbf22b64602a43d54f1b263e0438c92710a3e)))) (q (q (ReplayFast.packedGroup 6 0x56d41a98e5f123235245e784571eca3dac3478fd91e9e52346829467291d4bd6aa78d931f0230ec81e93e924e239ec707903b179e115c7b28f6b0d1e3f647a793051e62507c7a18eff1e2e3efc7298f5f1632155c6a4948d1a0a42fc78351ab9b2630ec5e784571eca3dac3478fd91e9e3f2c904864d16aa159c6128e17207a471c97f85bb20523f146868e13284e4e7495589db1b6255345f391ab234e3acc6f58bc725ea317470d9425246a380c3a6863b1bc2084c86a9086a91b364c61d903d291242c4a468ffa9a172fdc5e784571eca3dac3478fd91e9e3f2c9048567238e4bfc68590352a9a3cc481c91a91e863dccabe8eff1e2e393c67f8f111f7e3cb47af83451809342e6c98c3b179e115c7b28f6b0d1e3f647a78fcb16aa309481e8d0b24ce436c09689db1f925534798903926f63d0c7b98eff1cb63efcae98f5ea1b7553c6c98f811a16436c9388fcb0ace30945e784571eca3dac3478fd92542343470291fb1e623dcc67f8f7d277547ee1a98d93187640f45f591fb179e115c7b28f6b0d1e553c78f51fb9ff6399c6a391092aca17b2933d54f1b263e0468590db24e22fdc7e58567184a499c4ed92a11a1a38149338beb179e115c7b28f6b0d1e3f647a78d9106a6499c5f58d9318762f3c22b8f651ed61a3c7ec8f4f207a2fbc783948f23f63fec18193e09b231b5c57a948ea4cf2f3c22b8f651ed61a3c7ec8f4f260a40e4783882b0dae4a4286dcd9318762f3c22b8f651ed61a3c7ec8f4f1f9648242b38c25207a471c97f93e91b964aac9548be71bf604b486d4d0b97ee3f2c2b38d9318762f3c22b8f651ed61a3c7ec8f4f2a9e3e0481e8e7b1a16499c7e58bf71a1639ec6c98bcf08ae3d947b5868f1fb23d3c3268567184a553c74f908717d6276c6868e5f06a64eec9858f7d0fca001c6828d90a4cf49c49f48dcb260a40e4783882b252134366c98c3b207a16ec8148fc51a19342e73d8d93179e115c7b28f6b0d1e3f647a792092a9e3e048e392ff1786342c28b859116b23cc48d592711e863dcc78b8e5b19fe3c4451e87771f622534a708da5227636b46f4926697ef40ec7fc8e791b2630ec81e8567273a3f14aa78f8118723d04734803925f249c47049277083a3f2c3268931179e115c7b28f6b0d1e3f6472f8bf72b6a3cc47b98cff1ef92fde6c98bcf08ae3d947b5868f1fb2397c73d954f1f0249c48438beb17ee3c147538d9c9b23523c7ac9500a44f33fc7e08f109f973f2c9138d93187640f47e58fc51b224fa475486ad0ace309481d8e0f2126364c61d903d1f8a553c7c093e924e23aa47558e7b2752122c63c53a9a7523fea849d0af2542424c62e86db254a301c5e48bd7184a385c5e784571eca3dac3478fd91e9e49fc8bd91c7039a2c94a5c92351bc646c2913cd93187640f47e2954f1f024fa49388eab2776458c6a28e230fca17b492f8f1d206e28649138e2318b2364c61d8bcf08ae3d947b5868f207a33fc34e8d25071a536c7fd835313f64532913c91921613a0e6c98bcf08ae3d947b5868f1fb2553c5ac95e319fe4eec7bec3531232579263cce23179e115c7b28ddb17de52c4a0f8f5e97df397c1a9954f1b26341444695e527753f2e5f48567184a40ec70b8d9318762f3c22b8f651ed61a3c7ec8f4f2a9e3e0481e85bb273a405c9388fcb1cf6122c5f98bef18f24a8c7be8e831b623f24759922718f22fbc5f9848b17d22f5c6128e171b2630ec5e784571eca3dac3478fd9207a16ec8af90291c365094631923f1bd6301c5ac93b31e46578c5c88cfd126a543a913d35d291e489c5f48bd7179e115c7b28f6b0d1e364c61d954f1f0240f470d942518c648fc6038ded191e3d0449a948b077e4a42913d029062a0d4c9138bcf08ae3d947b5868f1cfe321496b52279e5234928afc54709162f3c22b8f651ed61a3c8af8f431e2e489c7298c85026a0c54a6f8353207d457e73d927d1d820d4c783915f0b0a56ba913c3150a8e122c73d8be9179e115c7b28f6b0d1e3f6409a92271e863dcc77f8fbf179e115c7b283531256451c791941f1ebe4f649f29523207d489e73d927d1d820d4c4958f072b5e457a8a3d5af1a3e4ecc2b481a7228e44bc1b390bca28f1e248a355af8a5e56bc8444c79891639ec5f48bd5179e115c7b28f6b0d1e364c61d903d0b7638147098e0f205231e42dd8d93187640f470990291c1e38142458e7b244d31e67fd8c7924fa402c760854706a63c1c8af852f21124c9c2c28a532502485c5ab8f1698f30c545e784571eca3dac3478fd91e9e3d0c7b98f17190a04d463c87e51f62537c77d948e98f30d4c81f54df96ae331c66487e5000e389c90d81b508624502a91cf59000d489e14b8e67179e115c7b28f6b0d1e3f647a78e23244e3324663835322121f940038e271eb2548c8448f731d2d3f2e6128d93187640f42dd92ab25524d440968db11d65405e61d92ff15f20a44a2f526b868e4562936cecf2665519e48c9466a4df364c21585bb187640f4a508db11d6631742f1926f24da49ac5e390171f963a64aa78d931f02178c80c92710b7630ec81e94a11b623acc2158e9b0db6537c21585e324d631e462890e298f3553c6c98f810bc640649388c3b207a52847e48bcf1f96008c84282490b7636c47598c790db63a6c2158c5d1c3643847a08d4d1d3241749358bc71742) (q (ReplayFast.packedGroup 6 0x498c6038e831bc6388caa78d931f0249c46858bc923562fbc74191ab2a9e364c7c09271180e0d4c72f9181202a378c7118d0b17922fa45e784571eca3dac3478fd91e9e442400385ed24ca47b424594db1832523a5f7d5811cbe3f2c5f785ed1e0e499424591eca4c73f1493152659b2630ec81e85bb1d361b6ca6e8eb298333d648c08bcf08ae3d9468f89fb0b0a4f948968f5f1c563062741d54f1b263e049388d0b24122f3c22b8f651ed61a3c7ec8f4f24fe45ec8e394b91cbe3a0c7078fe4980f553c6c98f8124e246ac9048c3b207a471c97f91f117d6301c7558fc524ca471c9048bcf08ae3d947b5868f1fb23d3c93f917b246e471c90491ab25fe47c47118beb1b262f3c22b8f651ed61a3caa795ad1cbe0d4c7e587e5000e3d646ed8c8f19fe3df49dd5237a972397c7418e0f1fc9301e8e3920923564bfc8f8954f1b263e0493892632b36388c60392372b5a397c8fd5237a38e48248d592ff23e22fac9325015a3ce47a45e784571b2630ec81e85bb1cd6399c7c98eb318cf00446f38c66a9b7566c6c9954f1a0a2234af293baa4cb388cacd8bcf08ae3d947b5868f1fb23d3c72f83531f961f940038f591bb62fbca474ddb95ea5402603ce232b36471c90491ab25fe47c45f58c3b179e115c7b28f6b0d1e3f647a7927f22f62d6475a94b92302397c6038d931876388c81e8ddb2b36351c932851129b54996acd8b591cce2c642ab91c724122f3c22b8f651ed61a3c7ec8f4f24fe45eca5c8e230c9e17b470e91092bc638147f24ddb9bb63fea603cf5f180e36c46a38e6724ca405419c8beb179e115c7b28f6b0d1e3f647a78e91102222347f0948f146248dc210940aa02b4054a478d0506a65222603ce5f1b263ad48c091ab187640f42dd8ffb1d6631746038353123245b280ac9db184a2f0c1568517197a4054954516d9c46566caa78d9322121f9492f8f1d143245ac6c093bb1a8a4eb481b5265a74a0c0c9655209979e115c7b28f6b0d1e3f647a78bd72411498e2dd8d93187640f481491ab25fe34340b48911247648bc8fb926324ca45b462e91f5025a2fd432f834321a6364c61d8c5d2a9e3e048d592ff23ea197c09693db182249c46128bcf08ae3d947b5868f1fb23d3c93f917b238e4cf48d592ff187647d41a1865f025a4f6c7098c2508fe300c10e8c492ace444470f8e7922914cf68f8933d0b76364c61d903d18ba3accaa78f8118b63d047368c1b2356378c692811523d534962888d24a67b52e420f8024a2db34341b1923b0b76364c61d903d2052553c7c0927123564bfc8b6933d18d6276c0b491f72476364caa78f8124e24044736865f0686434c74e8c03234d40466c9954f27754cf66d891f5267a404470d945b20ba084c937505d978e3a6c5f5836320ba2f3c22b8f2f179e115c7b291811ebe3e4c2248b19283240ecaa78d931f0230e485c8f4117e635147388aaf20fd3cbe7df94332b023fc477f8f431e5e364c61d8beb1fe240f4a4593d29e5f3e947c98e2d1232084c65a8cbd1e0e34146098f2f1db9516e4ed8bd520762f3c22b8f651ed61a3c7ec8f4f24fe45ec8e38b591d6a52e419c945b122249940b491f71c2646ac6128e1708563fcc88884911896314c263821d25c230348f98bcd0cf21b9c8ab545b9ebe516c67f8d93187640f4a459419180a0d147968ed2a8b742e4af1516d9a1a16ec6c98c3b207a40a4aa78f8124e246ac8f391e9238e4bfc8f8916d18d64f6ca2d8e03207642e2701ce031c0e39b47a091ef1792378c1fb91eaa3df2d648f78b8d25e23794a724e03a8b631ac9ed922f0a2234928b6cd93187640f497f8db123ea1b6c99e507fa01e41fa8b5d16b19e245b25f9d4191b2630ec81e948b179e115c7b28f6b0d1e3f64af18cff180a0d147968ed297eb40ec85c51a78cbe31ac6c98c3b207a522c61289190a2244941db880b1892459474c9566a9cb16fc74991709c3b351c6c98c3b207a522c8e28e1c9a4b351c6c98c3b207a522c96692df1eb2193c69294e51c3b364caa793ba9a4b2f245e784571eca3dac3478fd92bc634949408b591dfe378c7df91b11ebe39ec9f2545b9b2631ac6a393db187640f4a45903b179e115c7b2954f1f023a6c43b945b1c0e387496f92cb1e82193c85c94e525023bfc7df91811ebe3e4ca0c91a6a8b7364c61d903d291631ac6a38e9b10ee4f6c8f78c8b191a516c5ac8deb17ea2fcc096891124ca0d8c82e923b02d2384c8d58e17179e115c7b28e03286e4b9c7508af121f23a647518d932a9e39b49dd4ea3a5be202c3278c591d46434c74e913122ca153c58c88111ebe3e947f094bf2961469e5579284a9cb24648e2545b97d22f3c22b945b19a253948c051ef9b2630ec81e948b179e115c7b2943323023d7c7dc8f929a1b16ec6c98c3b207a40a470991ab184a471c97f8d0d284e4aac4ed91f523e2317470d8bf323dd2fde2889124980f2f3c22b8d93187640f42dd8e071cd6399c7c98eb309a647ba685cd93187640f418a82971ff53f2e1a9954f1b26442473493baa35746acacd8e231b2630ec5e784571eca3dac3478fd91e9e3f2c9048c252076385c81e91c725fe16ec6858c071c1e2fdc09689db1b6255348d38eb3178e317491a8b2525492fde6858e0f17ee3f2c2b38c251b2630ecaa78f81207a4a8468692a31cf64fa493892f517d6) (ReplayFast.packedGroup 6 0x42066cb95d916b24a04aa58cff1e223e4c3f38e6f1a1e4eea71ecd93187636c4aa7911d047a4f6c5e784571eca38f472a92811dfe3efc7af8fab277538f688e823d202e2f3c22b8f652bb2396c940519f8b1a33fc6a38d5b1ab2553c6358f1b07d23cb49088345233e431419a813b252531ae65090a49d6b447411e9017179e115c7b28eb51cae576472d92809d6b364c61d903d2916447411e8ea11b624f6c6a38bcf08ae3d949398f5f163250c463083451fd248ea88ecd93187636c49ed8d47202e2f3c22b8f652a9e3e0488e8c5b1e823ad46cb8f3d23023d7ca0c8c6b1c7a43248404c6b979e115c7b28d93202e30ec75a8f6b205636c49ed954f1f0205bc5aa90b929d631ac0b790b91b2630ec6d893db179e115c7b290171d6a3cf47af94191a8e40f4a458b1923ca50c2635d2711cb631aaa7dc88d29f53ad66c98bbb187636c488e8c5b0686197caa78f811e82306c60b8c1127b62f3c22b8f651f560c347af8fbf1d6a50cc77f9513250242e42e88a1d02de49a48fb8a21004a320c84891eaa23b364c61d8db127b62f3c22b8f652a9e44748f68eb51ebe3eac9dd51ed9b2644748f68c3b1b624f6c5e784571eca553c7c08bb71e8237c488e8e5723da47a4aa78d931f023f34938954b176e3d0488e8fab187636c45368343223a2eec68193db179e115c7b28fa51ebe3e4c7df92731dfe47e485c4df1a8663eac7af51f99e8628749348a211782412c98c90b31c563cec74c8b890eee36fc8964fcdaa9e364c7c091ed176e3d04736911d1776351c72b923b0fae144496f5541a50627e288ed1ed1b2630ec6d893db1a8e405c5e784571eca553c7c08d971e7a2d648c08f5f283238f45db8f41219242069388e6d2832240484050c996b247a45e784572a963e4c737819114062abc86483a701be447465395409c7b381471f8e3d1b2630ec6d893db179e115c7b290171e7a3d7ca0c8d9716b22f1c8c08f6b205657646a3954f1f02394472d8f3b25022bc453e8fcd143a49a48fc8a211b1237cc6f88c7d22223a6453692712b8647ac7c989bf1f65408e6829022a3db405c5e784571eca3dac0b791ed1cae57648158e511cb63cec7e69280a3db364c61d8db12a9e3e048f6927116aa05bc9ed90b918d7405c5e784571eca49cc8c08f5f18d62eec6b88d972bb22e9c7a1928121a63a9c7838bb92b1a4d72635d419202e2f3c22b8f651ed61a3c7ec8c6b1d822e9c93e91e31ee531aea0c92732302351c80b8bcf08ae3d9463595d928623d0c8fa4ea7a02e365c5ac8bc7179e115c7b295d91e86309c53191ff21cd434e5e7845723e931ae6c9941924e6460461d8bcf08ae3d947b5868f1fb240f48f18f7326324fdc0068f1d18c247d627480791e0e3f848ff94bea3c7340c7698f2d068a30126e6ceff29d63d0c6e652739b26405caa78fbf28663cf45dd9272a3db364c80b8c3b207a553ca4591ed1f7e50cc79e927302de308c70a92a6a4e753aca8993baa3db05bc61d8db127b6405c5e784571eca3dac7af91ed23ca3f3472b902b24e547b66c98c3b1b624f6c5e784571eca3d7c58c9419207a522c6a391ed286231841a28fe92475479671f8d93163230ec81e948b1a8e405c5e784571eca395caec92811c3a193c28892dea863405c5e784571eca365caec928119fe50c28f6c16f217148ee6c98c3b207a2a0c9fb51ab9f7e50cca758cfb1e223ec4006901d28d621cc7f85263979e115c7b28f6b0d1e53ac6478fbf2a2a42b2686c1b525195596678956497fb3d7c9408fbf1dfd43ae8758bfd22015156680909ca02f405ca2a8d0d2b36388c6c98c3b207a498c9f491ab24122f3c22b91c725fe16ec91d91ed247602dc0b491f728aa3434acd8e231b2630ec81e926327d246ac8f291e3184a553c7c091c725fe276c18491f524c60c244ed8beb016e5154686959b1c46364c61d903d27d22f3c22b8f651ed61a3c7ec8f4f18d64dcc3868d471d3243a48538e910cbe434c753903f0fca17b478e94dd21623414242948ea3eb3f248fa8c5d1ed250947038e211e823514649850f0602300c7468c0f1a1a498c74884a926ea566c7118bcf0c9e17b48b58d7b110640fc0309274981f43ac74c8c0f1d0e397c8be4c0f8b2a303c2068c4f0f5d324ea2a8d0d2b36388c6c98c3b207a498c9f490e921fe3a442548e9926ea193c2f68c9322d547b68f88bc9052247b48518e011bc6509475a8e5f1d6646047338f9302b644242f6871129b9405e6c98c3b207a498c9f491ab2412471c97f8dcb202e47c29bacd451a1a388c5e78457201e4e9c0439374a8ab3434acd8e231b2630ec81e926327d246ac90491c725fe16ec74d874d127a2be475991f11cce53746e5830928aa17b474c8e5f221134366c98c3b207a498c9f491ab2412471c97f85bb2052343491d8bf523e2276c7bb874d23ea1c3465d4f77a4c6364c61d903d27d216ec81492091a1a276c91d91ab27ba1c3465dc65f0686434a9eecd93187640f497f8db127ba47d25facd93187640f493193e92412343491d85bb205246ac5e784571eca3dac3478fd925fe2fa45e48af90522428c8f68e011bd2378ca128b591d6a3acc8fa91811cc6351c9ed8bf51f263d7caf18e6f140650645988e2f19fe396c94587e71f624ecc8ee894d19764b1c89591d9125a062c6558f76a4c748246c98c3b207a))) (q (q (ReplayFast.packedGroup 6 0x40f42dd902927b63fec80b8bcf08ae3d947b5868f1fb2509493e8f431ee6576467f8c671cb62eec7888fb11e5a00341a2929d1b0645aaa12d21d16aa3b04a128d051a063a9c78354259d822edc90e8b552866364c61d903d0b7640a49ed8ffb202e2f3c22b8f65284a2eecaec8ea71e864a0451e8f0718ce41949938ee326ba00541a38d40a84b3b042dd8d93187640f4814943316b24f6c759874d18ba386c5b591cf200a552ca1291cd176e48745aa8ffb202e2f3c22b8f651c322d645e394131cf61d2c6d98de32119504e72b8d071c562d64646954f1b263e04859800d0fae2e241ee8f1d1b7e504caa78d931f0236146c0900d22d635147508f4107ee4382a09d4131e823514a95916f25d6360cabb8777192e485c8e292629c3357647538f43250228f47838c671cb6419499394311dc64d7467b8015068e3b72a09d54f1b2630f49dd4bb7a43a05bc2dd8d93187640f485c9028a953460490e8b5528662d645e38bcf08ae52a28d5cd93187640f4a4594332a9e33fc6338e5b1e223cb41a293bb1a8a24648e254a9911a52a47834c67aa9e364c9e451e9810e3bba8f3d1e723d2319a90ec5bb1b2630ec81e9029243a46acaa78d931f0216ec61d903d20524f6c7598c5d28662d6411e8bb71e8238c470a941324e22f1c6f58e1b1c32405c5e784571eca36b4a198b592b86364c2dd8c3b207a40a49ed8eb318ba08f45db954f1f023d0493494331b2650646a28b59191a322c2dd8c3b207a40a49ed8ffb202e48245e784571eca3dac8e392ff1bd2378c8f88beb23e6340c860800d231a1d2caca51f3a0563cf49a191811f262abc7389285157653ca934d4330322364ca0c8b592b8616ec61d903d20524f6c7598c5d047a2edc85c92691442553c7c08f411a8a38545e38deb1c3638649048bcf08ae47ac8f98e8725a6131c5e090fb16d63a649388b191f1a3c948288f931c7e392426d91811eb2495488a4dad9b5a50cc5ac95c31b2616ec61d903d20524f6c7598e1b18ba08f45db90b924d241dc91c84511442553c7c08f411c2a504c9388c8d19163fec90491c725fe37a46f18baf23e22fac8988c3f1a06395c91d90dd289d44c62dd8d93187640f49ed8eb31c36405c5e784571eca3cf48c08f5f1f26546412d8d93187640f49ed8ffb202e2f3c22b8f651ed640ac79e934323023d7c57a8f930046043c842824908ae3e4c715913124da202a6d6d1eb23e6178c6d68def1ebe39c47158f3d1a0e395c88e923aa357287485c521daa9e364c7c085bb187640f481493db1d66504c938943316b2405c9048bcf08ae3d947b5868f238e4bfc90e8de71bc647c45f591ab23023e4c12d905f2a9e364c7c085bb187640f481493db1d66504c938943316b248746f38bcf08ae471c90492ff1bc647c45f591ab23023e4c12d8c8d191633fc51e8e5b205e10ac9718f41077e41943f38fb123a63b3c8ec894d021e3e6282fd281191e57643a58e57247600345c48dbf2a0146ae6c98c3b207a16ec81493db1ff6405caa78f3d1cae46ac9dd521da8662d645e38bcf08ae3d94ae191eb0bc640bc0c88a3d17f946ae6c98c3b207a522c7df91ab077e53aa817cd93187640f4aa78f810b7640a49ed8eb3282649c49dd8bcf08ae4ddc6c98c3b207a522c80b902f1f7e3cf472b94eb077e3732817cf6523023d7c7c98b191f1944767258b88aa3343ec62890f4a8273174a09507798ba553c6c98f81187640f4755948b239a1d3493854338b76364c61d903d20524f6c80b8bcf08ae3d947b5868f1fb2553c6cb94331776340c6c98c3b207a3fec72a90771a3235141df95191a8a38bc5dd8d031a0e3c7488e93fcaa33003494e8d832a32340c6c18a5922d240bc4fc83e706e141deaa78d93277550ceaf193bb1b26405c6cb8d031a0e50cc2dd8c3b207a4f6c7598ffb179e115c7b2954f1f02351485c9077119a01bc90e94191a5e3d7c72b8f1320be56549388e7b0e9a2dac25494c6a43b364c61d903d27b63fec6a28e31202e365c5dd8d031a0e4304006921d1c7e57c485883450c9e48a459a900eabe338c40ca848d2be143066a28e311776340c6838f1d27fa3b6e0ca90b0a43b364c80b8d971776340c6839433230230ec5e784571eca3dac3478fd91e9e40f494e93f71b0a360c4a88e7b22d20d14127921d20de48a476d9411032a32cc1858f0721824184a5f8fe0a23b06548e253dba02e30ec5e784571eca36c49ed911d047a49cc7af8e3d233e364c61d8db127b62f3c22b8f65223a08f49398f5f1c7a3ad45aa8ea1202e553c7c08f6d23fa38745dd95129c3b2e9c7838ea724e22c6470e930f0c9d47f661d8db127b62f3c22b8f65223a08f49398f5f1c7a405c9408fab2bb1467e7d58d969edb30ec6d893db179e115c7b2911d047a49cc7af8ea1202e1a5c7b68d93187636c49ed8bcf08ae3d9488e823d24e63d7c2748d0516b22f1c71e8e3123023ad42948ea11a8e398c80b92092a9e3e048e392ff0b764fd48cf8e7b23fa3e4c9388de714da273c2a9954b26e613dc041908d240d3db69408f6d2bb138f66c9954f27753db66c98d0309d231841a28ed51a8205440698f6c9d6b447411e8ea11b2630ec6d893db1a8e405c5e784571eca553c7c091e91d6a49c471e927323023d7c8408d93187636c49ed8bcf08ae3d9488e823d24e63d7caa78fab2775) (ReplayFast.packedGroup 6 0x2f8e3188315207d4e0e3bb8a3d036a4e0c984558b905638a46588d01213a00345c490451b7e562c9355035976e2c8481a5219a68e3e0c68d819d243151a67a18bb702ea3f64a3452a5976e05d46118e1525493f5669e8d4527754e8669f93baa7df028c0ce93ee98f733246638c7a9f8733246638e26995f32bc65591daa64330e49238d1b18763fec9908fc2a90b340c6cbc96b216131a67b284571872491c6348d971cda352c2cd8303259a340c4398cb52909365e61c839d1eca115ca0682490926340c6cb4c6998d230e41ce8f6508ae2f3c0ba93a10b363d9422b8c39248e352c7368d591a0e38c461f839d0a2250cc966880b0c26193c6819229032a3f5421d929322dd4e86a0693a30492124c72b8a831b2e33eca4d85691fd240749d09017a02e3dd28c6cc8b191a4632634cf6508ae0e7461c8c73281a09247fd8c3b248e346c634932d28fe340c6cbca8321663b6450c949aa02f42e47aa4cf19c26009c7575547847a10ac9408f332a8d55a66a58919286655a26a3d2911e0d3fee68e90ef9872491a7e5ce87010e3e3c28f90baa86739b428892de9b1f30e49234b9d973a49f47608c4ca8032d646648cc7280157e693e8c132bf150369238d1d1f86346c61d8dd1265a4e8ca068f4ca48f30ec9238d8f207a4eec6348c6d1aba358c9f7523b8f66491c61d903d277635746b18c391ba2363a93bcbb7164249daad9ce09045656caa60ccbf208653025dbcd93187640f45db8e232b3648ec78e94331f9617b48778ffb1a8e537467894331f9617b45db8d93187640f48778ffb29ba405c5e784571eca57647a18d9716b22e9c5f18c232a9e3e046828f07090a1444a5b9271105e3b42678c69b216143be80b94331b2e2d6479e923b1e3a2f8c6118d93176e566c7118bcf08ae3d94aa78f8121de33c481b8be3179e115c7b2901728662e9c6cb90ef1a0a3c1c5ac8bc71e7a46045db8e230d3a220ca698fe11ebe4f0c9ef9552a06f45ac0b8848d1ebe40dc82b8f40a1df48ec78e8d93176e566c711954f27763524734928518c312348585433976e39646c98d0324763c74acd8e23187640f4a1980071fd24a7463090ef1ff550ce5db8e591b26340c91d8f1d2b36388caa78c3b207a50cc7fd93db221639a49dd5433976e3964a199253247550ce681923b1e3a2edcacd8e231a9242c291dcbe31846364c5db959b1c4630ec5e784571eca3dac3478fd91e9e553c7c0903d001a1f9491d87e517c62edc80b8bcf08ae3d9474894330fca00346c98bb72b36388c61d903d1a0e340c72c929d18c23fec6c18d7f221635240ca8e472b7a45a2a19cd971e7a2d648c08e5f28663a648ba875102b63d7c7c986412b8548ee7e58d071a06396491d929d27ee49c473d8cdd20863d0c6308ffb1b0635fc52c916b221635241a28e4724522f2c65a8cb3291e498453193df21cd3f2e5f18d93176e566c7119017179e115c7b2954f1f02365c79e8b592302397c7e5943324e23a648ba875102b63d7c7c986410952570eae18f0897c7364c5db8e23202e30ec5e784571eca3dac3478fd91e9e40f45f194311a6e3b045d3927d1a063dcc8e6800d27ee19443a594109a6f2edc69b8c612be21f9c34d94dc9a6f2edc80b8be31b26566c7118c3b207a3fec69b85bb1b2630ec81e8eb3176e405c5e784572a9e3e048f38e990b76364c61d903d1d6605c45db901717c6566c7119209179e115c7b2954f1f02471c97f8dcd1f7e46047af89190ece0eb49388f071fc21d345e18c2724022d54aab952d1372018484251e79b2e3cf45ac918106a6056c9388f9323ce2d5475387671e0d34dea1987e5000e3ec478e8fe92be2340c877929ca8632edcacd8e2328623ec478e95f11a0635248585431976e405c5f1959b1c4650c46c98c3b207a003469b8ffb176e405c5f187e52866566c7118bcf08ae3d947b5868f1fb2340c94e93f712a2360c821916b1ee60d1479688c9251550c66a49430a39b2f3c22b8f651ed61a3c7d48fd91e9e3ec478893a51c4e3324a084d37976e405c5f1959b1c46351c6309430a4a7340c5db8d472b36388c78e925322d2399c6ac869b075a537494985ed1a6e442a877cd8321dd57c65db901717c6388c5e784571eca365caec907b250131866c9954f27762edc7338d471c46318432794dd071a403a630cbb71cce351c6818d071c4657c463053db9b262edcacd8e232a9e35ec9dd8d4522d150ce6c98bb72b36388caa791091cd24eea5dbd017176e50cc7df8f3d177653ac6338e551b9941fe8c08b59179e115c7b2954f1b263e0474385e300220fdc7af8f931e8250642248d451ce241faa19d18128662d642dd8d93187640f481493db1d66386c62e8bcf08ae3d94aa78f81239a46045db8d93187640f42dd902927b63fec80b8bcf08ae3d947b5868f1fb2522c8d58f73250252a4a198b59002216ec6c98c3b207a40a49ed91ab291648741d18ffb202e2f3c22b8f65250257646818a832166003478e93371a06364c61d903d2916553c6c093bb1c62351448c91bca66f364c61d903d291646045e784571eca553c9dd8d4522d245bc75094191d2220447af8fe10a3e4cdaa54d27d2bb23e4c7608d031506096ca5490b31fbe3b640878a1928f6323a8e6d2710e9a2dac8e691cf200a552c7c994251d2249bc0b88f5ea84b2edca198d931876)) (q (ReplayFast.packedGroup 6 0x115c6a98d5125163ec43f2913922163a64030815b1d5637547c991811f7e3bfc7a183991e7a4814798850f06124412a91d5232179570e54b8fd11f06185c6ad8d612a6a12a407995c31ab635849a69534ab87570c49390f099eb4d34aa64fd19ff6115c6ad8d612a6a03cc7e88cf51d320d4c12d940f0856570c5ce89271e863bfc7df91811f262a5c87a4cf59fa22d647fd84571eca356c6b0953505ca03cc0ba8cf5281e10ac7b5868f1fb2488c73a86d72b862e744938f431dfe3efc8c08ced2bc638bc72d893519fa33cc6918d551c5653844a68f57034d33ce7c98a971c3e147c87292f119e637a41098dbca44733d47fd84571eca3dac3478fd91e9e49fc8bd8fd116b24154a4892231cae3f446ad8d612a6a2d647fd84571eca3dac3478fd91e9e49fc8bd90552bc2205478c8ec1192a3ea493e8ead2786416278ccfd11ab63584a9a8cf5281e2d647fd84571eca3dac3478fd91e9e49fc8bd90552922488c5418d07055a10ac74580f31aae35446aa935720d6249c8c090f721c6147c7438f931c5644dc30689eb0a763c649258f591c5e41a275ec42b07d603cc54b8e1f0a3e5462676c42b1c2a1f0c95b55c39ff6115c7b28f6b0d1e3f647a7927f22f62d64af095c2a0d341a4a7052239ff6115c7b295d9174e3d0c62654919ab63584a0795351642361c921505596b23c1ca008fa9291e4bec6619054a487384c616933717f6490a68fd06f1a3e523caad933699eb3f4472f8cf51a0a524436b8e5f1fa22d646a98d51126a33f44a290a10fca001c8228f59217a32ac65c9222a9231b5c72f8fd116b23fec22b8f65292233b43f280070bda3d6475e8cad1e863dacaec868f1fb2578c320924899eb354c6a88cf516b23fec22b8f651ab63584a9a88150fca001c2f693a51f864eac75e8f6b0d1e3f647a7948f2786416267ad139015e4282656ccad196e4452676ce5f1aa635444a290a0995b41147138cab995632b48ac4fd19ab63584a9a8fd122fd52466a98d51292133ce7ec8f4f1b22355c6a89115129a069c8228cf323ba33b467a8e6126d23c1c4468dba99e738bc6758cf31ee654b474b4fd19fa23fec22b8d5b1ac237a46f39563281e43848c08f931aa235548998e5f1aa63544a108138a26718348995421a4be44e405790a0a1c3356c6b09563281e397c7e890e1175a3c347df95812842538c77f8f071b723d0c415953f296d558e6f48fd121c2356c6b0953502ea558c6fc85e31ab63584a9a842b07d6380407995190046379c7e88ffb08ae354c6aa8f93210a325c1568f2121c63f847448c51087642448908eab1ef211849da4c979ff6115c7b28f6b0d1e3f647a78d911bf2178c6ad8d612a6a10ac1f58e0101e654640118ffb210a115c6f38f931bd23f443068c96aac746045d68f0d1f7e5604a718eff1b723d0ca5b927d15ea5084ab19429183e22bc9de5421a1c23efc77f8f431e6252dc6fc8fd1178e356c6b0953516422054a108f3d1686519a6c8c9fb1b21325e6ad8d612a6a10ac0798ffb08ae354c6aa8fbb08523b3c7bc880b192e3a4411792eb224d325e8718e890d164484975c43b1fc13f462f18d5b1ac254d41f580f31d320d4ca07842b1fa238046fc95189fa3356c6b0917f2a69558e6ab8d511f7e5604a758eff1e0e38bc72d8f43296e39847148cb11fa2558a870cd5b1ac2460ca9a5491abce1e2ca488b88aa0f001c7ac87e513f63f0c2c290bc9b0f356c6b0940f1b0e541a8aec5850a5e42f44a6904506da32cc8ae4d8594da2dac6c25363a3023e4c9b18e1f25e140366ae8d631b0b3adc7595413a4e2411c68d8f809c3339a472e951f16de3c443f39125871a4492699c3531cbe25341d3925f22c634cc92b508fa11e3502937cbb716423d346c594271d6d45de9d7932122ee4e8aa12cf6b0d1d401676095330ece56328e7cd591ac23aeaa3dcf8f1ed5323e6a4876721614eb650c93aca7df4fbc81e4dd19ba240f26d8cc3b1b61505661d9414aa0f541c81e4f4998763d22ac3d58720794f8e9f1903cab23564481e531d98764c72a07d40f20794fde9fb903ca917522c81e54c998765322a3fcc3b28fd4fa69f4903ca94730eca514ebb98763aea7ebcfd720793ace759903c9e9b30ec7a64fc99f9240f298fd31f207940a6814903c9b1730ec6c550ada15a3cf25d2c5470cde2e928dece671a9e14449654d099c3e342299bce13185a4aaa9b9c70d26e624f4882521d8db6501670d9404a383249c20f91c09de72ea42a388fd1de552a665a91daa927185ca4951ab84b654fa831d30520c546567178cfb2329452e34b8d01268952f69d7914b2979317681e8bc71bd62e7c59085bb1d663174ae5503d98761f1c81e5535987654d2753c1912aed54b61b68dbaabaf2f0caeb50e79786298c873536f984e4dbaaabc5bf2109373655d92bcab072eb478695812b054ef678393bd105632c464f92d9034e42f28f3ca6321ad57c6043913ca39b3cb47694d379e5a136c88d5431810e403a784c74b21392fee5fd92aa9797397c0ad9108ab8752e464a935697f72fec9515175a10636e2adec57f226d391e89581492259494e94e8cdd2139515606994549d9b442476691349bef30ac5318df6a7b749f476094abaa6652aa82bce2910560d1c88a53df858a5152776c56f1dd94f0e5e182ad205940de5e188b52bad) (ReplayFast.packedGroup 6 0x3ec46df908927ca42f47838f5f19363c0c70a8c2b1e51408e7e0819127ca408c4a681a71e0e3c747c491d31d9e4e148ae8f3d2bb246048428f93019e387c82590fb1d5638546029280a2bb3aa46ad8d612a6a2c846c3848b266d3f067548ffb08ae3d946ad8d612a6a0fac7d28f5f210a3cf40678d872095538672b8d0326322d0c859900929c150ee7548d5b1ac254d41f58e131b0e44fa9aacea92be6356c6b0953507d64d5489f8eab1b0e3cf472b8d03263250ec8594ea79d5a3fec22b8f6512024ddc35a839d1f4a3d7c70f9085019e560c7df8ea91ab63584a9a83eb209643ec7558d871c0a383470a93551e7a3ceca7585251a0642cc0da800d1f624a3a9efce5727bd57ce7fd84571eca3dac3478fd920b23d0caf98ffb08ae3d947b5868f1d4e3c5c7568eff1f7e3d7c67f8fc122ba57646838d5b1ac2503c5988e5b1c5e348c0b886211a924a2c8f187e707d23cb45a192db23b6484426d83451f062cd486295871b9157ce7fd84571eca3d0c7b5868f1fb23dccaf98ffb08ae3d947b5868f1fb23dcc7a18d5b1ac254d40ba94691e4e39447568ffb08ae3d9477f8fbf1ebe23d41c381912302486c6118d5b1ac254d40ba8d531aa2348c73e929f256a4a949278ea121b2503a90dc5d11a0e39446118ffb08ae3d947b5868f1fb23d3c6ad8d612a6a05d440a8d571aa6354495a92a51d42503c89c87e5000e17b47e193a524363fa4767948f2822450c5e1896d2b7a47747c98ceb269a344c9ab8f8314c640b2793cf272bb157cea348eff1f7e57cc9b88e7d1ca23ab47fd84571eca3d7c74080071a4d4dc6af98ffb08ae3d94aec8d5b1ac239f4a9a817526e1561e863813b252545766ad8d612a6a2c846c3939c9d4f3ab47fd84571eca3bfc7df8f5f1d4e33fc7e04ea79d5a3fec22b8f651dfe3efc7af8b311cb6356c6b0940f19fe3bd47538ead1ff6115c7b28eff1f7e3d7c598915d1d5a3fec22b8f651dfe3efc7af8ef5268a2404ac38b311cb63dac3478fd91e9e3ec44a6800d18f656eca4794912bb22a0c8268779217931ee7d8800d07d2400c3f38ead1ff6115c7b28eff1f7e3d7c77a93452b0e396c7b5868f1fb23d3c6ab8d53228632e48eb8cc3291e5244aec8a83168642ca8aec62120c93a9e7c18dc99c5e3fec22b8f651ab63584a9a8b211aae3544a578eb31d6e509caec8d070c42352494587e723ba32bc65b91d69deb396c0da951d1dea4e0a9a2cb311cb63324663892b1fee25347d8951d1c4d561e7568ffb08ae3d9477f8fbf1ebe2cc472d8f6b0d1e356c6b09535164233f47e0940f2b0e0b146838ead1ff6115c7b28eff1f7e3d7c67e8b311c5e4d146598d49287d561eaec8c251c26361cac3942717f64e7473d8eb71e2e3acc6e48d5b1ac254d459094271d6e52bc7594dc99f0624046e48ea722ba24ac7fb8c7b14a53a9e7fd84571eca3dac3478fd91e9e356c6b095351f2248746d94fc19662396c6a98d510ea2275489c8fc1251540063a59328ab2332a4ac84d279846356c6b0953502ea354c6a892b5254a3a84a078751227156465ac8c8d19163ab47fd84571eca3d7c8c08d5b1ac254d41728d1d034e36fc8ec95151c5232d495f8f931d361a6c1c68de70022564488c4d1d96b239447568ffb08ae3d947af91811a3a349c9dd90011d4e42f489d8f931bd23a643a88f830022154ca2b4e819ca2355c6a98d2324363d6490f929f191632343bb8e810d763344714874b2aed57ce6ad8d612a6a05d4af98e511d5a3fec22b8f651dfe3efc7af87511fa2394477f8fbf1aae354c3f280070bda41147c4921b24423b3c6d3938322863f0c9d28e771972475c94b94711a020b1465554719ff6115c7b28f6b0d1e3f647a794111d5a3d7c8c08d5b1ac254d40ba8815291e2f0ca3892b9271e37e475081b1222e446c7448e8723424d5c32291a4a573356c6b09535102a3fec22b91811d5a3d947af8bc328e205d46aa936f25724eac750934d22360e347ff52979f86358494b55f3a172503a7e8cd531aa244e405790a0ab873e4ca4ccd5b1ac254d493e8f311d820a446268bc529314e0e6ab8d530eee450a7ddcaf5196a4afa891cd531aaa0e043249122ab7b35446aa95bd1f754e466b08d5b1c364e4475953559f7e3bfc7a193551c0a384c7068e151e7a3ceca759319270536166b08d5b1b093ab675693552b863fec22b8fbf23023e4c6ad8d611fa23e0caf9940f1cbe354c6a88e2b02b633cc89b80af21414d56a788eff2a664d5289bcd511aaa17b47678fbb071a44da756cead1ab635847e88f832be6503c6ea95c31ff6115c750864125023bfc7df8f1923013ab66ad8d611fa23e0caf9940f1baa3fec22b8f6516b23dac3478fd91cbe12a4a9a88151aa635547568e990766578c9408f731dfe49f47df8ec123024214aa18b2d1056327488f91831e0e029441d8f31296e367c7ac8beb2a02410caec55439d32356c6b08fd11f0657cca078e5f2b863fec22b8d511aaa3e4caa18e2b2446069a756cd5b1ac23f447c18b590bc612a4a9a80f321e53c667c98f579c5633ce72f8d531aa235540ad9139244617b2af1c5e31ab63584a9a80f302ea2ed46fc92b718aa438a911cecf1f760e3489b55f39ab63584a9a83eb295e1c647598eb7085657ca6eac2231fa23e0c67f8a3d1cb62d64ae184a91ab63584a9a8aa51ff6))))) (q (q (q (ReplayFast.packedGroup 6 0x356c6b09391281e397caf9927d1d8252ac7568ffb08ae3d946a98d511f7e3d7c3a88191082644e43f280071f123d6488b8ffb08ae3d947b595f31ab635849c8940f1d5a3efc7af875124fa3b04a5581911aa6354472f84132272001c7ac9001205646047148e2b26ba3e4c5f5950729323e0a88bd12b194e05c488b5391a72208f49088f791c5239849c88ea12be649f476094ab1c5e396c67f8a3d1a464a2a908d4eb1f7e57cc908927d1d8231347568ffb08ae3d946ad8d612a6a0b948c08f5f1202280c7c1954b1f253de67bc95f326ba2fac9088ead1ff6115c7b28f6b1da24d8c7df902b23023d7c4808a032b863e0a9b1ced12be649f476094ab26ba1614a5b92111d324e4411e8ea1189a3fec22b8d5b1ac254d417294eb1cb633fc51e928b1f6225346d28e2b26c657cc93e8ec1272208f4a758e5b19fe52ac51e8ea125163b8c00a915d1b323c1a9b1d3631e793b46af994b726ba4e4411e8ea124fa3b04a558c4d1cae340c76895f3242249f47608c4d1d5a3fec22b8f651ab63584a9a82e523023d7c4808a031f06552c7c94ed19f7e53ac51e928b1f625724acb800d1e0e42cc6138b431da220bc7c15211a72208f475095f324fa3b04a558ead1ff6115c7b28d5b1ac254d4172921129d63efc8c08f5f032205c4ac8935d296e16146aa95911ef1355685e894d1f123554828910d1f263a1c70f92f0ab2357cc93e8ec124224e4411e94eb1f7e4a047548ffb08ae3d946ad8d612a6a2c84ac88e7b26320d1caec8f071b0e4cdaac8d59127223a84af9927d1d8252ac7568ffb08ae3d946ad8d612a6a0fac8c08f5f02e2532c7c994431f0636146228d08a887064465a8e292b764e2445794432a0948467568ffb08ae3d949088f5f2be649f476094ab147a33fc72d93911d424a2c7d8894d20023cb41a284db069e3aa46b08d5b02e2301488b9167194e56ec7fb935c9ef339ecaf9927d1d8231346ad8d612a6a4d74a5b89fb1bc650247c15211abe649f476094ab147a33fc72d93911d424a2c7d8894d20020fa48018e7f1d52356c6b0953516423efc9088f3d1b0e4e74ae45001a4fa3b04a55931920014e46af9927d1d8252ac7568ffb08ae355c6a893911d323de47178e5b19fe28f4aab8d07263240044a681a7074e3ec48ee8ed9213e38ac8598fa51f262d0c4e78f82aaaf555caf9927d1d8252ac7bc8a3d19fe4e447568ffb08ae3d948c08f5f0c42427c79684db1aa9555e9c88e992b2257ccaab8eb31e79555eaf9927d1d8252ac7bc8a3d19fe4e4474c8ead1ff6115c7b295c91f7e46047af8621213e05c479684db2aad355674c845702e2555e88691171f262394aab4f79a7223a64ac88ead1ff6115c7b28f791ebe3efca758d5b1ac254d40ba90b92b9156467028e131c1a3854ac84f799ef257cc93e8ec1295606449c88e991ab63584a9a8175263240044a690451aaa385485f914b1e0d3556af9931924fa3b04a5593911d32064480081a71d9e395c7428ffb08ae5644a758e0d1f7e46046aa8e1f1f2638acade4f79abe63fec22b8f651ed63de4af9927d1d8252ac0c893911d32356c6b0953502ea05c485f8f071a0a32cc855935d1c520d1c6cc93bd002a0e346df8f952a053de6a75902b1d663fec22b8f651ed61a3c7ec8dae9d673aa46c38d5b1ac254d45909427184a3adc5fd8eb3243a3cc2800ce5720013556af993191a064e4474c927d1d8252ac6ad8d612a6a0fac7fd8d531aaa0e9c5298ed91ef242cc75591110e5e421459688e5223d4e46af9927d1d8252ac7568ffb08ae3d947b5868f1ab63584a9a83eb27223aa4af9927d1d8252ac7568ffb08ae3d946ad8d612a6a0fac6a98d551d4e408c5968f85224638a4a1d8a531ef2447c4728f5f1e7a4d546c38fc0a8773a9c811912315ea38a4af9927d1d8252ac5968ead1ff6115c7b28d5b1ac254d40ba90bd227644b451e882b1ebe38147838fbf217e53aa9c8cf831b0a412c9c8943b227e38147068e1524b2564468e95912be649f47608c4d1d5a3fec22b8f651ab63584a9a82e51ec646047af8a032a963e4a7b1d5f324fa3b04a558a3d1f7e3cf479d9211036a3d8c15b4d1da9d64a047df902b1e2e3d7c98c877711ea3472ac8d2592be649f476094ab1d5a3fec22b8f652b224964af9927d1d8252ac7fd84571eca3dac0c88dc919fe3bd479d902b263240026e4d5f324fa3b04a558ffb08ae3d947b5868f29d64a048158f1726321ddc85e55919ebe3efc79e8f3b29d64c643bb8a3d2179400680090bd0b0a4d7292cd5f324fa3b04a558ead1ff6115c7b28f6b0d1e25341d38fb11f12496476c92111f7e40ac7af8d03263241340c8909f25023c5c3bb93830d765642908d5f324fa3b04a558f3b29d606d49c14fc1a722412a891cf852be649f476094ab165a3ab47fd84571eca4d74a5b89fb224620ec7ac913b21123d7c783915d1e793e16af98e571a064c645a190b3001a2e246df8f852a02448c9ae50239d4e408c57a8fc11cae340c5a190b3001a2e246df8dda9f83408c7568d5b1ac254d41f58ffb1f82484475593d2a423412c9c880cf287642148c08f3c9a473ec4a7b5023abe649f476094ab1d4e3ab47fd84571eca356c6b0953507d64d74a5b858513f6408c4fd95f324fa3b04a5585851d5a3fec22b8f651ab63584a9a81751a062d0c859800d1712) (q (ReplayFast.packedGroup 6 0x48248e38b9d179e115c7b28f6b0d1e3f645db9058973b2e74a5c8c4d20762eecacd954f1b263e04a459271179e115c7b28f6b0d1e3f645db93dd1f3e4fdc57d83451a9249f49ed8ec120323efc8158f5f283243146d78d751c5e16347e495351e9647fc7838cb327ea31ac73d8f1b25fe302c9625019976e57228ffd1ff185a4bfa626c5bb2076566c8148bbb1d56553c6c98f81291649c45e784571eca05c43b38c4d0ece05c42dd903b2b3640a45dd8eab2a9e364c7c0948b24e22f3c22b8f651ed61a3c7ec8f4f24fe45ec7df902b1ebe406421587190bc63fcc5ac924320a93136a788eff1e0e3d0c8ff8c4d1bd6385c81d959b2a9e364c7c0948b24e2178c80c4e179ebe3cf470b8e13185a4db4955503b9ab6553c6c98f81291649c45e784571eca3dac3478fd9176e4f747cf93f7068a35247a7927f22f648248e3903b1d5a553c6c98f81291649c49ee8bcf08ae3d946338f6f17f93ab685891690d36123482c8f391b5e2e749ed8eff29723efc7af85e320324d7ca8f87e7233253745829534a9172f3c22b8f651ed61a3c7ec8bb727ba3e7c9fb83451a92522c48c90b118ce36ba9eecbcf08ae3d945db954f1b263e0473f93dd24e2522c79c8eff1f7e3ab45e784571eca3dac3478fd9176e553c6c98f8127ba49c482c93db12323ce477f8fbf20fe46047a7927f22f6471c9048b9d29722f1c93e8ec129164fdc1a28d490b7619046db902b1a0642c48b78e2320523854a508fc911063f84117868b21c6019c1d1922d242a42fc7c98f0710565382756cf5f2076340c75653dda7ba4fdc1a28bb71a922f3c22b8f651ed61a3c7ec8f4f24fe45ec90491c720b23ce45ce927d1dfe52e47608fbf21862f3c22b8f651ed61a3c7ec8bb720b249f47608f4f24fe45ec8e39209173a52e479c8c1f1a0a340c78395d90b2237d2861d03b1ebe178c80c8e2321621d9c8618f069edf388c5db954f1b263e0480c81df1ede3d02861cc2b23fe37d281dd3f7068a3524a0c8171216137d66fa90e6a7bb2f3c22b8f65176e16ecacd8bbb205208f479c8db72bb14db62b3936d25fe4f729b6c56702d22edc8e3936ca7ef2f3c22b8f651ed61a3c7ec8bb727ee41649ed53f7979e115c7b28f6b0d1e3f645db93f71f3e3cb46d78c671cb63c429fbd3f716b23b5481d8df91bc6379c86193c71776340c66853c79cfe2f3c22b8f65278e2f3c22b8f65176e30ac6fa941f1ebe190479a8ccb254d507e5db8df518562f3c22b954f1b263e047df8f3d1dfe507c6cf8f4324e252dca45937728cd4f1e7838ba7278e4efa81dd3f71daa40ec5dd8d0319a140ee5ac903b178e2f3c22b8f651e7a2e9c7af85e30c8247ac0b783a321864f4a668cc8d19163fa472b90b31e12194466853d39e0e0ab461590e318aa4ad2861c7671056430a756cbcf08ae3d947b5868f1fb22edc79c8daf2bb240ee81d8ffaa7ef4fdc5db81711daa2f3c22b8f651ed61a3c7ec819121863c1c760905924f9430e5e784571eca3dac3478fd9176e32cc68290c320ae3ab29fbcbb702e250645ac8bcf08ae3d947b5868f1fb2553c6c98f810b764fdc82c8f392bb2385c61693d324e247fc9f492ff1f9236c4a698c5d266e40a29e9cc8d19163d64a4593d319a227ec9f253f79fd22edc5e784571eca3dac3478fd920b2395c98c93f6a5ff2f1c90491c725fe4fa4ae58ac10c224bdc6f1908d236202dc91791b8a5ef4bdc903870d0a5a43a4aaf92a8ab974fa470b8bc71bd62edc8e395cb25524aac2968df923522be48d791b325ca307297bc169025246e68748c89255146a65e38deb176e48248e392ff240e46a497b91b8a19b121465a909d219a41d43eb50cd9a9e32d424290cca9573964353909ca03316ec80c9028abe730e49234ec79d8e3502756c52f20b24d727fdce0f18523ca2651cca3223135863e18641256d56ce61695b2a9cf379c5df94e69ab7356c6b09535102a3fec22b8ead2be649f476094ab2722503c72f91171aae064451e882b19363e94a758f07270657cc93e8ec12956355c4158f07222e28f4a758c2b1d5a06447d28d5b1ac24e44a078c4d2a6a05d47fd84571c164a9c7508f5720d94e0e79d9383200607a46a9815b06a63e4c7c18ddf1bee3cc26abd5f324fa3b046268ffb08ae356c6b095351aae38a4715935d296e53dc78395072be649f476094f71e0e31346ab8e29296e2f147158d5b1ac24e44a078ead1ff6115ca9a875106a63e947c194cd1f25541e6a980072a0e3d647c190011bbe48ac85654f7abe6355c714935d24fa3b04acb94aaa457356c6b092052a69355e6ad8d612722503caf9927d1d8252ac7568ffb08ae54d46ab875102b60d4c7d28f831f2648ac6ad8d612722503c6ab83531f06445c77f8e5f2be649f476094ab2a6a20547308be91e6253dc65f8d572be649f476094ab1a0a0d1c82b87dd002a081c9058dbf1db255dc88b8f3b1ab635849c8940f06a63e0c7568ffb08ae3d943a88f5f1cbe54d459095c925324be48268f3ca9ef35449408e2f19fe088ca7b8fb126bd48ae9ae94b71bbe565c7835057868e36626a8cdf71e0d355e88b8d5b1ac24e44a078e5f2be649f476094ab2a6a20546ab8d511aa61f940038f59225616149ae900b1cc2415c6ed922b1e0e3e0c7178df729d5354e6ad8d612722503c72f8d531aa244e405790a0a22f) (ReplayFast.packedGroup 6 0x39445e38c111dfe3d0ca5b8de31b56579c61791a12826411c3eb8e8721724e3c6c58d4d1d4256228dbd1b7061a463aa7acbcf178e0fdc8d08de329e933be72d933f1f7e33bc67b8f3d2a4e52dc77f8f4299df2f3c6778e2f267e3efc7e48ff11f4a309c5e38deb1e7e46dc6109509267e3efca9394b71dfe3d0aa84cf3d1a0e33ec35d93fd2a11549e6e38bce99df3efc7d28f3b19de2f3c99f8bc71f7e3f246f58fa5184e3ceca938f3f236e0c346109583147a38bc7f885851a0e33ec9fe894d1b4a37a48d04cef9e7a49dc24594b71dfe3d0a79fcbcf267e3efc6048eff1e8652dc6d58dc71e7a33ec6838e2f1a924ff479f800d216656545a19218aa4f3e947df8cf71e7a49dc24594b71dfe3d0a67bcbcf267e3fc45e38fbf1dfe3d0ca5b8de31b5640649a691a107ee356cac18a3d0b0a065467b9527087e06546778fdf16863f3c77993772532115aa93d413208e4d2479291c4aa5b356c415836d1c5e33f472d952d20661f745c8895f23b6353480f4fa59f7e57226b5cd5b040e35ac68d9346a9ff0d1c7f84e11984a512c1488f7aa30f38fc8c34e399c7238425cecd5b201a2e747c052efaa9e3fe2a25d3f72895542e415950a9ef7276c7bd531fa7ee4a849548e132a6a49c41dc861d263d2f266ad9349216141ae8e293baa67f2d6499f55e7975a3c34af394e31b722a0c72b906b179e32e4aa78bc915063c345d6800d17120f747138dbf16b24bbc6f18fbf176a53c47838c2b23424d347438b8521aa39cca7f95c90b0a4f949008ff91f4a3cec35d9527242e051c7d1860d04b64a1a835d2ef179e2f248358de3185e0c348d055e79f7e53c2617ccb9179e553c6ad8bc51f7e53c47838c2b1bd630bc8db8de323422e1486a94ff2b923fe40208f3b254a1aec7a49294a5df553c5418e571f7e20ac6598d012a5a081c76c92ef2bce40942cd940f21725722a9acd5b1b1654d46ad8d8b18e644f4a0755359fae35747c04fa79c6235247318e6d1f4e33fc1df939724522cd421f942c9f4f553c7ba95531ea94e5e7368f71071a4b326b7cbdb17c24c12636c96b18da4fbc9968d5b29464ebca0a93211e9a37147558d4527de32449d191cf1ada3adc7b883431c361c0c7994e1ba4121c64215904a99e3482470d8cf09f1b3c6c65490c69e4b33fc1df8d4d1c5e0d143278f2d251638e471f9229166a403a888d2092096444474c8e071e493a5682c8f30a7df346caf94d71a0762f3c6268eab14c62d645df92c32a9652bc7ff8d7118da4cbc6198f431d323bfc9f7902b2bb23ccc7c781711d2a064461b8f8d18b6491a6b8cbcf16b23aaca5792c31b563eb49d193b11ae235bc6b693971f4e30ac75b819d273654d481d8c4d16b2552c6d58a63116a4dcc38694531d321eac9a18f6b1e663d947c7819102e20bd477e8da113d62394a3c5343a0564d0c86694eaaa6b41647984fff979e48248bf87191c0237e47574e9596b2178c1fb8f33248e06440b88a031f194e5e5ac8dab272e3cc40ce8eab106e4c84961939b20b1392e8098f8ea72f32e45318b59177e3c3a6d5cbcf177e2be46f18daaa5874fdc2c89336a19b32d473090cd19fe429a866ce5b147a38bc7148cc11cc225348cb912b0eee4b1a853ce2f27f94afe65c8c4d27ee4afc57a93af265e4a646398fa71d6e3aac73d8be91e624dcc386927d1d820d1c78390a701f23a649ed8d511ada4334714848529d64a0441b9321266e1eac38c95d9205636847c78f3311ca064417a94f302e251e295fd32f2532121465a8e29257a4afc96192d9034e4e5c72f93211cb6411475590cd18e63e9c75b927d1d824f6c52493af1c9640ec65c8c4d27ee4f6c5ac954b17d23cc4386927d1d8239d445a8a631aa2514c99b94eb250240acaec8e951e65392e783882b1b313a56a658f8ea72f31347558be91e624f6c997929918e63e9c75b927d1d82540474c939710563a5478353979ab64a646b68e291cc635749ed9577272e392c7188c3f203d3a565248e94a19b4cbc94c8fad1aba3e0472b874b21993a569d788b526e543366ad8d032692433294ccc392819564eac9904d24163504935938b8d36327c9c5520b8fba00549058dbf2aee4a62abaccb9179e2f1c7839575231d57c673895f09cdf356c6c58e6f1ce2503c7a0913d9ac63e02920cc4d19724604a998e57157638b465a874b257e3edc9208dcd2a2a069ca80819f1f2e44f4246958d1e0e021c12d8e990fae3a545f48f311872491c8238457210a22d4531850f1ffe441479a8eab183e3c22a0ccd5b189a49f47148ec1197e410c5f48f311cb232d478494c119a243340068b891d3622bc34d919d208a36fc68d8edd2a0257cc9a38f071d32018445a8a632206143c8424dcd996a38b46e654a99cc24b6c6a494a8a8af379ca2b5019a3062f3a5ddce690f6641e25cecf4d238f473c75b4fc9985e53d2a50ccc31982475a61bcf9f186d3dbe7338297221148261f58bce989b2a945e7559b8dee2f3a81dc2e5179d522e4498bce9f3f13c45e753dd81e62f3a9fbcb21179d364e3b58bceaa9f05d45e74cb9902a2f3a65bccb7197244aa5dbd46b19ba4a725e7cbcf08ae3d947b5868f1fb22edcaa78d931f0216ec6a493f7068a4f747cf948b24e240ecacd9029189a48247b794a1218a35d47e45209979e115c7b28f6b0d1e3f647a7927f22f6))) (q (q (ReplayFast.packedGroup 6 0x3cc47b98fc92735343e6f38e1f21f93ffe7ff85e316b13ffe21590f29f7f51d467f8f0d0fce3dac9908b5929fe3efc7ff8f332a963e3c7388d0e9fff10ac38c8e1b18a243da86acb5925862efc79b953d29c643547d28fff1e6543566818cd1068a3dac5ac8bbf184e4f5c6ca88ed21a93e964b594fea9c74fbc9a4819d0146374499655139a060efc6a295710fce3ec47968bad001a0d1494e91691b06544c8f0553d96b254f472b902b1dfe3d0c6d58f30aa7b1a3c7ec8f4f16b236ac7988f431dfe40ac681953d1e1a42e47b94f0d947a4194a3ac3bf29fd54f66818b5917422e7c6468c8b27de1f9c7d8800d175a4a748598f0919ba54f4a3a4bad833a028c8f04f37916a4f12877c02b21dd350e923951f26413f6e6a48171247642c2713cb5900e23f6c713503ba64249bc01391ceab674e6c9ce8dce9ff7553c7fd4d61aa9e35829fbd3f72b65539ea738bce9aa332e46a84cf599ea2f3a75ecebd179d33b6aa78ceca4874fdc9214d1fa7ee347a699cd5b1a6549be6ad926ea563553c9ee92b0a6e731349b950eb989a43aa99bd3f7266d3f2e81d8fcaa97b460481d94bca58340ec9604d09aa9e405a5fdd3f717f54dbeaa7936ea41348246844cbd997232f2aebccb92bad47068e08bcea92740eca4953c399724f0a953d54f254d5516aa28bcea80b50145e7521da43a2f3a8f3ccb923cd439e65c90e6aa3348249ee9518a73b4fdc9ce5261aa9e4982842d085230154a6a948bcea5e340ec9785435997250d29c7d54f271d54c69fb9530a84f4fdca134dcba7ee372a968cc4d25a148169028bcea82b356ca0a5423a8462f3aaa5d03b2a95573eae78bcea06340c45e75183a3062f3a61dcd5b1e91463e8c78bce9b8f371c5e753499ab64d2297cd3f725f155eeabd8bceaaa7553caa95213aa9e484a5dacbb5179d57566ad95d49b3f32e46cf55b5a7ee56d2aceccb92b393cd665c8f34a40332e490055a9997256a27add1811eb62f3aa31ccb928c54dee65c937aa88351045e7531d9ab64c728bfd17f179d517e9fb8c3b28bd4e3665c938ca993356ca64547f9ab651fa9cfd3f7273d4f069fb93c0a8cb32e4a32541ba7ee506aa01d3f7280552cea598bcea78b32e49e254afa95e2f3aa04d409179d5076a0e8bcea8bb51745e753999ab64e62a51cd5b29454f3e9e78bce981330246a1816b05d23cda75dcd5b1d7540b665c902c9ff3553c7fc51a1a3422f3a6c4d34d179d4d4e9a98bce9b7b40ec6de51ada35a2f3a7c9cf9323014c5e81d8c31186a3a640ad9316a15f4fdc857519b9ab6466a8cecd5b233947866ad91e0a333356c8cc51df9ab6477a92bcd5b24ad42e6aa790b8a13342645e74d939b2636227f0cfe1230156067af95829e9b356c7a65331989a4cc28e5d1cb179d362e6ad8d8aa09332e4824517399723c3a794d54f1e5142feaa790be9d5f48247575091a4124242827d54f209d3ff681d8ffc9e57553c7954c81989a3202acdd59b22e545c681d9170a56f553c95b52b5aa9e4ad2956d3f725594aae9fb92aaa5534fdc954514599724512a45d54f254d4a8e9fb92a29f3f3e7c2ca504ba412412a7f5d03b1fd544166269104a20731348815101989a440287fcc4d21fd43f681d90fca17740ec85d50fba41243ea87bd3dd21ed43d69ee90f4a1e74f7487950f1a7ba43c2876d48b21d943969ee90e4a1c74f7487150df9972437a86bccb921ad435665c90d4a1a3522c86850cfa916433aa93cd4b29fd2f966b78be4a9ff30e492354f19ab62f3c754926f239e009c90e4dbb9cf636ea7dfcd5b1a7a35148ef55cda5b657327c6c02b1f1a3c441ac8e3f201d3e5e7718f951f1b16347c655f19f2e57c2672cd5b19c93fc681d8dfb1bf23faa8b1c94522c53cf681594eaa67f371c5e75037997240da8c0d1812b07560c99f8f3d0e964cfc79e95830ca23fc299fd33f1f7e53c4a7f8f072a4e56049fb8bad1e1a3efc99f94f129c636e4ac18e7b1f4a49dc79d94ff1e0e309ca938f7b2542383ca7581b51c5e33fca5487e71e055606a5b8eff1e8553feac1825129fd560e7d295832b023efc6778f07196620acacc8f3d25b256046778f071a0a564a96ccc2529d638bc67e92d90fba2e4400a92e91b7e3b8c82081b5194a3cec71c8e091ec24c54a968d5b27ee4eec9a3931d1c224aaaac9cd5b2b0656046778f07105632cc7df92d90fba2e4400a90031b7e564c2c28e452b3e38e498a8f612732407c9fc92ef1f494fe679d8e5116ae01f49fc5593802a36fc7d295832b0233bc783882b1f7e3fc4714957725de3cea96cd5832b0233bc783882b19663b748ac869b148214bc64f8ff11cc238a496c92bd034e4ff471d8da4ab33560cac08cef1e0e20ac6598d011cae542c7f88e292b32564aa85cd5b1a0220ac659852f1c8a542c8ac958f12a21f74acf8d3d273150fe00a8ee31c5e35249e491bf287d33be9fb95831f7e33bca758a3d1bd638a45f494f51cb628f47148e2f19f652a48db54f59e7a3bfc7a18f312b663cec0da9577129a3ec467f8f02a36f069c3f38da5194a4c22677ccb9179e4cfc6f58be91f4a309c7df8bc71dfe3d0c798938d231d3f266818d49216233441a24deb979e3e94613933f1f7e2f1c6f58fc919de53ac8db8bcf2a9e356c99f8fbf1f4a39d467794eb29ea3044aa78f2b267d304679e8ff91e76) (ReplayFast.packedGroup 6 0x4a249ed8b59177e4d748058f6b1e6a56046d78ff9201649f47608c9f1e0e4a246d7813f206e4f6c5ac8f352b0206449c69579177e39e49ae8f6b265e56d465e8dfb1c0a37e45e88e91042656ec99494bd129a3e248864ff9a05653ac7fc946322e63cec73d8e911ca23d6ca2190d508ad36be9ed900b24fa3b0464f8f0716b24a249c68bbf231e3dac3478fd91b5d55e693e8ec1193e3c1c944900b2af249f4760900b193e3c1c9448ea127b655d49408f6b0d1e57649fb8f171ca24d740c884132b763544938958d2a6955e679a9580aaeb4f6c5ac927d1d8255d2944cc2d18564a22ac6cbd124fa3b04783958d286b145c99b90af1803009c5ce4d51a4fa3b0464f8f072016354445a92812bb230b498f8c01206d4ca6994927d1d82327c78393db16b22efc8058e7b28c94ca6805927d1d82327c78393db16b22efc9ae81912b764ca43a89535286a49c2ac6d02b291653aa67cce311a9a33e271dcb9d24e1327e9ae93db193e38ec82b4d41996239846a0934b14824ff495e50579056415a64fd3db10564d7464f935d068e4f6c4158e292b1a4d7465893db10560d1cabc932f222a4fbc69c932ca22b115c7c993db16b2379c5da558dab0215bc3a8958d222a0e346514c9f993e560480284571b1e38c482b5005a7b62d6493e9005090a3f5a82bd0571a0a52a45c84fd79d3622bc55d8f932582379ca9a8fd7292649c264fc34727b620ac7148b590ade532cac68e9b090a0e346638e99193e41146cc4c9f929a36946538c9f270200547ca90c71f4a115c7c98de700223ff47f58e1f1fad31569f7932c998f15bc4159115194725348228f8919464e0269ccbbb282a4a42944d5d925012f4670a8e131e7953767f1947529c64fbca6e929329fd537672a8d031a92537472a8d03068a2f447968fe925162324a3554dda9ba45a43f38d3925113f8e7f1932108563cac6638f731fb21a3c7b58cc91eaa315497e8fad22f231dc6e78e4d18723f8c990842b1e56331c7b98fd90d1e3dac664924729c6340c6838f131a5e39b477793d69e27331c7959179187210ac7b98fd90d1e3dac66492471a8a4fbc7aa8c5525fa4cb47a68b5929c6340c6838f13253a2964a068eb70686197c82591c114da4eaca2c93ae98ef38342638039209643ec63b8df31b262e72777d40d28a30d1452c9450a7af351471893d72162365424681950d163bbc9ee94ce9ddf48a47778f8e9fc730e47f14c5598aa37e48bf4c5598aa30f4a7f4bd193f23c745e88f671cce40fc318919a98ab3cac6638f731fb21a3c7b58fe326423324a8c4fe3a48e3484a718bbb2525442e4ae85ed2212442c4618fe2a24b449480752939cd235147188d031a0e4a4a9abce311a0e193cae6900eaa33178c215917f1c025462664ccc91ec9331ea718d03198e3f643478f6b1eca4d5cae792470c82178c8bf8df9256e4ac41e48c551d32373c8718e4d1d2212a4af293af264231a40118da0a6af4d5c70a9321177637eca718d031a0e3524a9492471a4238c47349292a6af2d6466394e31a0619046b093571c4e0034a4592b718560f246e78e4d213a4a748548cdd24fe5784a08917b28aa4602630cd45068a31847b84cc79e5619049c790589993008c38c8da118d24eba8c0d1811992331c8ba5181a91e330c6609174a69732cc9a54f2ba7de4cbc9968f2b2642532493e93db16b2395c99c85e3178e3b046818bbb19a20d145e48e910ece3c1c80c8db31e6245cc6158c272302356cac18bcf19724f745ac8bc717d23cc493e8ec1197e410cac58f07269a06447148cb51e1e307c81294c119a200345c48abb00a61a6c1a28dbf1f1e54047af8e9929ad356e6ad8bcf27b62d647548f491cb232d465f934d2086427471494c1001a2e2455d8fb11b7e3e3c6d28f6b194a1a3c9478fd91b5d4606a0c91809e5749f49ed93191d824cbc79591e11d220ab47838d0510563b1c9ef51e1a65e4f6c795842b24fa4c645ac8e570bc6340c859800d171236fc80c90f31b663a64a8050e588561c64a5790e5173a314470cca6d20953cae9f79349265954f6799868e9ffb379c7fe4fff8d1e3f647a74fe59c1e3f927fec4d31ff92eee2e294fea95720dc45f940c9b974fbc5f0932d263a372a86ad0d5187a53fa86acd4921aa491c6908e311cd21714a558d071a06538c94954aba1aa491c2e294ab02e22eec38180df0ea24142a55d0d527de52ac9969415248e2d649d78dab177e298c79b8f311a923ffca9e8f2b26a63dcc9d18cff1c31537625b8d49216245a434d8b0529ba47825e8ce59096e27e478e8f6717a218c48855293a526573480752939cb2340c6a487d70c26193c2f6929d27ae45a48858d7f25253f6e2e293a70c9e3f6aa55d3af1ffe4ebc86a8b591b56298c5df8f37248e52ac2e28f311cbe54f479585912646489c7b95323989a4c8c81e4fff9b3e4e6aa9ed24716b24ebc6d58bbf14c63cdc7988f431dfe352486a902b2bb23ccca7395531f1e3dcc0438cff2a3d52ae2e2817117761c0c06f875120a134ae3538d2b295543569d78a6316b24c8485c93af177e3cdc6d590d51d56148c4a18a6d16d654f45ce8f6b1f5a30d46188dc51ffe3ccc6878f7b1f1d43565ac8bbf275e3cdc6d58f31264242e496190d527363dcca9e8c3f1f7d3dee7d293ef1a9205c417a8f7b19fe41ac7cb89f89ef7)) (q (ReplayFast.packedGroup 6 0x3a6c4158d0529462234a7d908f1daa34bc9664c139a0a53ec00a8dbf2112415c9ae50e589524392af2cd051cbe1d9caf254679eca115c61e8d8eaa334cbc6208f6508ae4ce49ed8b591f5a4fbc996901929ce0ab4a5b8f8f2a3230f46c75519a2fe37e42f19247010e3fbca9a90e52a324ebc74c94a328cd3fbe7388e5f282a17147f750bd98823d9422b90bd29fd3eee4578fbaaaf3552c7c74e2198b638843a691caa17b310485e8c132af14f4612893d098273d9422b8c13275e4f6c73d8b59279e0d1ca5b53cf9bc65022abcd0bd18823d9422b927d1d824f6c783957918823d9422b90bd279e1c0c6a6927d1d823c1c0b8932f1f5a4fbc9ed8b5917aa52dc9c08fd315ea54d46b893aeaaf33cc480589fb2af135c66b88c912a964e8c7dc8f8ea79f49f47608f0727b643549e78bd515ea52da9e7d27d1d823c1c9ed90d513f6402a85ec171217a4cbc6208f6508ae3eb49f7932d27b62d646a6870327024f3ca878b850426532c7e98f8f2a6a515caa58e99275e44646539388aa1f1c0c5f48f31265e3d9422b8fad27de4cb49ed8b592a1e3a644b590c71d1204ec4728d951b42024c8768c4b2b362ffc86894cb0ea22a3c44094571f1d43b60498e9921da433c5ff8bf9151e566c88180cf275e155ca9a550f8e06543c9ed53cfa7b62d641ac9515279e3e3a9c0c19127b542f66208f6508ae52dc93e8ec127b64d7485e904527023c1c7c49579264e2404381950f92d64142993d3db18823d9422b8a1f2af14e0634b852f270142f64a6935d27b64f94620894d27b649f47608f6508ae52dcabc8f070d2e4ebc9ae932f1f5a2d642c290bd14061d447c7954b2a6955e69d78dab16b131069978c411f5a115cabc8e2f1ed61a3c93e8ec127b62d6451e93272af24f6c51e8e5b265e31047d6845724fa3b045ac950f1e0e46ac93e8ec12af2543c78393db147a396c9978c411f5a115c5ac95bb26ba52dc5e28dc72bb146aeac094e720323e4c8d594b6a64f49c4993900b26ba36d478393c5116a3ce4aec8c2d27ee40dc9bd959d1e2e39ccac08fe10eee06d409d918b19fe52a2620d57924fa3b049ed8b591882396c51e950f1e0e2efc85395bb26ba52dc2c289fb1bc644ec67291a1129a069c9f780111f12474c7678457270a3e4a853d58127b62d6480c917f296e37a47308cb515ea22bc67f8d49214e4af2a87d3db147a396c7178c1306da33f4659950f20661f745c88015194a4ba46df8e391ec254b29e2d3db16b22f1c6d58a631e6e3cc2620cc412af24c9c9ae900b27b62d645e38f6b0d1e49f476093c52af24c9c9ae8db527b54f1678388b514c64f1479c95d926a638a49408b9d1d320ee49b94db599fa0a3465a8e5b1c5236d41a38ca519424c42993ce2f27b62d6493e8ec1197e52dc6f18dab28123c1c51e8e7b19fa14bc65993271cb6456498987dd1722567c7208f6127313106abc8c412bb2461c6a0958126ba33fc71794a90fce35ac7694d419a8249f47608f0720163cd46138f389a834d746a093da9ad700ac9a351879c5e49f476093db230e0a3467e852f264e09446b55187a4fa3b0478393af08ae2f127adc7031f1955ee80c8d892b02280c7c94bc59e724f6c5ac8cbf296e2f146f18e5b2342309c80c957b2b0239ec7ad4c41aaf249f476093db16b23104abc8f6b0d1e49f476093db230e55e474c93af08ae38bc93e8ec127b62d648428f9300223ff498a8ff91e0e33f46a094b725e2389470f9413208e54d475d8b6f1a964d7c731951f2b9a1f9a8c3d1872af249f476093db16b232fca5b90ab267e3c1a8c3d00b26ba38a49408d411e0d31066208cbf296e461c93e8ec125063104717927d1d824f6c1468cfd0a5e4c9c1288d6aa5073c1c7fc9314a30f42ac99f8f069ad732cc8ac959f1ad5310693e8ec127b64d7462091871ff24c528c3cd411e0d31069ae900b24fa3b049ed8a3d1a823c1c7fc8c2d275e115c79c8f352b3a276cac08fe1263e31049a35281a7b628f472d93f71e2e1ddc0da912b129a3ec467f928ea15733f465990aa9ff3122c28b8f30a62b3a649ed8b59275e115c8428f9300223ff493e8ec128ba3cc4a5b8d411e0e30b4a739581173a1d44296931e9a8338a47308a3d1c5e33f465883471a824c549a35579a7b62d64abc8cbf296e2f146f191a107ee3a1c7fc852f2502161412893db10562d645da8d892b02280c9c08f93002a115c6df9247230e35344b59282a10b49c49d78e991406056c0cf95812a6a4214678842b019e2e740de904a9ff34a047fc9579197e52dc93e8ec127b62d647838dab20324ebcac08457140636247c95281a7b62d64abc8cbf296e4a0480c9580a50355e494093db0d2e14bc5ac8cbf296e378c5e291a1116e46b473d9381002a36fc8445281a7b606440b893db16b255e465f94b724fa3b047838ff91ed636ac93893471a363e049408fed17a2362a940d0bf250236bcaec4ff9a7b62d64abc8cbf296e378c7b58ff9205653ac5da9581193e2f1493e8ec1032227ec48093e5129a069c8228f8923a63b3c76f93851e0e4a246c491a128823e4c7438bd108ae446c91d93209ff355e465f94b727b62d6493e8ec11b5e3c1cafc8ff9230656027fcd3db0a5e1a5c9c080151b7e4f926d7d3db16b255e465f8dc7296d327e9ed8b59143e4064ac05579aaf249f47608c9f1e0e) (ReplayFast.packedGroup 6 0x2fa49ad94c917d24d6ca62945f1eca115c9f78bdb265a3d346ac8eb713f61444a938c7322f649fc7a78fd90d1e3a7c8c18f3327ca069c8bb94271ee94cbe5ac94c89f4f3e945da8f32a993528c28895271f864b2c7368d8ea8bf45ec8e5cf6b0d1e3f647a7927ea98b45eca62927f2396115c9d793ef17b64cb498e829115f2517c7ba51cba2f649fc7a78fd90d1e3d947b54c1ba5564aa46fd8df9025a2e7406b91ad1836472a9edc12d255153168bd94c527363f6434793db1fb21a3c61e8f6b1eca53fc22b53dba7b645ec5ed93ef265a491c9d7927f1a9a532492393ef29ba4d249908fa719223aeaa64cf330e0653245ed93ef19223eac9d154c9a6423964734923b29921d448be53db88ae3d947b554c59e9e49faa12d4251e9d44ae7a88f06994f32dc8c49191194e38a48954d3794821e0469b4f9d96623b4c7ce94c4a72b2eec6a49395221212342f6900f29fd34de69b928a9e873d0c620cc411a0631049ed8b59265e49f4760935d1e0e36ac79888b51e1240047848c411cae4f6c5ac932f24fa3b049ae8f071b5652dc7148f31116a4c6464c912d1d32298c8f38c03220940068008e9914c6441460190d6a84b50947ec510598824f6c5ac932f24fa3b049ae8f071b5652dc65a8e291e6222d488291031d563a6ca604f099882395c9ed8b59265e49f4760935d1e0e36aca5b9319034e0e9c76c8f092b2a30ec9b595152532115caa58f92a6bb310498c93db26ba41349ed882b1882340498c8e571c5232c4935938b1db94d76a85935ca09b4f6c4158c411a024c6472b82071db256548268bf726ba38a49054bf798824c64a8593daa65f31049978bf7040e486476c93de97ef4cbc9ed8c411a024c645fb532f98824c6472b927d1d824f6c5ac932f1e0e2efc9ae900b08ae4fbc9968fad1e564ebca3f8d03216640240068b892b0236fc6ed8e9904b63e3ca658ffd2761532e62093ef265e4cb498c8d0328fe42cc3eb92992a4e0c0c96f8e6d29fd402e7b2927d1d823c1c5df935d1c52402c62093db16b2532cac094e71e6a3e4c60f9583187239c465a8abb208e3924a605583a482560a7fec0111ff9532e9ed927d1d823c1c5df935d18824c645ac94cb1b123e4a5dfd3db16b22efc62093191cae32fc2c294b728ce40646c483f72af64f6c5ac8c41197e52dc6c4901926324cbc9f7932d275e528c68190b319a2402400687d7171215a4ac08dbf1f1e096c671557b88ae3d94abd8f932b0238ac0c8912d129a069c7c491d31d9e4e14823896b277142467c7958097ef32cc3b38edca4331f746208b4301464862724cb43188140269ed8191188251fc48090b320124002671cc411cae4fbc997932d28fe376ca4d935d19c6151c89692991c922fda620d32f18823d9422b8fad212254d49f7932d27b62eeca0a959710564f42acbd32f18823d9422b8fad2b2e4e4c8489535278a42f47b2845717764f6c5ac8c75253242d46c48f8ea17b2e749d7927d1d8242f4a8c8f331e0e4d4c81595c8a7a34f4494853c598823d9422b9597275e49f476093c51e0e4f449ed882b18823d9422b932f1f5a4244a9a93ef1a724cb2848cc411eca115c99793932b2e4ebc9f793db16b23244aa593a31f1e424475090b4a12331049ed8b591eca115cacb93af2a963e3c715932f1f5a4fbc6488b9d068629b45e3927d1d8242448258e990f5636845968e4718823d9422b9597275e1eac6d08e9927b62d64aa58f8f1c564cbc9c993ef19224e8c73695271f5a4ec493e8ec11cb6545c72d8e0518823d9422b9597275e4cbc7d693ef19222e7453690bd2a323ccc96190bf1e79545e7838711010e545c29d81391eb23dfc84492bf26b9391e7238c4127b62d647b284572b2e4ebcaa58f8f1c564cbc9f78c9127464e4c0d38ecf20ad391e8968e471cf63c1ca0491a123ce3cc460192d0a16b38ac7368711277242d417889eb033e57c282bce6d0e22021c89a5597a17a5464799932f18823d9422b8fad24fa3b04acb8f0720ae381472d8e5f2a6a42fc99b5057a0ae31047b2845727de4cbc9968fad24fa3b04acb8f07294642f4a8c8f3327b62d64615918f18823d9422b93ef265e4cb4a518ff927b5463e8c794eb20564cfc798958d2a6a2eec699518f9eca115c99793931a8a49f47608f0727b62d645e38fad27de4cb485f918f1b1238547438f8f1fde54d2615cc411eca115c9ed8c2d185640aca758ff9a8ea57e282bcc411eca115c9f7932f265a3eb493e8ec12b2e3c1ca5190bd27b63a8482b95351ff257e4aa38c2d217a546479993db16b24cbc6208f6508ae3eb45e89547267e50d479855f999fe3c4479683451c653fe685e932f18823d9422b8fad1c0a396c7fc9546a66f53ac8158ff9985a3fe499b90af1801519e6f191a0a0af4cbc6208f6508ae3a849f7932d294634ce1a98e5f27de4cbc9c98d451cd2458c8be8d330fca497c246838d1bb6286489489fb26b9565e61c93db18823d9422b882b248e565c9ed8e3120ad565eacb935caa334cbc6208f6508ae3eb493e8ec127b62d642f195191e0e519c9238e312bf231047b2845724fa3b04a8c8f0728ce491c9ed932f16b24fbc99694152bca056c7c78de7176957e6a9a90e5275e57e46098f6508ae4cbc7d693db16b2178ca33953521ca4ebc923933927de4cb474c825b1f1e379c7fe8dbd2746)))) (q (q (q (ReplayFast.packedGroup 6 0x4ee4a7f4ff19f1e2a5c30b85531fe242ec640910121d62f4c1488c8902164a8c7498c17182a17ac7cf8bbd17cd4eb69c98c3718022eec8bf8fe71fb21a3c7b594231f1e4eb4a7f8c3718023f9c7ec868f1ed64e4ca118f8f1cd631cc94c8bbb26724a146c053ada75e388492393ad27721f929d6ce6b17954a163278087201d4e4e61b8c551fce53747f1939b263a4ebca198c7325324e4c8b18d81980239a45dd917f267231646c08d7b06a640fc3f2925f275a4a128b1cfe718024e4c62a94dd1fc64e6c98e93af13f23d9c8b15433a75e30dc60093a31cce3eb45ce8bbb22fe4ce47f394dd1fc64e6c9c9891928661444ab4880b0bda307c1a99129221239ec70290ae98033eb47f394dd1fc64e6c9908c01264240c47f394dd1fc64e6c7098d8f22fe3eb47ec868f1ed63d949ad8f8f18b64ebc8258c73280a33c4a068e9b1d32008c6d08249123245944058ecf2989412e7d6932118b64ebc6c78fe71fb21a3c7b594dd1fc64e6c709935b1f1e39c4215917f26722e749d18343137e412c9678e991f6e38ac9994c01837a300262dd3ef1922316a8bfcfad18aa4fbc755941529464c849d78c9118b72e7470dc3431c3530de7438bc70bc630dc62d917f213252ac9f1932126064eba84cce8729ba2f1c2f18c3718b642647aa92471fce3f643478d4917c22f6c7b5931722fe3a1ca6e8bc70bc630dc62d9247182e3f9c7ec868f186230d47f1939b1ed6384c7e592c126064aac7c793af1cf639c4715891922694c5e9908e69262e45f40438cf51f1d44d6306825b226a3e2c894517f9d563a1ca6e8bc70bc630dc62d92471fce3f643478d491fc64e6c7b58f6522fe36248788de91f1e3a64738808721c639c4750842b27724c843f28bcaa1c7438c0c1868b1b4236548be93210a464ebc999843b1d9e202c9da517d9776397c8be4e879fce53747f1939b25fa3fec7aa54dda9fe3f9c7ec868f1ed630f4a6e93211d0e3a4425493af266251d46a291c5068a3fa4a35939b1c263af49ca8f8e9d0f5374990842b1fce3f643478f6b28ea33fc7438d0729c633249eb90f721e60d1449385e327553a1ea6e9321187a51d47f38fd90d1e3dac9cd8e131d7a3e3c743842b0e32148c87b8c5120953a1e9d79331272951ae541946aa6632924562940ca72b33fcaa0cd451ce2021caa08e32a9bb3f9ca6e939b1cd2397461e8fd90d1e3dac67f94ab1a8a4e5474c8353275e12a49988c5521e23a1c54b8fef1f1d43c68798c4721e13f9e6208fe71e9e49fc8bd8b592bc22f64a5c892720923a646b08f432092573c74c8fe71e9e49fc8bd8b592bc22f64a5c92fd124e3fe4a7f8e6918aa53745b78cff282a318479692b51ff20d4c82452b5a75e12a48788a971df63e3c8c08d9f2bb135867b9864121ed41266208fe71e9e4bf47fc94ff1cd231548248ff929fe39a47a78fe725fa49fc8bd8b592bc22f64a5c8c551ac21f0c3208e05256a307c8c150499ee6397467f9183a82a4e52ae7c15b1ff13f9ea7f8c411fce3fe4ae78f7319fe51d472f8bc717423d3c93f917b187a39a4a558c61272a3cb49af928b126a0d4c8c19181275e412481c4fe7a0b23102ae7cf430bc65374ae78bb5248e37e47fd86411cd23ca47f392b72562307ca5583c91d323c5c72993949ff331049908ff918823d3c6768bdf17ca315470c93af1742363c93f917b077e528c8c1903923a23cd461390589ff33dcc85c9058a3a346046c891d097bf33b470c93af17be3154a518e5b1ff12f7e72d93e31ff138662f1932108561c6425490f299db3104990842b1e9e49fc8bd93ef16b24bf4af08fad17b252e46768f731c323d3c97e8c55294649fc8bd8b592bc22f64a5c93391b1e0efc67f8bdf2786460444690b1068a3cb477d4bdfa0b2310270cd3af0e3232445ce83431c312f665ec8bdf2a9943de87b850521e94cb60e692b4a6b7387c28f8eaea98b38ac9994ef39a0e4bccafa8195087e3bca69ad28b1a6a4a3a8c8cc8b191a4642a2fd17b28be115c7b291caa8bf517ca628be926b645ec5ed93ef265a49fc7a7939b28fe40740068f1d1f862d646818de31e9e3f643478fa71c6540765ed901d25324fbc9968be926b65314a2f917b24fe3d3c9cd947f1a062ea280ecbdb17d24d6ca62945f22f649fc7a7939b1fb21a3c80e932111fa4fbc996947f253633a4681952711fa51fc9d992df213a00347d88f1d27ca28247d28bc8a7cb3ccc7868fe299d31f5ca358d08a53745ec93f945f1e9e4e6c5ed8be926b653147ec868f27de4cb4681952711fa51fc94d93b325be4274674917b24fe517c7a7939b17b62fa49ad94c527de4cb468188fd28fe42745c48dbf0fae2fa49ad94c528be45ec93f8f4f273623f49f293b299d300347998fb11fc651d478852df9c7e144496f529b91fa1f5c405929b19d2526a80ec8fd27de4cb4a3f8e5929ba3ccc91d8557203a4a647338f6f1a5655942f6501d9cb240745c48fe91ece44245f18e692331517e8bd945f1eca115c93f8f4f1fb21a3ca628be926b64cbc94c854713f653247998a1f12022e942c293e5032225347a38f89071a3e9482854c9a3062d645d2cbe926b653144fd8fc328be3d9422b8bdb265e4a648bd927f27de4cb4a518ba51eea53c4990532fa8be3d9422b93ef17b64cb4a628be926b64cbca2f8f6508ae4fbc5ed932d298a) (ReplayFast.packedGroup 6 0x5c40c887511fda53fa60dcc4124fe45ec5ee93af29c64e5c61b8be518aa3eb498e8c1b26a62f9462a931d1f5a49fc8bd8bdd17760a4457c9409283a397c7008df9230252cc9568d050ece2e749d18c8929123a6487f5353a07236349e08b9d29664d4c7108dfb2302491ca0d8d05253b3f6ca9e53c198824e5c9e0917898372f9462a931d1f5a30946e590390522306a736c5171cd951d67cd91909cdb122c81c5397a72e39b467f947529c64a7471989f91ece39741a991c49cdb39b46a28c3d29fd39b67a18e6d1dfe30dc8778f3320564c847098c250d1e3f647a78be518aa40eca788bfb20714e5e6208c3721de3ccc3478fd920b143be877939719fe427a94ecf4318824ebc7368eff186e51d494e8cff19ba33fca3a94e3186e3f643478f33180a0d147968ed299bb3d3c82c939719ba3d0c93f917b17ba33fc61b92f919aa33fca718c05239a0d1266acf330d1e3c5c7278f111b3e460266ed02b1da63cca9cbccff1a92538c796834521624e5ca7f529d9df633f4a718f2d068a51d464751c5a21239a4a7f4dc399661d9c9148dc2a4a74ecc3eb92529b8352846578dc123b139b67368c3d29fd39b667d94e31a0e38bc9238d4d1cda003478e93fd032a4712736ccfb248e538c6838e6d29c6395467d929d213a33747178cd5248e3534690940d14b2360c1df921e9cdb39b46a68e2f077e318489292290c9e3b6a90fd169068a3c74796921f231a527a66ad2471a9a538c6838cc1196a48a49fe8345001a4a7484e8cd519a64b2ca068a591b064b1c8cb8d2f22d145c66188c351bce00448b850df8c8a437a965ce6d259535169238d4523d20efc92351e999fe47a47968f0c9a8b491c1df8cff248e351461b95791e5a4d7c9908f5b19fe2d64a71954b147a4ebc7928e329eb73e3cac081711eb54e5e1a28d45077e538c9cb891918c247a460293af1cd24c8466394af2745350e6a283bf1c621f9c7968345238a4b6c63081951c86476aabccb59248e3514a718345238a0efc61b891923d2301424693af2b0255e46a152799dfe3d0a5d0cbd71eca115c61b953d17412f5e5d08f6b0d1d2e865ee8fd91e9d2f765ee8ba117ae5532a2fd45f24f1374ea2f8dd297b32f643478eb11eca115c61b8f3297b32f647ec8f4e9d6332547584bd9973e2f62a71ceab29c64f8c9d794a3186a30c45ed94ab187a57ca5edd32117b6528c9f193af29c63aac61b8dc51fb24e6c3478e1325863ccc7d28f752b6630949558e7b273e34240b88e4f20252f6e6638bdb187a53fa5edd24717b63e3c70f89cf21fa37e47574bdb9e8631046a28fa517c22f6c7b595d90d1e384c9618fd902e21c0c7a78be51ade3c1c68286971966413c74a8f73184a3e5c95580151b75413e7098c29047a413c6299110998f30c461a8c372b023ccc7c7868f139e343c7ec8f4f25f9404e5989012a73f30dc7ec868f1e660bd45f28d6f1c563c1c9cf8a03198d3dd67ba8c371b8a3f643478f331f4a3dac9f193af1d56538c9cd92c3294635bc7838d05196653fc6a48e311ce247a4aa78e632451553eaa78c4d1a9225ac381900f0c9e05c483c80df1eca115c61e93ef1d5650345628d75117e4ebc86293211a0a33fc648901727462f6c5f09039260a3fd47838a631865371662090591882528c7a78d6f17ca37149f190d51e0e42e47b98a3d1ba251d47178d0529462f9473195270ece32cc85293fd194214bc78d918d29521f9a6e8cdd11aea51d468293ef1a921d9c65990c5287e0d147788f2d19423c6aa51cc411f5a4fbc62a941526424f8c9d78c91173a473ca718eab186e528c7c68e13258649bc82c8fd90d1e3dac7998fa502e254c46208c5527de505499093e3275e32448e78f8d24de41647ec868f1d564b0ca718fad173a528c9d18c371e6605c47d28c6caa6354c461493c128962fec73d82910c5a321c81c8dcf2412418c7288e4a9f1b3154a0a932127de4f8c9d78c91274653fc7a18c4129c64e6c82c90b91ee633fc61b8eff20563ccc7d2930f0fce3b4a636cc371e6649fc8bd95271cc638bc67f94ff261e31b438187e724523e3465995e0a9473d3c7ba942727355786af09180a7c74f8ca518c54986f30dc25493af1d0e4f8c8bf4e879d0e30dc25493af055a53747f38bbb2642363c6008e711a622f845ed8d090c1a2f946b78e2b20c636446cc8f069fcf3a1c7f38fd90d1e3dac61b822f1b2a12a49d78e9122d635243278e872862363a8b5d16b110653fc61e8d451ce2021c306942d281936669078d98a86339c4a184e879fce3f643478f6b1f1e3a1c85d8c6522ee31d494c91291fce39ec61b84a9275e0ab4a6e8fe327364f047aa8d90a25330048bf8c3709524ebc748851106a644a285dcfe71fb21a3c7b58f8f1d0e31547a690bb18022eec8bf9339186e08bc6ca84a9275e3adc8b1888318b142ee6208fe71fb21a3c7b58f8f1d0e30045dd917f26723eb461b84a9275e3a44a6e8fe32736508c9d190bb173a46f473d8f1d278242c48bc8c1f27b542ee7f38fd90d1e3dac7c79423186e12a49d78e9122fe30049d191770a220d4c8944e87986e141461a8c311d0e42ec5e38de72a8945de6008ea927464ce461b84a9275e202c2889176986f3f9ca6e8fe327363f643478f6b186e3eb49c993ad173a50cc7f88c3718024eb49d18e67177645fc99c87112596)) (q (ReplayFast.packedGroup 6 0x3dac3478fd91e9e4634a47955b1f6249dc6868f169e673ccc8c88c232b0146461118b591ed61a3c8c88edb270e16145f58e5d1ed61a3c7ec8f4f23be28f472e8b591a3239a49468d4d1cd22f1c89294311d763e4c6f38ffd09a633d474c91ad221239eca91528d8fce17b49469109179606d474c8f9322163ff48e751df987e477c3f3907aa32346447a8925f1e0e2f2ca738f929db7397467f8d491e223b6c7968e43068a31849d091689847275472e8c231e5a0d146024c2399fe3c42799cf6b0d1e3f647b94ca79876374c7b5868f1fb23d3c6538f33176a4e3c7508c230e6e560472b8eed02e2340c6a49253230242c41a28fe9228a39ec8594c23994e3dac3478c23176a4e3c75095351e8219046a68d032b02395c7d58171281e42c4a2892609ddb32cc7764c239876374c7998bb5194e308c6808cad1d424f7c0068f1d191d308e6e98bb5194e308c7998ca7176a4e3c7458e7f1ed61a3c7ec94691a06374c7a79181228a39ec5da92011d4242cc0068f1d27d9308eac08641184532b66808c23195a5602a34ce5928d24ecc32886bb0fae4a525dacf6b0d1e3f6482c4c2398462ed49968eb0995b39649ef82c5070e1d440068b891b7e32b2653cc3b1ba63dac3478ca71fb23d3c7998d631faa374c7b5868f1fb235746c58d9b2b023e7461e93ba9f3b54d47a0802b23c53f568c08d5d1b1633ec7178d0727923f52653cf331ac630ec1118dd31ed61a3c72c8cfb24a63d446538e5919f6494c7ce4ca7ab02329c7838efb1d8a4f7a8e8cbd723a1472e7b291caa84b3d94a129368a3032f5c8c05469a8d231028dacf65236949869308f42a7db30dc9f64ba79eca2e9aaeccf652bb23d0aa9ccf652a713e4e61b8f92a1072f5c8414f6b9eca3daa7b9cf73188156067b295809d633ac45eb94b89e2f3c5c7a15059a0b231027eacfd51b85329e7b28f6b0d1e3f646cdcc4117ae3ac47a79059184e4f0ca5c95a9a0323cd481c514598822f5c7589059184e3d3c5e18dd3228a56a46cd4d639eca31047b5868f1fb23dca6aecd5d1ac6503a7cec9d51c5e39646838ed30ea22cc43f38fb11f363e744a6800d194e344c6578d3d1a9a353ca7f8d4d1a7a2cc472d91df038234daa7fc7e71da627549a393bb1d7652bc6c54f339e6653fc7b28c3b1d421904ac081711f91306e7b28c411ed61a3c60d53879e9a358c9c38eb6979739ac5e554ff9e663a84a7f8cfb1caa3c447d88c3b176d3cce7b28c411ed61a3c60d938f1e652ed65da8df9254d306e7ec90589e673ccca7f4bb7801a463472a8cfb176d3cce61d8c392a27395467d8d071db654d47a08d1b2a253b6e7178d4904463c443f38f2d25b6476c1a28edaa9ff3d946208f6b0d1e3f647b953979caa544a5ebcf6517ad3ac67588f659eca30de22b8c41186e4e5ca7f8f330d1e3f6460d8f72a9ff3e94a7f4c1b9882306c99090b920b13e966208fa502e2352460d94e326424ebc6208c3d02e2352460d94e326424e5c7028e131c1a38547b9939b1b9e340c7d58eef29094ebe9d790b9047a3ca495b8c1f0f86365c1a2864f275650c46c48f8f1ed61a3c7ec9058a75f310438193af1f4a05c46a494e3272e3dcc7aa8fd90d1e3dac6828c41272e3dcc7aa8703275e3e940b88c1b26420d1432789f9261e3e54828911b17ca4e8c68f8c41275e3e940b8870313f23e548288d490c9e403c7218e3f272e3dcc7ec868f1ed650c47c783451fd23d5493f917b17ba38c4a718d03174642748bc8dc31cf636248c0945d28ca553268fd39b004e0e1c68f4d05a1625214682939b22f23abc5ac905106b248ec60d93211c3e45c462a8fad24de40eca1193b09d5f49fc8bd8bdd18364c845f2918118aa40ec92153af98823e940b88d491836538c990939729fe24049d78eaf1c2638547b9939b1a063eaca42935722f239c462090b9295e3dcc7aa93a31fb24bf4347954b28f53abe6208901275e53fc74c8fa502e2352460d94e326424e5c75794ff0e063e940b88d491836538c990823d21f6381c807864f2162307ca4550fb98364c8411e8e9921f6314c95b4eaf9ee63d547ec868f1ed63abc62093971ee63f643478f6b18364c8470f8a031f1d3abe757852316d63fb49cd8c3518624bf4a428d0f0c9e48eea188f8e9fdb3eb460d932127462e747d581bd27353bfe439909c983753fc7a18c3718363bfc7f6902b1e66538c91d93a70bda4c2c7a18c1b1fda30dc77f902b0ea23cca7f6cfed248e3484a718bbb25253fb661e94fe983731049cb8c3718363fb49f7855721222f645d08f330d1e3f647a78f7324fe45ec7f253ef9e863fb461293ef183624645dd8d4929c630dca7f8e69237a31046a49397186e4de4799868f1fb23dcc7078f28a37b19bc3f291bd238a40fc8cd8e531afa35ec8978c591cf6193c93b93a72a7a3c5a7f2cfe51b1252e27f6cffb1fd942463fd855721213fb6620939722f1306e60d93971eaa383c6148f2898374ebc5dd94e318363fb498e8c551ade20acaa492909adf4ebc7f6931d18aa35bc3f68f07185a439a7f6cc1b275e2eeca718fed18824ebca719397186e2f846e58d8d1f5a4f045ce94b31c4237ec92392ab2836307c94e4fed9fda3f6c73d859105224c148318d469fb73104a719397186e4aaca0d8c1f0d1e3ccc7ed94fe9fdb310461b93971c1e3dcc7ec868f1e66) (ReplayFast.packedGroup 6 0xbd432c8e6b1d992e9ea008ba72a6530fea008cc3198230fc7b5927927765604aec94011cc232d461f8c3920de38bc67d95131caa4e1c9cb91991a9248a2837cf6b0d1e3f647b95279a4f2358c8379189248a40ac60494011cc232d467d8cf9232a34f48cc4e55a802395467d8e2f16b2178c61c94a90fce1f5cab883bf1e8243949a48eff28254eeea008e611ed61a3c61f8fd92bb23dcc67d8e2f196a4eec9c38d4d2332352491453bba802398465a8e2f19f64eec7b087e70c4255c29ddd39727753536a008e61196a38bc67d8d4d005655c43f392db23b5544e61d951297d32fa4a004cc199825002730ce612801330e6619401976a500485c8c3923c63a147a78bb49d0b3dac3478fd91ee53d3e7b5868f1fb23d3c7428cb317f63aaca009427004e40348e385232826374c73a93c923a12feea009427184a384c7b5868f17f63f647a7903929e24874806940899673a14a00942719664e747558027238e40345ce8f4127923c929cec28d19fa3094a008e131ed61a3c9ce92ab1e2e39ec72781b51d924a3c29794749d0b5004a138dd31d0a56049ad8f5124863aac2918027238e4034a098cff27863ac4a738b9d27923e4caa08f40a6b73a14ac09401184a384c7b5868f26b65004a138eab0a46009c8e3900d28264f2472d95f8a6b74e749558e7b1e2e4d6c0da8a3d1f2638acabb894d1f62367a742ce851ed61a3c6029401284e30947098ea91ed61a3c5ac858d2ab64e749558e7b1e2e393c67f81710c42574c809918d24de3e4c9a2954b282530167a892431d5618847ec8c04a48750047b5868f24863f647a7555b9d56009c5ce955b1e81478e61c91e2a6932d0c9a49412a38f471c7a651e3976a3dac8f195d916b250047b5868f1fb23dcc6838ffb19f6575469f8d3d02e218848628ef92ae1575672a8cfb2baa466a7fdd5810bc63fec68d93871e8243945a194129a0f395467d8e2f1ed61a3c7ec8f4f1a0e2edc7d88f1d2ae234d45db8fb119f655c47508f891c5e341ca008f6b0d1e329c2c6802b2a36547469e8f4119523c5c9fe8c77032a2cd4a904d35ab0234d45ac85e31caa33ec5e39019184e3cd48d08db31f2237a451e86510b0a53e48594d35947a34d498481b5194a32849798d3f1a7a45bc9fe52f3a5e6341ca008ea924ae353469795f5196610fca478cd10ca242cc3e792cd233a1f5c5c483dd12a23bcc96e8dbf242e54ac88351e3a4f2358c81591e31d5650045d68f412b52411c72a8cfb0efa4d2431084e925163cb47c083451a7e34f48625047ab022d0c82394af1c362e72ad4cbad1e82374c7b5868f1fb23d3c8f18d071caa33ec71794011d523d44ad49581269218845988ed31f021f9c7d88f2d1a7a4ecc4a68cae975b478c6838e5519f62eb45c881a71db20b1449a8cab181232cc67c4ed99ba63dac3478fd91e9e3d4476c802b1ed61a3c7ec8f4f23c633ec7a8912b1a9a2d0c645927114c63cdc76990390fce20bca2e94309db356a4ac04bad9a362eb2a18d4311f25478e6e98f6b0d1e3f647a791e32b0256a47a88e5519f64f7c1628935001a2e2476c90451b7e32aaad4d3c3184e56a475851e38c42478a657ccaf1b82475c6b68cb714064b22645cd1b26923e02aadc58d2ab53fee9cb8ffaa3370674051919aa2df06548b74ffb9e824d247c04ca79caa57545db5401a8023dac65392791ff640aaa00cca72802322c6b18e6d1ed649e48158eab1b163dac3478fd91e9e49e48158bb51cba33f4755893526a23b8c05790649b17362c6ae9409176939b66e98f6b194e322c93c902b28023aac7a88f6b0d1e3f647a78bb51cda500c99f903904265072a04cf6b0d1e3f647a78cfd273a3c5c727893526a23b8c9e4928aa6a3309473d86d725564aa4a018df9025a40e49a894091c753b8e7d88ee31f36253400a8caa991750047558ca71ed61a3c6458c8d187a3f64aec941519fa0a3482c939d1e2e393c0da928f0fce3b8c8ec80150a5e3bc2a0acca7282a57647b5868f1fb240a4a9a8b591d564164612939d1e2e396c0da87771b3e0fa48018d73281e3adc524812d24e24aa49028591284a3c1a6b9cd731af245026cfccff29dd50566468c8b1d563dac3478e5d2bb23f64a0a8cfd051a41649ce8f17036a4a3c3f38ee323b200542978ef0a82b57645ac9415128a504c90294251b3e3c1a61ecf6b0d1e3f647b954019ac6500461e8d8b1aba4f246b18cfd1df63cb41a28c8e9df73bec6b14cab99564c948c44c3d844633f464783451e5a3beaa09d413187a4d1aa00cd632802362c6ae93c91ed61a3c7ec8ca71e66358c6028bb4a8033ccc6b1940117693d466e98f6b0d1e3c1c7a88fa9216d50066e98f6b194e49e4815868f28022754ac091811fb23d3aa00cf6b0d1e3f64602512b9ba63dac3478bc7178650048954c059ba63dac93c902b1e9e4604ac08cff180a0d147968ed2a67f2f0c6128cbd20724cfc24590df1d6146068c082ad27862f0c65e8eb1267e40e2799cf331ed61a3c6a18d0d19fa39748ac82231e2134367b5868f1fb23dca6a1cd8b1fb235747b98d43187a4eea6a1d5351e820efc792c28d19fa3c946475159851a33f46598c8d19161f9c77191d9002a14bc12891589e673dac3478f331b163f646ae8f731a8630f49dd4d439cb635746c595351e8233fc9e48d431e21556e7928c04a31b))) (q (q (ReplayFast.packedGroup 3 0x3ffa8daccc1236a420c34793cb22f53eeea008e291f7530fea008c3f2bb24e94a508ba7001a2e443a58e29196a4af42428bb51d3634049ef934b2b2a30ec1c3940f2426560274dce9b239645ea74dccc328023304aec93a51c522e9c3a58cb5257a22bc74d8dcd1cf236e461f92fb178654e4a0095d9274a2e9c3a58dcd1b123e4aa9cd5391d6207349e1936f205a4a946fd8df914c62e14a5e55d9987e5764aa98e5916b2500461c8c1b1b124e3c85c8f931d4239bca9a8e2d15760bd47a093b929e5554eac09553183539665ac94011cb2306c6c4938f1f263b347508e6a98773aa461d4ecda17230ea735cabb1c5a) (ReplayFast.packedGroup 2 0x46d4a2f8bc30a2e56d409f8cbd2b024aa4aeb931f1bf637e47098b85042618847558bcb29793dae7b5868f1cb63f647b94e5ba80230fc51e8e5b1c523dac3478fd920b238bc67f94a9034e1f9ca7781b5194a3c5c6d28e7b24ed2fa65f48f6b1ffe40e2a2fccc3187e36e48da82ad178632f4a2f91811ed6)) (q (ReplayFast.packedGroup 1 0x50047b594a11722358c9d28cb51c52330467e8347126a4d2c95e4cc1a80233046618c3f1ed649145da8be9206a3eec6b189db17c230949d287e51b72) (ReplayFast.packedGroup 0 0x70794011e5250046148c3e9c1f50047078c3ea803)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2000000002000040040040200000000000480000020040400000400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000002000040040040200000000000480000020040400000400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
    exact Bool.eq_false_iff.mpr (fun a => (j6.mp) (eq.mp a))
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
  have b38 : plus l z d 38 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 38 = true ↔ _s 37 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j5.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun a => (j10.mp) (eq.mp a))
  have b76 : plus l z d 76 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 76 = true ↔ _s 11 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 11 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j12.mpr trivial)
  have b81 : plus l z d 81 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 81 = true ↔ _s 16 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 16 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j9.mp) (eq.mp a))
  have b87 : plus l z d 87 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 87 = true ↔ _s 22 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j2.mp) (eq.mp a))
  have b93 : plus l z d 93 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 93 = true ↔ _s 28 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j3.mp) (eq.mp a))
  have b102 : plus l z d 102 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 102 = true ↔ _s 37 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j8.mpr trivial)
  have b120 : plus l z d 120 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 120 = true ↔ _s 55 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 55 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j11.mpr trivial)
  exact peel_all [8,34,58,66,77,103,106,153,162,174,186,205,241] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b29,b33,b38,b51,b53,b76,b81,b87,b93,b102,b120]) rfl
