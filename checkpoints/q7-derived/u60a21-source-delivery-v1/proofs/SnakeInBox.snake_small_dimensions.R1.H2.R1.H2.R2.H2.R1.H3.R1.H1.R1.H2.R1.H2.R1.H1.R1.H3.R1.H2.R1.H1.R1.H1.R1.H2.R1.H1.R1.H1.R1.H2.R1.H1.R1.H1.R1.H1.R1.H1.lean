import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 1134023806189564056888371396682)) (leaf 4538783)) (.fork (.fork (leaf 66526426882073) (leaf 35736342732825)) (leaf 125909315919971))) (.fork (.fork (.fork (leaf 601) (leaf 65427989127267)) (leaf 136904298930377)) (.fork (leaf 4325729) (leaf 100615582834823)))) (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 72019286777859)) (leaf 57645927)) (.fork (.fork (leaf 461496689413) (leaf 140200551833759)) (leaf 990414902064898750246649135120))) (.fork (.fork (.fork (leaf 4407727) (leaf 53221707)) (leaf 131407143362735)) (.fork (leaf 70927023611969) (leaf 136904298930389))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 679)) (leaf 1064700371365736244199323451438)) (.fork (.fork (leaf 4374801) (leaf 53332555702301)) (leaf 56351433))) (.fork (.fork (.fork (leaf 4325665) (leaf 1084509830141125496230477217846)) (leaf 39035280089091)) (.fork (leaf 129207986053219) (leaf 871577492225609515379708264480)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 16084238292916330507)) (leaf 4309253)) (.fork (.fork (leaf 464852542219) (leaf 4456849)) (leaf 96217938927759))) (.fork (.fork (.fork (leaf 112707257344075) (leaf 123708011454617)) (leaf 70926889394241)) (.fork (leaf 4473315) (leaf 120406925860891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 116008879808643)) (leaf 72019286728707)) (.fork (.fork (leaf 55614063) (leaf 140204310323383)) (leaf 24740957888517))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 136904835670185)) (leaf 4522491)) (.fork (leaf 31339638497305) (leaf 140200551833775)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 138004750229731)) (leaf 98)) (.fork (.fork (leaf 647) (leaf 657)) (leaf 5021748))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 58219437)) (leaf 1153833264669796396540917596242)) (.fork (leaf 56908557) (leaf 4440469))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 53614971)) (leaf 58186665)) (.fork (.fork (leaf 4473237) (leaf 141304224768237)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 4489723) (leaf 46574649350)) (leaf 58383297)) (.fork (leaf 4506031) (leaf 55530236715013)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 88521223397525)) (leaf 4587989)) (.fork (leaf 117111747322053) (leaf 4555265))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 1049843277800703140339202981928)) (leaf 455590388467)) (.fork (leaf 123710025212113) (leaf 55810695))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(monoC true 5 5 (by decide))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 58384719)) (leaf 86322065793051)) (.fork (.fork (leaf 44535523156041) (leaf 812149115899509319876720754696)) (leaf 72018749874179))) (.fork (.fork (.fork (leaf 4276485) (leaf 52642485)) (leaf 46843117578)) (.fork (leaf 4489725) (leaf 4555183)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 53385567)) (leaf 464718308107)) (.fork (.fork (leaf 100617059377319) (leaf 7129)) (leaf 18144022437911))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 4424089)) (leaf 990414901474535384244131266576)) (.fork (leaf 4211023) (leaf 792339658304644129070137147424))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522399) (leaf 4465183)) (leaf 139100905971885)) (.fork (.fork (leaf 72022507954179) (leaf 29139004465157)) (leaf 141304358985919))) (.fork (.fork (.fork (leaf 56679153) (leaf 1267728283084220674327277469824)) (leaf 140200686117039)) (.fork (leaf 52212482138) (leaf 134702322573365)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 1030033819615609698665949691936)) (leaf 87420906365063)) (.fork (leaf 1247920940039705221736103870584) (leaf 55777923))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 56875785)) (leaf 54122937)) (.fork (leaf 57039645) (leaf 125906229502117))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 22 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(monoC true 8 3 (by decide))⟩,⟨(monoC true 24 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 4538781)) (leaf 4522421)) (.fork (.fork (leaf 67626206978075) (leaf 643)) (leaf 57269049))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 76424849481731)) (leaf 454248047345)) (.fork (leaf 99509359501333) (leaf 478410187567)))) (.fork (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 53331750363153)) (leaf 134702322458677)) (.fork (.fork (leaf 57662313) (leaf 138003542139035)) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 136904835915945)) (leaf 123709890928845)) (.fork (leaf 4424105) (leaf 53328528777233))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 56695539)) (leaf 4456887)) (.fork (.fork (leaf 21441483431939) (leaf 4292941)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 114912724066501)) (leaf 53942691)) (.fork (leaf 56482521) (leaf 437737251523)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 1049828770395719859609753681960)) (leaf 140202833862815)) (.fork (leaf 112707257344069) (leaf 4358465))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 65427854876743)) (leaf 106114751766697)) (.fork (leaf 455456154355) (leaf 123708011454621))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(monoC true 21 4 (by decide)),(incC true 4 8 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 114909770817673)) (leaf 123709622493385)) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 1064700371882249584611597336622)) (leaf 54680061))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 55237185)) (leaf 120407194820635)) (.fork (leaf 136905775308983) (leaf 713101823203226734181224775696)))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 135805324288227)) (leaf 4497955)) (.fork (.fork (leaf 113811198697607) (leaf 54499815)) (leaf 172))) (.fork (.fork (.fork (leaf 4588009) (leaf 105014032031887)) (leaf 1109271653573455062324326301760)) (.fork (leaf 655) (leaf 139104127590573))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 136905775440055)) (leaf 4538839)) (.fork (.fork (leaf 4489697) (leaf 18144022454287)) (leaf 54335955))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 438945358537)) (leaf 4342043)) (.fork (leaf 58384693) (leaf 442032743119)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 43891023967)) (leaf 1208304440598833875861399470184)) (.fork (.fork (leaf 127008828317795) (leaf 4473257)) (leaf 4235779))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 4563499)) (leaf 136901614280857)) (.fork (leaf 593) (leaf 56335047))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 8, 32, 48, 80] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(incC true 7 14 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119307817394327) (leaf 4407687)) (leaf 56631493189671)) (.fork (.fork (leaf 53565813) (leaf 4555261)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 4506029) (leaf 443375084243)) (leaf 51944013910)) (.fork (leaf 69827109511271) (leaf 54483429)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 124801482776643)) (leaf 44535388905541)) (.fork (.fork (leaf 4587981) (leaf 1030033818471898054197563752480)) (leaf 18143888220177))) (.fork (.fork (.fork (leaf 55941783) (leaf 140204578889967)) (leaf 4571537)) (.fork (leaf 46734143692805) (leaf 41743278143))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 123709622395033)) (leaf 54494462076)) (.fork (.fork (leaf 623) (leaf 633)) (leaf 123705863905425))) (.fork (.fork (.fork (leaf 4588005) (leaf 141303956299993)) (leaf 4210959)) (.fork (leaf 18143888236565) (leaf 139105066262651)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 881482221023039860632889884708)) (leaf 43432789811215)) (.fork (leaf 53332689936415) (leaf 4473289))) (.fork (.fork (.fork (leaf 49796268086) (leaf 97318389293101)) (leaf 970605442699177659059233914888)) (.fork (leaf 4424149) (leaf 29140078338053))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 18 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 70926889607277)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 69827243728991) (leaf 106115557138605)) (leaf 4325655))) (.fork (.fork (.fork (leaf 460020114175) (leaf 57072417)) (leaf 114912724066449)) (.fork (leaf 53823291506) (leaf 138004481728683)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 1025081454921766890906921844766)) (leaf 137997233119347)) (.fork (.fork (leaf 4276505) (leaf 85218258296859)) (leaf 452771472107))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 4260159)) (leaf 250)) (.fork (leaf 583) (leaf 58384657))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 455858856691)) (leaf 54303183)) (.fork (.fork (leaf 4276503) (leaf 737863646672391243276268879882)) (leaf 4522391))) (.fork (.fork (.fork (leaf 54696447) (leaf 4211019)) (leaf 445254361817)) (.fork (leaf 121509793800269) (leaf 121506840682651)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 762606125262424593148619816980)) (leaf 58006419)) (.fork (leaf 140204578660475) (leaf 53746059))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 55040553)) (leaf 74225826193411)) (.fork (leaf 101715094462601) (leaf 4260121))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 1 (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 92] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 136905775325399)) (leaf 434515632827)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 53762445)) (leaf 35737416605713))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 53286355050)) (leaf 53330676293649)) (.fork (leaf 120406926319643) (leaf 4407751)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 48934106603545)) (leaf 52822711)) (.fork (.fork (leaf 99509896388629) (leaf 47832447000599)) (leaf 1208304440598833875863278518376))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 649)) (leaf 4424093)) (.fork (leaf 140204713140347) (leaf 12645390409731))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 127008962797667)) (leaf 29140078370853)) (.fork (.fork (leaf 4210971) (leaf 1129071441495734758279226654792)) (leaf 57731139264581))) (.fork (.fork (.fork (leaf 114912723574861) (leaf 42334217674757)) (leaf 861672762837928402911926845468)) (.fork (leaf 100617059360903) (leaf 4571551)))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 119311441764563)) (leaf 123705863954577)) (.fork (leaf 66526426865689) (leaf 58384695))) (.fork (.fork (.fork (leaf 4407791) (leaf 34638307581975)) (leaf 1129071441495734758279361364040)) (.fork (leaf 970605443289509498214958530568) (leaf 38521659407))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 11] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 4407707)) (leaf 106114751783085)) (.fork (.fork (leaf 56122029) (leaf 88521357615247)) (leaf 792339655980340863884071403552))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 4588003)) (leaf 4325661)) (.fork (leaf 443643552467) (leaf 110512261177481)))) (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 1158785629216065251710269030484)) (leaf 68725718556749)) (.fork (.fork (leaf 106115691372719) (leaf 1188490447982663666200514658400)) (leaf 4309291))) (.fork (.fork (.fork (leaf 4325659) (leaf 130306155323469)) (leaf 56892171)) (.fork (leaf 16079734143533146123) (leaf 1129071441200555326253214793800))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 54155709)) (leaf 141304358772929)) (.fork (.fork (leaf 7194383321030331514884) (leaf 99509896421429)) (leaf 106115691372703))) (.fork (.fork (.fork (leaf 470893077275) (leaf 140202833862863)) (leaf 141304224555201)) (.fork (leaf 123709085556881) (leaf 35738221977645)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 4260111)) (leaf 123710025179351)) (.fork (.fork (leaf 64328477483107) (leaf 841863304062557166928214392852)) (leaf 475322802985))) (.fork (.fork (.fork (leaf 4538779) (leaf 577)) (leaf 119309428007063)) (.fork (leaf 55204413) (leaf 4456937))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 19 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 92, 108] (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 134702322327605)) (leaf 138004481663099)) (.fork (.fork (leaf 31339772813353) (leaf 58039191)) (leaf 767577834835439091427274276886))) (.fork (.fork (.fork (leaf 4522401) (leaf 56154801)) (leaf 4358525)) (.fork (leaf 439213826761) (leaf 1188499817268455153417690808416)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 673482904471784551806394269704)) (leaf 124808194449539)) (.fork (.fork (leaf 53795217) (leaf 53975463)) (leaf 4473223))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 105015105904783)) (leaf 4596271)) (.fork (leaf 4424129) (leaf 24740957921293))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 123708011454623)) (leaf 105015105904807)) (.fork (.fork (leaf 42334217707533) (leaf 118207768879239)) (leaf 827006209390692394298373619726))) (.fork (.fork (.fork (leaf 51809779796) (leaf 4227369)) (leaf 85214231765019)) (.fork (leaf 123709622509721) (leaf 4424081)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 47830836387863)) (leaf 693292364427837485998026178568)) (.fork (leaf 99516339658901) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 4571585) (leaf 72018481422339)) (leaf 31339772813337)) (.fork (leaf 473846227747) (leaf 43354087511))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 5 (by decide)),(monoC true 7 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 140204578791547)) (leaf 4309265)) (.fork (.fork (leaf 4424109) (leaf 1010224360840251973481320742936)) (leaf 4309293))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 112705378295821)) (leaf 4588001)) (.fork (leaf 127007083520135) (leaf 80823165411331)))) (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 67627683438643)) (leaf 54876693)) (.fork (.fork (leaf 4334095) (leaf 53332287348761)) (leaf 130307497681093))) (.fork (.fork (.fork (leaf 4587983) (leaf 673482905652448238364382052364)) (leaf 4456953)) (.fork (leaf 473577759523) (leaf 4505999))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 118210990497927)) (leaf 5014110)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 125909316690019)) (leaf 15976151900248694787))) (.fork (.fork (.fork (leaf 4227393) (leaf 107212249784323)) (leaf 1188499817268446144018875940960)) (.fork (leaf 110511187435657) (leaf 134702322065461)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 99517816152117)) (leaf 1143928535060736335292688089166)) (.fork (leaf 58384725) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 4374827) (leaf 46734412161093)) (leaf 140204444672231)) (.fork (leaf 4432411) (leaf 96218744414351))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025212121) (leaf 4342021)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 107211712913411) (leaf 140202699514015)) (leaf 1064700371882249584611865968782))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 1257824460501553204927940493436)) (leaf 110512261111943)) (.fork (leaf 4432411) (leaf 140204578693311)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 127004935774343)) (leaf 139103322218701)) (.fork (.fork (leaf 68725718556701) (leaf 112705378295877)) (leaf 4456919))) (.fork (.fork (.fork (leaf 65427854778423) (leaf 44535522664463)) (leaf 18144022437905)) (.fork (leaf 130) (leaf 87421577519247))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 4456895)) (leaf 4505993)) (.fork (.fork (leaf 851768033450251791294590943256) (leaf 99517815234611)) (leaf 56859399))) (.fork (.fork (.fork (leaf 435992208065) (leaf 4555237)) (leaf 1030033819615609697566438064160)) (.fork (leaf 1188499817268455153417153937504) (leaf 64328208916533)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 841863304062557166928214507588)) (leaf 439079592649)) (.fork (leaf 57105189) (leaf 4374825))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 4440501)) (leaf 136903762026697)) (.fork (leaf 35737953558581) (leaf 4440499))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [51, 43, 27] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(monoC true 23 5 (by decide))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4211027)) (leaf 1129071441495703231432567619656)) (.fork (.fork (leaf 35738356211743) (leaf 4473303)) (leaf 4301323))) (.fork (.fork (.fork (leaf 4489629) (leaf 139103322218709)) (leaf 45631544647683)) (.fork (leaf 58022805) (leaf 66528306044981)))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 42280214599)) (leaf 4587977)) (.fork (.fork (leaf 4489679) (leaf 931005867666333557036501762104)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 56367819) (leaf 16084304263614980227)) (leaf 42336097181701)) (.fork (leaf 53959077) (leaf 4342033))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 475188568873)) (leaf 812149115899509316028228730888)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 120406926254107)) (leaf 96218610196615))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 97318390276241)) (leaf 4473241)) (.fork (leaf 4588027) (leaf 1030033819615609698666218192928)))) (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 441898509007)) (leaf 45501833335)) (.fork (leaf 4292907) (leaf 57731139051561))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 112706183602251)) (leaf 671)) (.fork (leaf 138003407855771) (leaf 54319569))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 53328528793617)) (leaf 55401045)) (.fork (.fork (leaf 88521357598865) (leaf 118211393151111)) (leaf 121510062301261))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 4489633)) (leaf 131407277777123)) (.fork (leaf 57613155) (leaf 931005867666333557036501631032)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 123709085573325)) (leaf 98416693764227)) (.fork (.fork (leaf 136905641205941) (leaf 103916265447477)) (leaf 467805692693))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 4342041)) (leaf 103915996749877)) (.fork (leaf 935920755438411884356153589818) (leaf 84122371432583))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456847) (leaf 4342045)) (leaf 457066963705)) (.fork (.fork (leaf 53205321) (leaf 437468783299)) (leaf 4522419))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 4440571)) (leaf 653)) (.fork (leaf 138004481728715) (leaf 4456873)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 451026428647)) (leaf 639)) (.fork (leaf 53008689) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 4538769) (leaf 48934106112023)) (leaf 106113677910169)) (.fork (leaf 52883652708) (leaf 827006209981051255601953849358))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 50467438656)) (leaf 54532587)) (.fork (.fork (leaf 135805190037703) (leaf 46173003905)) (leaf 4506085))) (.fork (.fork (.fork (leaf 4227425) (leaf 66526963769429)) (leaf 72022507970563)) (.fork (leaf 55761537) (leaf 56498907)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 70926620958809)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 457201197817) (leaf 106115288703129)) (leaf 4424117))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 53331750395921)) (leaf 139105067163771)) (.fork (leaf 83022322917507) (leaf 4243757))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 42951385169)) (leaf 53331750395977)) (.fork (.fork (leaf 47834058006599) (leaf 836910939368709853920291733522)) (leaf 668530539777937239348428750854))) (.fork (.fork (.fork (leaf 58384681) (leaf 14844950634499)) (leaf 931005867666333555936184696888)) (.fork (leaf 4407711) (leaf 4456897)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 51132727140421)) (leaf 4555181)) (.fork (leaf 4522451) (leaf 471966950177))) (.fork (.fork (.fork (leaf 122) (leaf 137996964618331)) (leaf 4473301)) (.fork (leaf 871577492225609516479488393248) (leaf 66527500509225))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)) (by decide +kernel))⟩,⟨(monoC true 17 4 (by decide)),(monoC true 21 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(incC true 27 55 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 460154348287)) (leaf 114912724033613)) (.fork (.fork (leaf 120407060602907) (leaf 123705863938201)) (leaf 4243739))) (.fork (.fork (.fork (leaf 88520954880137) (leaf 118209782145159)) (leaf 822024830477183337389646970892)) (.fork (leaf 29138736029701) (leaf 55990941)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 85214097530899)) (leaf 4522397)) (.fork (.fork (leaf 34636696870935) (leaf 55531042086981)) (leaf 4342113))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 827006209981051255601953849414)) (leaf 4227333)) (.fork (leaf 4555201) (leaf 26941055115281))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 4309289)) (leaf 66528440279095)) (.fork (.fork (leaf 4473321) (leaf 56515293)) (leaf 54431396159491))) (.fork (.fork (.fork (leaf 57285435) (leaf 767577834835439091427274276902)) (leaf 4596271)) (.fork (leaf 53332287348809) (leaf 97318524526737)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 688339999733990172990103502854)) (leaf 53332555767885)) (.fork (leaf 4407767) (leaf 141304224768245))) (.fork (.fork (.fork (leaf 57056031) (leaf 4505991)) (leaf 87421577486363)) (.fork (leaf 121509793341517) (leaf 4505987))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 24 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 112705109844037)) (leaf 57449295)) (.fork (.fork (leaf 119307280507017) (leaf 112707257475149)) (leaf 46440415236))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 50064736314)) (leaf 955748349207967563039883952259)) (.fork (leaf 45636067449) (leaf 42414448713)))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 4555259)) (leaf 4407731)) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 1105924)) (leaf 55024167))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 53328528744465)) (leaf 4571547)) (.fork (leaf 85214097530891) (leaf 89619526868995))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 96216999387271)) (leaf 66526426767385)) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 4588033)) (leaf 673482905652448238364382052360))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 66524279136309)) (leaf 4456879)) (.fork (leaf 4358441) (leaf 44025258081)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 55974555)) (leaf 66526426865737)) (.fork (.fork (leaf 99515801968661) (leaf 140204577906811)) (leaf 124805778268291))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 4571571)) (leaf 85218258313243)) (.fork (leaf 4506001) (leaf 812149115899473287231209766920))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 102] (by decide)) (by decide +kernel))⟩,(monoC true 26 8 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(monoC true 18 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 452637237995)) (leaf 103915460059181)) (.fork (.fork (leaf 17043571204103) (leaf 124806046703747)) (leaf 41877512257))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 88520954912905)) (leaf 1158785629363639204299945443412)) (.fork (leaf 128106594902153) (leaf 133)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 4522393)) (leaf 4440531)) (.fork (.fork (leaf 4571529) (leaf 33538661785629)) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 4366867)) (leaf 4325755)) (.fork (leaf 30238247673863) (leaf 55417431))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 1138976170883411369896697168012)) (leaf 4301323)) (.fork (.fork (leaf 453979579121) (leaf 1158785629363652716749034913876)) (leaf 440690401997))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 4538849)) (leaf 4399639)) (.fork (leaf 4227417) (leaf 1193447346517305449837751713954)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 466060649233)) (leaf 69827243532351)) (.fork (leaf 50601672770) (leaf 99513654485043))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 58384737)) (leaf 1084509830362490931463398277174)) (.fork (leaf 141302345244833) (leaf 4473271))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 226)) (leaf 56531679)) (.fork (.fork (leaf 4424097) (leaf 1208304440598833875863278780520)) (leaf 4407803))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 35736342749209)) (leaf 4260161)) (.fork (leaf 693292364427837485998026178580) (leaf 141303956119745)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 713101823203226734181090525200)) (leaf 46732801122309)) (.fork (.fork (leaf 58203051) (leaf 105015105872015)) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 54352341) (leaf 461630923525)) (leaf 55056939)) (.fork (leaf 1030033819615609698666218127392) (leaf 4456929))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 693292364427837482149534138376)) (leaf 124801482793059)) (.fork (.fork (leaf 130303739125805) (leaf 47380054034)) (leaf 4325657))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 119311307448473)) (leaf 124802288115811)) (.fork (leaf 631) (leaf 39192829977)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 57809787)) (leaf 443509318355)) (.fork (leaf 1049843277800734667185862017064) (leaf 43085619283))) (.fork (.fork (.fork (leaf 450892194535) (leaf 1109271653573455062323789299776)) (leaf 53331750412365)) (.fork (leaf 48934106505241) (leaf 476665144109))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8, 32, 48, 80] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(incC true 20 41 7 (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 467671458581)) (leaf 615)) (.fork (.fork (leaf 123709622493337) (leaf 66524279119897)) (leaf 39033669476355))) (.fork (.fork (.fork (leaf 455724622579) (leaf 4489645)) (leaf 629)) (.fork (leaf 136904298930329) (leaf 66526963769431)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 4456951)) (leaf 53332690001951)) (.fork (.fork (leaf 4473267) (leaf 109410601984131)) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 53926305) (leaf 4538775)) (leaf 91819355463811)) (.fork (leaf 58384761) (leaf 4334095))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 29139004497941)) (leaf 645)) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 57432909)) (leaf 4538755))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 43435608825863)) (leaf 134705544077493)) (.fork (leaf 105015642808479) (leaf 70925010083873)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 26)) (leaf 114912455172233)) (.fork (leaf 4571549) (leaf 114909770817679))) (.fork (.fork (.fork (leaf 40132468775) (leaf 117110136348821)) (leaf 67626341195803)) (.fork (leaf 635) (leaf 472235418401))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 54893079)) (leaf 80823433846787)) (.fork (.fork (leaf 44964896879) (leaf 53332287234073)) (leaf 732911280207620468745741565960))) (.fork (.fork (.fork (leaf 4506095) (leaf 40266702889)) (leaf 464315605771)) (.fork (leaf 124805644050563) (leaf 130305886822477)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 100615985504407)) (leaf 52229017165851)) (.fork (.fork (leaf 444985893593) (leaf 732911281978543932467369508872)) (leaf 4325717))) (.fork (.fork (.fork (leaf 4456857) (leaf 21442020302851)) (leaf 64328209031237)) (.fork (leaf 112711552868493) (leaf 463107498759))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 4571553)) (leaf 68726792233005)) (.fork (.fork (leaf 54663675) (leaf 4506057)) (leaf 4506063))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 123705863954585)) (leaf 138004616012003)) (.fork (leaf 130303739076653) (leaf 56627600613383)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 95118293082253)) (leaf 56171187)) (.fork (leaf 990414902064898750246514917392) (leaf 693292364427729395758477246472))) (.fork (.fork (.fork (leaf 48453926946) (leaf 34636696870927)) (leaf 871577492225609516479488393296)) (.fork (leaf 4276533) (leaf 5014111))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(incC true 22 44 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 432904823479)) (leaf 4424165)) (.fork (.fork (leaf 4227361) (leaf 693292363247137775041065943048)) (leaf 35736342700049))) (.fork (.fork (.fork (leaf 4538837) (leaf 140204444672215)) (leaf 47833655336967)) (.fork (leaf 88521223381137) (leaf 114912858316945)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 1188499817268455151218130681952)) (leaf 134705812644067)) (.fork (.fork (leaf 827006209980988204657079271438) (leaf 473711993635)) (leaf 88521357615255))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 70927023808609)) (leaf 452368769771)) (.fork (leaf 55073325) (leaf 767577834835439091427274178582))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4407683)) (leaf 4407703)) (.fork (.fork (leaf 92918464454791) (leaf 110512261243017)) (leaf 472369652513))) (.fork (.fork (.fork (leaf 55450203) (leaf 72019286745091)) (leaf 101717107974313)) (.fork (leaf 4260169) (leaf 4522489)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 990405230067978467210733617168)) (leaf 1084509830362490931464203714614)) (.fork (leaf 139103322218653) (leaf 56711925))) (.fork (.fork (.fork (leaf 4506083) (leaf 4587987)) (leaf 53582199)) (.fork (leaf 66527500755017) (leaf 66528440148023))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(incC true 1 2 2 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 124808731320451)) (leaf 4424161)) (.fork (.fork (leaf 66527500754985) (leaf 4366867)) (leaf 56630151028807))) (.fork (.fork (.fork (leaf 26940249612303) (leaf 4243717)) (leaf 58384685)) (.fork (leaf 1005271995260933923337441165334) (leaf 4571545)))) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 4489647)) (leaf 48934106603603)) (.fork (.fork (leaf 4473239) (leaf 136904835899561)) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 476933612333) (leaf 445120127705)) (leaf 841863303177095435342177665044)) (.fork (leaf 101716972740661) (leaf 95119232573485))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 1084492905179650891422031331382)) (leaf 4407759)) (.fork (.fork (leaf 51407077454) (leaf 137997098901595)) (leaf 55827081))) (.fork (.fork (.fork (leaf 4260137) (leaf 87421577420827)) (leaf 114912858317001)) (.fork (leaf 68727597867061) (leaf 466194883345)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 78624276406403)) (leaf 107211175518211)) (.fork (leaf 95115071037453) (leaf 106113677893785))) (.fork (.fork (.fork (leaf 58384741) (leaf 4358443)) (leaf 4440493)) (.fork (leaf 101716973658265) (leaf 1124119076801887445271303995462))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 24] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 33, 65, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72022508068867) (leaf 85218258280459)) (leaf 35736342732817)) (.fork (.fork (leaf 130307497500845) (leaf 4440525)) (leaf 119311441764553))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 127008828350631)) (leaf 67627683438675)) (.fork (leaf 464449839883) (leaf 136904835899593)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 140204578824415)) (leaf 35736342749201)) (.fork (.fork (leaf 4530727) (leaf 4489665)) (leaf 1010224360840251973481186525208))) (.fork (.fork (.fork (leaf 4571523) (leaf 85221748859011)) (leaf 467402990357)) (.fork (leaf 95111849844781) (leaf 1064700371882249584611865968686))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 54712833)) (leaf 4506061)) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 87421711769627)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 625)) (leaf 99513654485013)) (.fork (leaf 58399683) (leaf 470624609051)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 4358523)) (leaf 106114751766673)) (.fork (leaf 141304358969569) (leaf 72022508003331))) (.fork (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 121510330736797)) (leaf 139104127393965)) (.fork (leaf 437603017411) (leaf 99513654517813))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 33, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(incC true 24 49 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 33, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 47782756376)) (leaf 1267728283084202655529647472768)) (.fork (.fork (leaf 136901614280873) (leaf 57219891)) (leaf 4522465))) (.fork (.fork (.fork (leaf 52828443) (leaf 85222151577731)) (leaf 136904835801289)) (.fork (leaf 44535523123217) (leaf 53401953)))) (.fork (.fork (.fork (.fork (leaf 55384659) (leaf 56629748359175)) (leaf 99509627953173)) (.fork (.fork (leaf 70927023349823) (leaf 4407695)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 67627817787491)) (leaf 30238650343447)) (.fork (leaf 136901614297269) (leaf 817101480593356630685620125706))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 1143923699357457876775989264462)) (leaf 35737416605737)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 4465183)) (leaf 113811198828687))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 970595771292620742025836265480)) (leaf 123709622509769)) (.fork (leaf 137997098901619) (leaf 112711552966797)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 101717107974297)) (leaf 70926620958785)) (.fork (.fork (leaf 48051224604) (leaf 4555257)) (leaf 4522493))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 99509359386645)) (leaf 56138415)) (.fork (leaf 101716973494325) (leaf 1010224359954776731096469012504))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(monoC true 25 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 15 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 123709890863261)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 970605443289473469417939566600) (leaf 4268551)) (leaf 110510650499207))) (.fork (.fork (.fork (leaf 475054334761) (leaf 123710025179345)) (leaf 121510330736837)) (.fork (leaf 123709890896077) (leaf 131405532487823)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 140200686117023)) (leaf 57731273482279)) (.fork (.fork (leaf 55528894341157) (leaf 4309327)) (leaf 53002939))) (.fork (.fork (.fork (leaf 4571543) (leaf 53332287348821)) (leaf 4555235)) (.fork (leaf 48856629288) (leaf 4555189))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 57596769)) (leaf 141304358985975)) (.fork (.fork (leaf 4571573) (leaf 455321920243)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 56630687899719) (leaf 123709085556937)) (leaf 55958169)) (.fork (leaf 76425118900227) (leaf 451160662759)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 1109252612881106658073752371264)) (leaf 127008023060679)) (.fork (leaf 1079557465668652625655670014100) (leaf 4440451))) (.fork (.fork (.fork (leaf 4391269) (leaf 97318390292525)) (leaf 123710025162911)) (.fork (leaf 1059748007188411278803332268172) (leaf 440556167885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 29 59 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 3 (by decide)) (by decide +kernel))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(monoC true 27 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(incC true 16 32 4 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292957) (leaf 4473299)) (leaf 80814775779332)) (.fork (.fork (leaf 4440533) (leaf 56302275)) (leaf 4268551))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 4440477)) (leaf 4276521)) (.fork (leaf 66527500738601) (leaf 4276553)))) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 53332555735117)) (leaf 4210987)) (.fork (.fork (leaf 141304358985951) (leaf 70926889590881)) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 2163392811492445440261135065858036871672676356)) (leaf 1049843277800734667185996464168)) (.fork (leaf 99517816021045) (leaf 732911281978507899821858521096))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 53689057392)) (leaf 96217938911367)) (.fork (.fork (leaf 4292909) (leaf 54843921)) (leaf 136904835915977))) (.fork (.fork (.fork (leaf 4563499) (leaf 4243741)) (leaf 985462536780692576485103419406)) (.fork (leaf 437334549187) (leaf 91818415939715)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 39058595863)) (leaf 4538785)) (.fork (leaf 44) (leaf 140202699579551))) (.fork (.fork (.fork (leaf 4424185) (leaf 990414902064898750246649167888)) (leaf 473980461859)) (.fork (leaf 85214231748619) (leaf 141304358985967))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩,(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(monoC true 20 4 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 48933972287513)) (leaf 139103053652125)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 4456841)) (leaf 141304224751809))) (.fork (.fork (.fork (leaf 42817151055) (leaf 4522453)) (leaf 436126442177)) (.fork (leaf 4456905) (leaf 135804653068439)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 478275953455)) (leaf 965653078595662189055595044870)) (.fork (.fork (leaf 575) (leaf 56924943)) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 4571575)) (leaf 112707257376845)) (.fork (leaf 4555177) (leaf 57252663))))) (.fork (.fork (.fork (.fork (.fork (leaf 95119232770093) (leaf 4292929)) (leaf 53778831)) (.fork (.fork (leaf 141304224751841) (leaf 89619258433539)) (leaf 1109271653573446052925511303232))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 454113813233)) (leaf 473443525411)) (.fork (leaf 931005867408065628105368862776) (leaf 4391245)))) (.fork (.fork (.fork (.fork (leaf 57731273482311) (leaf 139105067032699)) (leaf 4530727)) (.fork (leaf 4374789) (leaf 141303956185305))) (.fork (.fork (.fork (leaf 112706183635021) (leaf 5021876)) (leaf 89620063739907)) (.fork (leaf 123710025162959) (leaf 51132995575837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(incC true 28 56 7 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 1247918824308831417896466317432)) (leaf 4391241)) (.fork (.fork (leaf 56628540137479) (leaf 86322064891931)) (leaf 58384669))) (.fork (.fork (.fork (leaf 467537224469) (leaf 109411541508227)) (leaf 4407743)) (.fork (leaf 4235779) (leaf 470356140827)))) (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 92919001391241)) (leaf 1015176725534081272640691126410)) (.fork (.fork (leaf 44535388905489) (leaf 127005338427527)) (leaf 4538835))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 53332287299657)) (leaf 129207851311203)) (.fork (leaf 56628540153895) (leaf 734096635537178628))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 4571565)) (leaf 1010224360840251973481320841240)) (.fork (.fork (leaf 58384665) (leaf 464584073995)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 4292893) (leaf 67626072694811)) (leaf 673482905652376172523805573128)) (.fork (leaf 1158785629363652716749034520660) (leaf 57826173)))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 30239321546759)) (leaf 69823350956063)) (.fork (leaf 137997233119323) (leaf 1005262323854377006304043515926))) (.fork (.fork (.fork (leaf 129207851573347) (leaf 4522395)) (leaf 69823350956087)) (.fork (leaf 1223161534459014884902752075886) (leaf 1242968575345848894931856703606))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [27, 3, 51] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(incC true 26 52 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(incC true 22 44 7 (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 112706183602245)) (leaf 24740152582149)) (.fork (.fork (leaf 57465681) (leaf 119311441272983)) (leaf 122606218076311))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 57990033)) (leaf 87421443301511)) (.fork (leaf 4522497) (leaf 127005875364007)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 931005867666333557035696324664)) (leaf 55253571)) (.fork (.fork (leaf 106113677861009) (leaf 585)) (leaf 1064700371882245078263190896686))) (.fork (.fork (.fork (leaf 43756789853) (leaf 15971647750865510403)) (leaf 599)) (.fork (leaf 4497955) (leaf 53188935))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 4424137)) (leaf 668530540958600925356459376646)) (.fork (.fork (leaf 53330676293661) (leaf 66528305913909)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 42145980485) (leaf 4358445)) (leaf 111610833232003)) (.fork (leaf 4538777) (leaf 58384765)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 4473337)) (leaf 35737953542169)) (.fork (leaf 53330676293663) (leaf 47245819920))) (.fork (.fork (.fork (leaf 55220799) (leaf 125908377215173)) (leaf 470758843163)) (.fork (leaf 100615985488007) (leaf 139104933028021))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 14 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 128108474425541)) (leaf 732911281978543928618877485064)) (.fork (.fork (leaf 118208171532423) (leaf 443777786579)) (leaf 55433817))) (.fork (.fork (.fork (leaf 54139323) (leaf 1163730740281207899548793618518)) (leaf 130304007577645)) (.fork (leaf 641) (leaf 4227345)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 136904298930391)) (leaf 58384717)) (.fork (.fork (leaf 4522423) (leaf 871577492225609516479219892256)) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 118211661586583) (leaf 127005338443943)) (leaf 95115071070253)) (.fork (leaf 88521223397517) (leaf 4440549))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 66524816023605)) (leaf 99517413531813)) (.fork (.fork (leaf 4473317) (leaf 58384705)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 127008827564131)) (leaf 4407799)) (.fork (leaf 57416523) (leaf 4243813)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 140203773255855)) (leaf 4440573)) (.fork (leaf 70926889607261) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 4571561) (leaf 1247920940039705221737177874552)) (leaf 57731273269289)) (.fork (leaf 665) (leaf 54628696190))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 4292961)) (leaf 122606352326811)) (.fork (.fork (leaf 56548065) (leaf 57629541)) (leaf 4506089))) (.fork (.fork (.fork (leaf 53598585) (leaf 55630449)) (leaf 122608365592731)) (.fork (leaf 4325697) (leaf 106115288703145)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 119311441666247)) (leaf 57088803)) (.fork (.fork (leaf 4440475) (leaf 4407779)) (leaf 681))) (.fork (.fork (.fork (leaf 4440523) (leaf 139104664461493)) (leaf 53332287332425)) (.fork (leaf 55530505150469) (leaf 4587991))))) (.fork (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 137997233135739)) (leaf 123705863938193)) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 4260113)) (leaf 127008828055651))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 92919001325703)) (leaf 52231030431771)) (.fork (leaf 140204578824383) (leaf 1267728283084220669928156954752)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 124807791796355)) (leaf 4456961)) (.fork (leaf 56187573) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 643768717489364360317315907589) (leaf 53025075)) (leaf 463241732871)) (.fork (leaf 68727329169461) (leaf 17044242358287))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(monoC true 27 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(monoC true 16 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdc65f4cc7996e0e3406587e70e9217ac33d8a6d17b233161368ca49987271433882ca994b27fc6528acb159a25842888091097132966468911020e20ac048896115a61442660ccbd196e33042b88a390bd623340658c9f14da09b40488ca50a222c0c5e982c6994b1b642b88a390bd6032c4668ca4998332dc65e88cd0ae2032c5838b0d197f0b1c5e7867a997b1b6465bc2291977224413689ff197232ec5668ad3196d32ee65d82ed0f5e22441ab826d14a602445ce85109977041c25c8911191a2b2c4b08b95172e144452986a706ae1eba65ccacf15aa32de5418c8d12c232d6415891099670c341f2848099632b4456b878f039532be23b838d023e1f34544860901ca276407e8902995b11dc5ed8bd5154a00dc3318cab8cf62c0c1634ca995a22b5c5418c8d12c2019c488882b194f10e42884ca58cf6327c5ec8a6d0a2209b40484ca193ee3282651c6a119431f2c22a4c9f993e2c0c58582c717a2294a64fc67b179e2f5c1638b0514a532762348b7b0fbd326e5be8b81193311a463387de992f0c645be893918d211a264acb570631324e5128c919342323e548837a991b1c8c3014c8b8e6a1662644c37f0b31321e45d8598990b06742cc4c8393521662640c6510b3131fe14b859898fb1f5c2cc4c7b88ce166263cc03f0b3131de530859898eb1bf42cc4c7384aa1662638c599084a0772637c59905b20772636c599102a0772635c59911ee0772634c5990b3a0772633c59907720772632c5fb0d11318e11d868898c31e243444c5f90261c642cc4c5d90260db42cc4c5b902622842cc4c599026152c2cc4c579276204a62ac21d1025314e022881298a322244094c4f8a5a204a626c6951025312e40f8812989312ac4094c4781f2204a622c7631025310e409858f0941310640981cf094130fe409867f094130f640982c9094130ee40980e3094130e64098a55094130de4098341094130d64098879094130ce2cc81f501dd30c62cc83cd01dd30be2cc801b01dd30b62cc8ab101dd30ae409881b076930a640984a50769309e40980f50769309640988ff0769308e50c8688984313ec3444c1f929a1a2260ec5f10d11306e3be8688983310143444c1780aa1a2260ac3e70d11304e344803d05ad3046344834b05ad303e344851f05ad3036344815f05ad302e344825305ad3026344879b05ad301e344842305ad3016344807705ad300e34489e705ad30061da80b710252ffe1da8a2310252ff61da86c310252fee1da830b10252fe629f80ee97ef05ec0774bf5931203ba5f9c62f01dd2fc63da80ee97df10fc0774bed812e03ba5f5ca0501dd2fa635580ee97cf1d640774be5873e03ba5f1c8e101dd2f8624780ee97bf03bc52688f297bb03bc19c88f297b703bc28488f297b303bc4ad88f297af03bc2fe88f297ab03bc11e88f297a703bc20888f297a303bc02f88f2979f03bc53d88f2979b03bc41083b4979703bc25683b4979303bc07d83b4978f03bc48383b4978b1d1c3444bc387161a225e0c8cb0d112efe1da856f01dd2ef61da81b101dd2eee1da89bb01dd2ee61da866101dd2ede08283b4976b243c1da4bb38b660ed25d8c01d07692ebe55983b4975b1d5c1da4bab873a0ed25d4c8db07692e9e1da814d00012e961da895500012e8e1da85f700012e861da823500012e7e1da878300012e761da840b00012e6e1da805900012e661da8a7700012e5e1da871500012e561da836700012e4e27181dc972308640ee4b8f85be07725c6c81903b92e2e0ee8ac30b312e260ee87690b312e1e1d681dc970b07744ee85989707077416785989703077424c859896ff077452d859896fb07741a3859896f7077443f859896f3077444a84a096ef077429d84a096eb07744c384a096e7112c16b4b7181460b5a5b7c42909412db603f84a096d727c42504b69894e12825b3c0f709412d9648084a096c7162c2504b618cf212825afc2c509412d76250895f10252d6e250860110252d6625088a910252d5e250855310252d56250845310252d4e0ee814711e52d460ee894f11e52d3e0ee85f311e52d360ee823111e52d2e250867d00012d2655182d6968f18e416b4b458f7a0b5a5a1c44705ad2d0616b807b0d112cfe16b89e90d112cf634682d696770b5c16d868896730b5c2cf8688966f0b5c0f08688966b0b5c1dd868896670b5c004868896630b5c0738688965f11e416b4b2d8afe23ca595c1bd11e52ca64e588f2964f0af44794b258ffe23ca591c48b11e52c8606c88f2963f29244794b1d86d223ca58dc8f30f8203ba58cc8f3014203ba58bc8f3141e03ba58ac6b711e52c4e479883b01dd2c46479811701dd2c3e47985c301dd2c3647983d701dd2c2e479802501dd2c264798a9901dd2c1e479838301dd2c1647988bd01dd2c0e479856501dd2c06479850d00012bfe479895d00012bf60b682d695f725e416b4af98c420b5a57bc26505ad2bd63d282d695e710bc16b4af180021a6c4794aef8a820002576c17f00012bae4c5800095d318cc0004ae784e20002572c7b900012b8e00084db07692b86000893107692b7e00085d907692b76000803b07692b6e00086fb07692b66000888107692b5e000851d07692b56000896b07692b4e000861107692b46000825107692b3e000842107692b36000807507692b2e00089e50769) (ReplayFast.packedGroup 6 0x8842f0861f095e208c1d585931016125443d8159083a01bc0c98649143e0c1401b874908ee28e409f85eb193e260465c8a5314da09b47058ca505c62b445414e4782ca02044c9846d1c8b24944614e438afa077a720cd071b4a34b45b4ca8b16d2182a71fc851066d38f66fa875c9c7736c42c6861b0f8538e66ac81d89c6f0a1471ac90303d2208c4764e2d9c5a2b2c4b084b91982134c3e68a890c1203944ec80fd120538ce5c484269c63356c61d8c39074a1d7419a8a4710d6176c6a48bb9177a3052663ccb7198e1d245298bd70cf538be2cb8bad05a52c7e0c78b1f050538b66468911020e330426987cd1512182407289d901fa240a715ccbd14a538a651c857109a6389e3e689031512389607e860913b20392711cacd1596240c07e89d901ca182454487cd09a6330467284b90c5225843538e21972a144270fc5eb0fce0b1a70ec28b1c372a2430480e513b2386607e89029bdf37bc5644e179b760b844a98d5302c5385667d8afb1a0e163467b4e13876e38240e84e11968e366c21d82829c1f0ef40ab8962994f360c4784cb995b2329c65c4c9f871a1c1c1fd85eb14721f9c3a48c9e9c0336ac60d81431c01383632688f09c172e6c5d08ca49c1327240f64df997860d147038df913ad381e5e18c65096a0d144314b3399fe2ccc57e8b49162e183c039811b046e20bc67b4e05875e2b22701c851147538060c888e69bff07ec48b8a470f2615526fec3d508b537ee4e483bc9bf328ec4288ac09bef15f42d44df590a2085a6f9c79312c6291c4e48917077a07ec6b386769be31ba46f7c3af002537b61e184f7001937ae56483af1575332e5d28ba114a62b645858cb90a22332c21c8c9f13021d246f48706999f2c0c582867b14a61d246674de9947217aa6f3c11f071a32dc3f385710e9217ac269867b03962c2c5cc8a53194a32f6536826c9bcb17446f28929036632f26f2cce5039609b46f1cb99173e329266cc63119b1325e49c8c6918da325c6ea87df16f62e046f04c978e9e1364149864f061a0f9464b4de188d20c646478ddf861a0f926eecdd50fbd376e149830d07ca120420185ef147e24e45558c691bb3136432784689baf088406188c3124a1f2453e8a4f0b0a18c467184bf07421244209864109961cf43f0813316b20b8a6eaca910e61323e647819a9923324405c4dd3919a32f265bc0cb196d32ee4a48cba9ba31c8c4cb4dcf815e28726e6c6bf0605372e42084cc9b9317341054dc787be00c26e2caa10e85370e1c488c89b8315b40d74dbf9372197a6dec2a10fc936ee23980c89b7328c43694db7863e21726dac4ed026d36ce1f980489b6329a43814daf86a622326d6c53302dd36ae4bd86229b5309a43d44da78866022a6d2c1011215368e2d781f29b430f2400c4d9f955e1d4a6cec39911ad366e4e286709b330adc3fc4d978ae632826cac1b71941364e4df8ca09b23199c6504d8f855a32826c6c7ef1941362e65084510d11362665080ab0d11308e6118ca09b0f17246504d85840e32826c1c3db194136060168ca09aff2a746504d7d8e7e32826bdc387194135e64638ca09aef15ac6504d75835632826b9c2e7194135c66508825194535be65084b1194535b665080ff194535ae65085ad194535a665081f11945359e65083c71945359665080151945358e6508aad1945358665087511945357e65083971945357665088d51945356e65087d10d113566650845f0d11355e39180849aab27cc6504d538d2e32826a8c2e51941353e39189469a9b1c8c2f44d4b8e460fe26a4c7230a060ed26a3c775194535161ff8ca29a87013c6514d4194de328a69fc70d194534f61ad8ca29a77328c01982d696932d246514d3999461d1416b4d379466328a69ac6d5194534ce1908ca29a63217c6514d2f89de328a696c139194534ae4a18ca29a5317946514d27844a328a692c3f51945348e650875519453486650839b1945347e46c8ca29a3b328c2bd8ca09a37328c4e38ca09a33328c15c8ca09a2f328c3fd8ca09a2b32842438ca29a27328c06a8ca09a23328c5228ca09a1f328c3718ca09a1b328c1988ca09a17328c53a8ca09a13328c15382d69a0f328c3f482d6965f2cbc6514d0599460b0c6504d038926328a680c0df194533fe5288ca299fb1bb46514cfb867a328a67cc873194533de39181fe99eb328465186bf090e15ec18187eb0e5933ce36885670b8e1f24140892502ca230c4a9846d010133c6657813e99df21645ac82e299db328444783db11d61aec675c01319d30ebc2a64c939926323c54880390bae0c3418c829303361cc464d4ccb871a2e945d08b9b198e1f9c52985eb15b232e43838ccb0a21339665e8cb70ae2233451c80cb0bd629b464f4ce7988224e4375858519c617bc2408ce7191e2a446498c390526066c668873106a2326c24883190742175c158814502fa3392673c30d07ca2d5c18c4ce58d5a335a671cc390c623362670c2a10fca309c615891e99bf30ec66ec7b7021e335a66dc631187633664198cd796aa0fb266acad115ae2b6c56e878e99a3323c5488b8316fe0a4c0cd87311931334e65b8b11161e2c246698b0f1612331c1638bcf17a6334433d4cd394a62f445eb82c70cf61d240654cd1994a1d241368ccf947233362f58a6c9997260421c4cc9954a2c3c58484770cc6)) (q (ReplayFast.packedGroup 6 0x3dae2c98e699cd219225d7cdb114f22ebc2fc4cbf871a28e43f38749197d38962f08a890f4638925b4cda5165e2da27b4c5711ba632dc65f4f679b4a2cbc10d8d3504993d966118dab11cd3d8e6148c2518ca1a8c4314f618c3e088406188c3124a1f2453e8a4f06a2377e5c28cd11bbe0c627afc2210c3d3d765cd8e2d03953d6e5d38cd519be0b8c4e883f106761b4438e85670152171a7accc231b56050c4e94ccd97be2f745ed8bd5071a327c6678981058e32e43f38ccd14a53d5e0388d17115d32766378c6b191f0a4c6478dd51939397e07e8e5e9eab393c4814f539cce1d927a8c4f707853d3e5ff8bfd17322f4c5e787bb04e61c9c6cc8556998f32dc2b8811f09a6327c0e5898117322e7c5d18cb91bce2c646634f4d9bde23c27a5c88f194d3d2624e8d6913bd3d1e6d2888f06563d027a1cdab1a723d0a7a2c8530d2204b27a1c9131a5e18127a0cd5911e23cfe6f78cc29e7b3cb46f88cc29c130ef47048cc29e77367c0964f39982e366c382851917861b046d88f2d1be2074279bcdbb185630947388a851c3b387410b4f3592ee2072799c2930d893cc60d288b513c13cbe611867702a6239a796cc25184e08e2795c9671c1d3ca66c584b518ca24d2793c335157e3112792c193143d3c8e6d58c2311ce0f8c2c44e7f875e23ba677c3511d1608fc0c682ff0056196c49f8cef0fc2339c73f4f2198ce31b4659c46919660c62753cad1159a3a9a78fc4150f660cfa78ec3d506b93c6e60c81911de13c662698dd30cf53c5e6748aba9e2b254c6a983b10eda000c1db8335148e0aec4e480f1042e228c06d8e71014e08e46dc819f1cc53c4e013869314f13b165aa8ec49c1f36ac6118545096a383a788ced916f6376a787cc1d17ae2f640c88ef1074a2aec19a848910d62b246a4864d194d3b060d28ec09ccb31c449c85ef1cca1202746c4951d1a0e9a786c3d5018939966378e649e17354c4a986ba9ccb39945bd8b7d1e131f7c18c8dd51d330f94149830c9d8721c476189d09ccb3a647324f0792a639d2782cd4515893c065ca8ba11e013c0e5cb8ba51e033b3c7164eff89b2118432788b719393bf64a58869142939b65ab8b551cd93bee3e481189df308844bb82631c5a17845cd82e29def0c3c0058b869deb24642c24ef198463bc2779cc5b18be18d2778cdab0bda239a76cced30902100c2f78a3f12723b6418c4c9b8526323c6ea8c9a9c7f1a4c71f4cd79876325c66b4eef9b762b12776caab0d8a02fa775caab01a13ba62be81e49dcf14c440e4ee599c61612742ce8505c53b8e6e587ce9dc3190441e825a9d2b3a5449c4e0f8aaa383c33b4edf9206208c2c94edd817e11a464786c4992b100c51f8aab19293b6e03583e3150938fe6c7873b1c7d396e3d38d729d830c5402d4ec39886337c49c8ec316f62df47698ec109020d442f78e5a9d8721c44e88cdf0ac22d5c7618ddb06a2396e66d8e5a9d8331bc63887df063224e445b877b08c23b0276ccaab18da3b5e26c87df1dab22dc2304ed38ac20a4c18683e506313b1625f8c970c620fb461b8ec496ef36ec5bb4e4f8b56393a726c1d31c993a26744801e9927324c3354de585163792745ce8b0581325e64b86ac9da30c6442b83e50fe532662b08c989d773aec4974ccb947e2aac18c4ebf923233643db8c371d7d39b661c8c4107da24e418c810f15561edc51f877a9c37088430f84af0756202c43d841d0ab2386c73683050f4617ac2f082e31c1632f46654ecf85c63b362f087a29d970ebc2ee4ec991463b1e27b80029d8b0c6449c83e51d293b0e6358c7108d20c6449c864f0ef63b0626c8aab147d3a162098e849d7f1dec49c4ebd918611b275dc7df1d7322dc3e94b7796ea2ddc0024eb781b63ad60ab83b69d67354c6cb80a7069e2994758cdb91cc5386e70d8de49d5f0ebc3744e99970231ac6378c7108d21f7c74c89389d5b1584230864f116e326a755c4d91933118432788b719313aa615d86c69c7f356c71f4ea79b661e1a752c3af1419376e6ed83189d47376c18c4ea18fe6215a74fc3050e91399673283189c3b21443c94e798e7a39e2714cde51c5232ec70e88069d3b266c1d34e9b8576292a74ccdd50bde193c24084d90e9d3a5e3bd87b69d2b12042f74e199c322762749cd8b126938766538e1d074d329e6ac8ca69cab324c3358e549d230f5417e4e8f860a056403786489d1b0564037899a9947369c6514ca1949e29f2651c4350f56328c0a48ca09d172adc744c2f5192f05f464b8c9305613a1e27a88069ceb030c4618e7512493a16320813309963a0e39e87e09d0311dc1c683051cd739ac3244e7f8e7a104c73ec641099539ee66c88e3008539e614e80809cef0f9464880be9ceb19044c984cb02ca1cf4738829d05c20202739c57d0e3539c65318d710dfd39be405887a9cdb28e42b884d3133639ae037890302b2208c2c984949cd312540ac806e9ccf0f540c04e6598d631c42348cb39272323c65985ee9c37386c1454e63979a30ac61881e29cc3043c4e84e5f93b239763e680e50c122a2272dc585149d39664198584992f08bc0a28c970901395e10a8c149c7f020c53c8e3f0f3d395620185ef192e1fca729cc5b079d394604383c51c9f1a0c726ca5704961ca422c8de49c972a0c4b04e499ba6134c3e68a890c1203944ec80fd0f46) (ReplayFast.packedGroup 6 0x2c145298a6d071a333c23b85ed1d0d379e6528cb914a60b1c1368a6d0db63a1a6e9c1cb09a615c46e98a390cf632ec58188070db60b1a662c11f071a11dc09f8bdf198a2e640e58bdf17ba2f6c5ea84d31bce374c6554cc5999a331266bcba719aa0b8c66b813316fe2e0c3f08f7d19b63c843ef8dd516ae3a8a7becf7d0e79393607e8e4c9933373468e8d151519398e6dc88f91cc53afe58b823699bf1f1c6b38a1499c72d646714ed394da18a276ccb571db13e264748d1503ce33dc2b182f69db32e2c76c8c6f1f120d447698cdf0186230c49287c914fa293c2c28ebf0fe6215a7b9ca270f3a2cf277cc60d0a2d3a0628b860d10ed3e2666f80c3118624943e48a7d10e227440fe809918da24e402983191f12136455580d110ad337e4818cdf0442187c4118593092a0564037864903963a04182813f193e260477c8adb19513be64818cdf0396393c60c8c1718362cfc6378c6d17163be470d8f73103a0e9c26c8d391a5a3ab47c48c9906a224e47818b9b15060b8c2f087a31c4603f437789d915e603943048a890f9a134c7c58f751ed22c5c67f8caf00d23e045c78343046e268c4364f039c5a1e8c02385e10da20b8c2b38c390b8e02a438e833b13a233743bd87f310ad3dce48182210c3e208c2c9849502b201bc3248c6f060a3dcc60c89031c9e3be440e8c171c360e9c6968f031e02392460d8b3f15be2e6c54182e3159a17843d18e2301fa1bbc4ec8af301ca182454487cd09a63e2c7ba867b08ae3e044b28517061e118c2b48063114a3b0c1414f739c5a334c3d18351008e178436882e30ace171c054871d067639b44e84ec3936a11ba7c0cb3f16d132be5798b2f18362cfc289833f144e0a5448d841519ee2ad41414f759a5a34e460c8b3f1eea2a0c5798d2d18362cfc59488a500c6118c28b8b689eeb181443b84630a2e2da27c9cda70c493e2e25d843b1ed13dfe7bf898099bf31bc636893919be2e7c60b8f8b1f26240c07e89d901ca182454487cd1eea047c1d38c9f195e260465c4caf97322e7c652826d1746294c5368f93195e13d460c815d1f0220746378f9506a23b0c636893919aa30045fe8b3f12063dcc07e80c313b2393446180e5124a18243e48a8914fa1f346eb811f0bde32542408b691922348469a8d271a6602fc0f488070e42048c19984eb018a11c419a8a47132216e40eb82bf05a235c472a8ccf17c228f47c64cdf96ae337c76983511eaa10b47ad877b0fe6215a72ac94b1116113a7c0cc17167e3dd41d38d2d16d13e4e5cc815d1f26187c60c8c17167e31bc4bb881d1206208c2c9849502b201bc7c08ba719aa0b8c3d185e10186230c49287c914fa293c2c28cdb1caa215a7c0c35119a6047c4cd83a71a5a2da2790cf2119b53e2e09f8477071a047c7c9861f1832305c4818caf104625dc2c9881d092a0564037899b074e34b459f815d16d13c865ab8f209d873e4c30f8ba719aa0b8c5cc8b9f194a2e8c60c8c1718362cfc6378dcf05f63b0c7c586ef12063e04411813f0b2632bc24a87a302b2178403780c30c92230c422892519921f241a88a7d149e161466d8e5510ad3b0e5d38cd505c62e645cf8ca51746337c7618cd118de2e2c7128cdb16ae3b62712c58506a23b0c7128a7d10ee1f2423189250a2e230c0618ba719aa0b8c2f087a317323dcc7ba881d074e34b45b44cd194fa1bbc3e48f81124a04fc46180c30bc21e8c6574cdf96ae0c645d38cd505c62e646368f951f121e8c26c85e11556030c51f88c319be24944e887c91d3b21c453e4f8b9f26187c60c8c17167e31bc0ae8a5f1206208c2c9849502b201bc7c58b9919a63e5408f8e9d18da2e9c66a82e30f46178406188c3124a1f2453e887113a2337c51f8cd11a5a2da2668c81d12ee335c5c28cd116d20c6469a8eec9f170d44712858519b6395442b4e25974e33541718f8b1c493e4e5d38cd505c6335c0998b7f170a1f84790873d19b63df2712cb99173e32941368ba3174e33541718e2514a629b42f58c6f12063e4c5d38cd505c62e647c84f9599a6240c7c9ce5f023d3e466698351149e29f43e489251186030c2f08f730f4620747ba8f91074d326e3e489249923324436283e519360c627c8cd391a5a01a425d843b197d39de73b83189f1f1c8c1134f8d9b1235445e2882703f53e2e3d18a4f0bc229f4722c0c30f923912712cc6f160a2c2c5888cb912060d444c08a4f0e0e29f42f587c9197e249408f88c30f9a030c7124cdf99be1dec49c4f6d8dd6104c32084cb0e7a1f846378ad715be0b8c09981cb0c3e38b43d185e10186230c49287c914fa293c1a88cd31eda240a7c4cb7f170632627c3c4e51a2a1b2a7a5cda51e953e163f988569f072c1c5868cbf023e1f34544860901ca276407e89029f03012c29b817519723dfe1fd8a5299c718c425f83a101ba08fc0c682ff0056196c49f88590fc20b8c39e8ce31efb132c2c286410dd6104a6ebca4f1bae16144bb8cdb1c5a072a7bdc107097224444b08acb19193de66ed8cd99e42377266bcba71876335466b82e3074204cc3f0873d0996190420986eb092216141a88e6519b13ab67568ed29eef1ecc20a4f759bca2a2430480e513b203f44814f73844225dc71681cb174e3d541718f718bc2098a7b7cb5b1b4a341c545815b144e246c3af8cf71a3a23a27b6c823060a))) (q (q (ReplayFast.packedGroup 6 0x35046664e3f9b622d6c6318e3e9e8b367c7a24dd59b9a375258fcd9b163d3b6e6e28eda9e17367c7854f059b763c1280ecdbb0009406e6e2806aa03337141ba4db59b6a135280bcdb5108d40566cf8a2aa02736843a650119b8e1322807cd9b0b2140366cd89d6a017366c34050099b3623aa803cdc70d7140166d08708a007368444950019b7e09d27ffcda702693ff658c88989ff7366c4524ff99b4215d27fbcda712813fd66d385e29fe7367c4294ff19b76148a7f7cd8903f53fb66e6880e9fd736ec4424fe99b76058a7f3cdbb069d3f966e287249fc737144554fe19b3e113a7efcd9f014d3f766e285549fb737145424dbd9b7a247a7eccdbd02293f5e6d8840c9fab36c453c4fd39b6208e27e8cdb100b53f3e6cf86ba9f9b36c42fc4adf95be12da7e5cdcd15193f2660080d29f8f369c0b84fc59b9a1a1a7e1cdcd01d53f066d08aa89f7f36844684fbd9b420e4a7ddcdc5153d3ee66cf812c9f6f367c1894fb59b8a08227d9cdc50b953ec66e283dc9f5f37341bb4fad9b9a1cb27d5cdb101493ea66d8844c9f4f36c45084fa59b6209ea7d1cdcf080d3e866e789509f3f373c3bf4f9d9b8a1d027cdcdc5005d3e666cd82829f2f36c43e14f9196b623a2776cd9b132938966cd854e99a3366c3214cc99b36063a7adcdb50cc93e366da89bc9cab36d41554c919b6a1fb264acd5b0105375e6d887849e3b366c0e84cad9a7232b278dcb190a5e35fc22b81910bda3c6c44c8f1d0749323e6118c8e9eb330847ac4ec3968a2da275fcb491d7d3bc66bf8ef09e5b36c47964f2f9b563cba720cb451c81329e6d28ca69ce336ec7384f499b9a3d2269dcd9f19bd355e5e38d5699ef341c67b4e339a7638ca7abcdcd1ead3e1e6cf8f869e0336ec47a8d1d0b3538066118e009e97307c7a54f819afe3c6a654cca9082d32be6dd8b4d16a20ea4681859a9ed3308c6bf8c8e9ed72cbc6998a8a9d5305944c989249e532e246148c251c0e3ca4754847a9d1f13dc3254ccd9b7627542618ac4995b36ac03482870c09336e6a98cda997f32e42f58ba7197e0c140e54cbd9b4e216a768cda709d5397e72f87a3120608842f0861f1da232f4656882304da04fc2c98ccd092a3a3c0e54e0d9ab236941358e0c995b240c65688231ed62112728cabb193b0ebc3f14ec584ee0bec7244e218a5224943c587c89c970424089812c95a735241ea886a9ef71a9c17684b91ef62b4c5668e4a9ef738847bd4f25901621ec20e8f249d173a2c06e83a11d8a0c3464e84bf1ca218c2727ce4f12053b361d084909cbf240c72f8cc499cb2d546728c3706be026476685bb07d93396672870f127133965038ce4991b1c74716c0a919df171c7aac5670da22b86570842d1ea9338e0b58cd399a6338c7bc8cee9ca33de41a84cd39cca338a672c3d11d9b19d476681510e3a02a42e385670da233945cc8ae1085a07bc4ec80e50c122a243e6811f19a53b360a8871d0152171c2b386d115c210b40f789d901ca182454487cd198a0d440a8871d0152171c2b386d1008e1e8c7668e51063a06a41028a170a160dc2728ca671ca133960e58ae1085a07bc4ec80e50c122a243e684d319ca09b465e89031c9e0fc42164ae1808e1e8c1f88ecc996332c43d185e1174a2b841714cb199622e5c7164cb19746072a766cecd19622b445418e2c9d9b3d741714ead8e9e3ab426c4cbd9c160b8c5688a83197a32927bacf751d9a32327bacba1197a0b8a646cc8d172a38b2646cb9f039532d665a8c8c9f173dfc09f8477071a0c146584f7f9efe2b865688ad715b6105a65ecad115ae019a7c1ce231f0617aa711ce23197a2b845668f029c472b646548a529e072a0c6524ed199aa2e9c1714f5d974e3d72654cca91da203bc4c683b49da33b4447988c101dd3b4600089af076932a66548ed1000219541da4ed191e60e140774ca981de061c1da4e158fb2289c48d8e149eff2b6c56e8f7f195132c656d8add19613a8e6e682d09973382c1368ba517421c1c53689811972294a660cb9b1ef633045d384d3039537566a082f90ab933766e38a129cdb0bbc5a38419165a3c82647cdab0ced39265d38f5d0f46011c36885670b8e02a438e8bd51c920d4419d8c411272323c18689d11cda136461c8cdd0ef6375475187de9bab3754327846916fa3b42751cc41127230e466e877b17020c641f287f310ad3c86416899d005d39265e78ba716fe11a47ae87a3008e1b442b385c701521c745c189030fbe39246ea89d10c9e13647364e4997aa2f4c5e88871067629f41a887c9161e072c492867b1186030c7244cdb9b7630ac612814b1b2222127becbc117aa2f4c5e88d591b3632ac7be8465152623ac3b28ac1066a291c43586130bb6352460a8c4118ee31ca7becda51ab23d044788f4d0eda269452385db130a3052655c8430c9a3d32762cb571d893d366d28d591b363d344754e878d320eaa667ccfb16762ce46838d3319ee246c513815b16d1379e59d8b3902ba01cc6838b691a2a33da7bccb8517062dfc7bc4c9f9b4e25f265bccb7058d374e5dd8bbd0c6938a66cf827e9f132d6c6838d171f112d966e6855d16ca1cb270dcb9b15062b4417185e10f46367c5cc81cb1c3638a44bf83a6998f047c1c68477027e331c6e9838d08ee04fc64f898117322e7c5d18de7173e2e64652826d1746) (ReplayFast.packedGroup 6 0x32d2736cdab1b8a39b26f9cdab184637ca6e8ca8300ce3742676cc1f1b3e33b278fc62b1b362d1c7a18f1f11493d0660f8da51e813c3e6d28d7d1e1d407e033851112c2294c1fd901ea2d7019c28889610dde012c65a4f47983e360c7a34ec18a6a36c47604e1195ea38428b4cb310f661a1452c4e939712055c5148e92a2cf2cc407081d514b145965988a1b13b629628b1c5a513863f227f7cb170b4a0bcc7f7516187aa120c7e4515f96621b2424b8a58a2bb2e2442884df1d25456e42887f51f91456658b8851122e3fba7c8cd0903ce3e428abcd0903b63e428aacb31059a29628a9cb8906223a4a8a8cb8901763a4a8a7cb890d8e3a4a8a6c66d1f91452e58b85b91fdd452658b88311fdd451e58b810d1fdd451658b84bd1fdd337e1168d9f0f5a14bc66f4dd59a6e3752709cc1f1b4a36145e18d591b361c1428c89211c260b4a798cd591b4a14d479851439792367418d514197923674098513f97923674367513d9b96065a89dcdaf184e068a89ccdaf184e1f6a89bcb2f1b4a107a89acb2f1b4a1e5a899cb2f1b4a2a2a898caf11b3211ba897caf11b321972896cb4d1b8215e2895cda901612bfe6ce8aff11f944a669c8dab0f21449e69c8dab00d1449669c8dab0831448e5978da5151544865978da50c15447e69c8dab048d447669c8dab0c0936e66dc8c310b41446e6d58c230b1144666d58c2313a5445e6d48242a22b36ac61181c89ca7372472951139b322eec2ab51119ab236944784e399b4a38e2717cda51ab238ba887cda51ab20b4a580cda51ab2165a6d9cc291b6630cc4004b4b969636e45808a5c9aaf34141d782611aad4436033851112c21c1c80f510b9a0a21443d08d569d4f2d4c7534c9596b6055c4ba8c94a2132d6c27b861d1929441e5ad83af04be3252882cb5b10a21e7c64a510396b610ac64a510196b605a464a4ce3920607a467186990ecd39364818e4d03d13a1e4818ce31d0d39be1d38e6f083a15626f2c3a71bca03943044e9f83963a7c33d4f199e32072a792cf25039543fe0e58305071943f60e584d30ae143ee0f4890911d943e616388070cc613d265dc2c7100e1f9c65d4ce5858e198c09f4eb9863211a405f87df1d723394093857699cb219c6724eeb86323bac42b50f78632215c67283950db93a6674c8318a1eb0c641ca832c992f0fb4021883311c53b361f68351192e3b327b8c3ed0086325c3ad4e599cb20fb2730ce6107d938b61a885291c5a293c0304e8986a2010c74484909df70d4425f8ecc994332841a84c8d991a0cec1a84cef99de0a040b24f5584b63bec7aa4e4f85c620747b88e4e9d070b8c7418132a1e719ec08f8748a1e300dc33d50ef88d202fc327884c9d773aec2344ed5817e1f7c76a884c9e673ccc05f4e8b9d1617fc29450ed8f1614a275ec0811d7a2b82649c93910ae324c2f74e979d2e24e2875c93900a60262874c043097e1d6a669c0431232238a773ccd31dcd2cf63d98615167933de3d984c119ed439e3d98aa6a1cb1ecc43e4d1f8c1a0f2c68f50e38c1a044467b50e18c1a1c5a86fc60d05314376306825898e7055c4418c72988b055c2d38c449cb7055c72d4c1582ae137460a50db82ae1b8286cc157158d435e0ab8710a1ab13dc0f58c44a1a713dc0948c1495bf13dc4fe8ade9a9313dc3fe8d48a1a313dc08550cf89ee18fa866c4f706c1432e27b8794a19313dc23a50c789ee11ea862c3af078231126b9c3af011235ca861c3af0d4a2b7a860c3af01ae352285fc3af04f942f61d78816a1770ebc14d50b981c20bdc67b50b781c21bd285ac0e104812e1e50d88fb170d42ce50d896f167938ce50d85251c6542c650d86f0a15f286c1a150ad8b4a099c6b950ab8b4a213c60a4ffd8b4a1de47fe4be18b4a160c5f050a98b4a06ec6a450a78b4a212a852c5a5034d428e2d282a2a14316944db509f87aa184c639509d87aa0d747fe509b87aa20145f0509987aa20a456f509787aa157a84ac3d503f1424e1ea80f0a1230f5439c508f87aa143a846c3d508d5422e1ea8a86962b1b2413c8b14a1131b241c850878d922562842c6c90ad1420e364880ca103185c31e8b149d7f185c4ab8ebea0ff185c48d8cf6a0fb201c1528324a0f7201c23b84f4a0f3201c51c8cba9ef7294c37783fb02e93b4e52986ef1da63dea83bc85112da31ca83ac85100223112839c85113ea35ca838c8510bb63052837c851057e2f82836c8510dce3522835c851094541a642881bea0cf1dbc719506581e62e1a831c5a3170d41861a48d1ea0bf095c59e505d8a362cf282dc14f1d7d41662828ebea0af21b475f50558c1e3afa829c185162941462a48b14a09f20d467b504d8b7a33da825c07319ed41260b08c72a08f0d3463950458a4231ca821c9051889410634e8d72a07f10c46b9503d9266305281dc4011ff940e60288ffca06f07145f05035939e2f82819c08f15bd40c63398d48a05f234c51f502d94e61eda815c1fd13a140a646180c2a04f12bc1d550259212164a811c11f0719408623b813e9bcb2a246f24cb58a6e32d280fc981196b10e465a4f899b3621bc374833509122014009859109f211fc5f04f3d9b623cf27b7cf891edd3cae6e28f2a9c1f37147074df99b3637e27b5cda51ed53c866e28f209e6f371479b4f139b623c4a77ecd9f1df938ee1088e3a999b)) (q (ReplayFast.packedGroup 6 0x49ce0ae8ef91d5621dc893527195ee2c7a8fdcb0d15ee2d1c69c91fb161a2c2c57b8b471a722ca45958223224a09140aa833f2162341c8af8b3d0d7a49c28fdceed0e3e1e3453f90b5216202b4736d1271cda344c50191faa4e3280c7cd526fa49646fc8db92669d5715842e083811d5549ae9368c411dca3a542678b2d1f361b7c935526d98823b9474a85c1070249ae5ab8cd91d3149a65d38aa51d0e3c92933cbd518823ab474a8edf1dca499630f9263994239167228220a4c3492c8df8cb9161e46545ce91b721e21e648109257168e2bdc7cc525ba4b6497292fce6921fd49765d38bcf197237a474f8edf1cd1496e5a3924b237e496c3cc8ead1d41496e57b8b1ea4b331046495257974a382c5cd916b9ef62b3c56a8ad922d5495600791d4a4a733ec9234f5fa1fe3b7c73450ad97c62f9c3f886db215a3d7a927d24f1ce1494661c91ce98233a6c8648c27184a2e6c7968d4f9f9a0c8c6a750ad9882324a7afcbd519ce104c73e8bcf19722b8c5d38ee5238e2d5c7af924b237e332c5ea8ce7082639f45e78dbf1eba2b8c5d38c2b184a39c485691af234640a454a809d1936467c92790eca15b36fc6128c2b1ce22f5465c8ba71942326c81482210c3e3b7c73490ff20f62a5404e8e2d249e39dc9258ea1237d3d7e8a98113234641ec65090ff193639a48148f5f1dbd454e67384131eba2b8c6778ea92387470c650524f9b220fa4748812b21b23b2c2708d89174a360492783091256392431b9153182242b2927cd811fb23a8c63f924d8c6e39228e3c631249630e48e3524b9eba2b8c74e8c8d1936470a924cc2b184a36547f852478b1a412a856d0ad22c3342c8b05245a2b22b0480452439ab236245e1888f065645648a2918b1582434c3ea9008a37f310461c91bea4832d5472c523fa02a48f686f8876a4770a44580523998c601f48844fd99856309c7ec52379a6644da91acbd917ae41b2919ccfd1fe548c67bc8630a45f1b7c2e09066a45b3614580522ba3e641ec51e8feea4531b0480452278aa2446a912cbd317a235228b7d07b22de32ea911c99f160148865848b0f1d3e32da90fcee71dbd487663e8c872031322e6458c81203145d65ed909e9f93342c1d782b31f91486e811921b232e37a483d90f3140245d290dd0fd1e3241e45e78a01196d48663758b551d9a39647328630a42f09ac4bf907b1da52d2e75e8c9b0dd632842098e5f1cfa39e2841caf3156a2c7a800ceef203a400424d836321062d2a800ceef203a126c800521599d2451a909ce9f196d48462d8896705c23f4c73888551d61391e87e8f19179e32da570cae1001e16347234cf399e62b82906c701033225fc6c18c1724120dcc906520f86e632f2906cca71abe0ec4905cf0d1979482660b864d1b0625fc8888ec91c5146c687f91b0a3ff47fc653520799963a5a902cc9b1eaa04bc75e52038d3e3ec2900cd2f1f7147fe84c83b0a3fb34b489051fba2be02547b951f997fa2e6451b876d22222c041918d4ca3ef2f148ac51f59bd2409473491f3179e3a7a8f9d0ff1c3d47c65b98ef6a30b408c6f484bb087646128f4d0ff23d147be60b91ed9b0a38ba8f5cf1921fa2c0c65b51e99976477c83c51e79836361470651e5a0422a948788b0319c9478e5678ad523c32a0c88651df96063a7a646ce9d191a326c8eed0291cbd476e3378e32a3b338646f251d79a8e455a8eacafb1a06412a8e9c0b3201947466008bfd02463b4277fc5611dfd473e5aa8f70a39b408c8e5ce191cb9465e5cc8e23232e2b3c56a910ca39330ec31891c796aa325a8e2cc43187646fa7caccd517323a746468c9b1f2a470e81491aea37f3a5c8df51c19aa22f3c8c0ce29230246aa8dfcb551cc136f642a8dbca37b3a0c65c8cd7232a2a9458490f9179e468a816d1b7170a2e0c5bf902d1d2e43d46348c6d1d7546ee74b8e60a36f45cc5c28ccaa37346545528b11161e2c248dc91b7232d46e687f8b0f161246c28dbd07b21f246d65e790f0a367365c03e85b11fd146265a68b4f1f6a1dcc7d951b1a0f232ec5e78e9ea30f2c44587918723622c245e78cb717ae2c4487e9187231146c68cb8f18a35f0884767861f235b39ac8bc51ab9aa23f3a8d4ccb9232e41d28d3cea11d32466e8cd8de0a34b2c2465b919516222c3c8788e1f1972465c7418e9f0c3e39aa8d1d195161e43c483c907b1d3e32e48c8ce691d0646428d0cbc7179238a28cfcb8316fe46767998edd2337319c6ee5199898e39dc7505197974646225cecee71dbe39a45878b091bd2461c72e8e191e6a335c8bbd1771d3d3b4e7698b9d0dde1c1c0ba4b9d972e2e7465251959d0e21147928e692327335c8c8c61f1dbd463e73590fea31b1344297900919d638a28c5cd51183e2f146538f470eda18b48ac51899c56378a8c3cde9161e2c248119185a2ea43ca8c1cd7d222146065179140a2ff1ac423e8f56a2fb35f460b8291050a45ee8888deb1ec945e65878b09197d45de87f9175979e387a6e8cb13162232a43c782451ba145ce5c18b7f0ac23aaa8b8d17116222c3c58490ff1d3e2f645eb8bcf1e06387c715517196222c246f48cb722df2f4c5e88e2b1e0545b64228b0f21e240845888ed31ef637a46f18e9e9d6736ec6cf8eb29e2b36c46dd8f149bff2c5c6c48dfe996b019c288896114a61bbc15288610ee2) (q (ReplayFast.packedGroup 6 0x4ac465f52b39dbe39a45d390ff197e2f546508be724ae42b46db8dbf197230ac612828f133a04849588b4b238e3d542b08a3d20f6304449b86071ce233bc17c88b91e664acc71652b59d1a34b489152b39d8a0fdc80d52b194be1e645a38af71ff62ca4578911d21064aa668a904aa543492c8df9029193632846ef8ea0a4eb297c3cc8b4719722e9c87f8cbf20f63d0c5948af71ff542b6856927525424aa49578ba7204243fc7348edf0c3e08848148c9b253e4aa4581902121e22f6c5848ca125563b92957d24b237e2d5c6658cb9174e310492b8b4715ea4a543cc878d14fe3ab494d90b11d2a39a487f91ad255a41ec4a591c71d56449c68a8a411d7d4ab68588b0919f234bc75f9127195a2e3c5c352ab9882324a954d0ad24ea2d5c94f8aa52542492c8df8ccb19ca495c5a38cb9174e47cc734929b0f322bdc7cc52a79fbe4a966b88fc2a5473de47328ca0a53f2e9c7438f24a53b40a46508c9aa5434a8494e8e690442187c76f52a1a49646fc8568b5719964a74734929b13c636fc65c8ae32052326c950929f1dc94a8637592892542104c7738b4f16122d347bc91951cfa2a948d28bed17d22fbc2f6886521f2471c54a809d1f3643b48cf8dcf19c236043df8ee91832446a950d02919362d5c650927324963a848df529f9882324a578caf1174a2e6c5858223203d4a669258ea1237d33466688b371c494a6e92591bf18823ab48db8e951dbe3b9430f82212052326c6508c6b18de3bfa94ed24b237e4a7485691ad17b6339c2099275174e43fc810925717de2fa465c91f322f22d5c6df8f5d198231046158c250f324a5459c8b45253649f45208d1d1a0a340467c907b0bda487c7738f351d1a08848148c9b1d524a247728e952532336c7388e770d4622748338de0a53b3ab47505299a052326c6c184131cfa36fc27083e91ce63a447ef8ce114d64a6294dcc412536324c772529b97b63d746208ca1193640a41108f3510ca324c8e3529595ea3e6293ad27525292f865e190291936339c2098e7d1b7e2e946158ba1184a1a8c738893709c20fa48638be11d223d8c5f48bef0a32338494cce7906fa43b2784cc41192549d66208c92a4ef2e9c7438f2519ce104c6df8cb9174a2e8476f921f0c3e050c15781b9044240dc940902921b2326c650925102262a5404e8ea921da39dc6c8892b1b021acc751518f8cde4a3a94bc66909f24a02946ccb9174e43fc8d6822d20f54a568568ae31dca2d5c37584131cfa4a5477286eb082639f48568ae3251a30b494b928d185a3d7465c8ba717d208b45f78143231e3b9492591bf1942377c750518f993640a4110861f1e6a463c81482210c3e2b8c7ae91af249646fc5ab8ccb1dca36fc6608d2f0226282c54a809d22a62d2c7168ce1013e1ad42248e9b1bea436493b8dc724ea40a4110861f249646fc6658cc114be3c2494c87051fb217041c0919ca533309c61285191fa549d62b08f331dbe49d47848e8d067e2d0c8728f6aa52f46948d68ca11cd2326c81482210c3e3b7a94ad1c709f246948d68e691dbe187c1109029193632849399290a52712146a29066a523492c75091bea51f33e457e9054a27f2dcc833525999f609128decd1520a93c266608c2b184a364493a8feb1ace3f6492591bf1b9e0e047518ea112563c227ecd12716863b7c746528d9dca1bac2098e7d1b7e2b8c6158c25251a08848148c9b1fb22f6c5f4822d17de32848de8113152a454c92c90ec9fb34a34110902919363b9485686eb082639f457191a519422d5c939924b1d4246fa852cba719363b9437584131cfa2b8c8d28ca11d0e3c946358c2f249646fc5ab8ccb1b7e32e46158c2517364a040898a95013a3aa48768edd1ce213841f490a51d223f646708309227d49ce6378c6b25163a62946cee5215a187c9448c9b20522e9c30f90271e4a3b948568dbf19722e946158ba1184a397c9468143055e4a0408991531ce22f84270528d8c3e2e9c7728cb9251a2fa41168bef24e6463a946ce5f1dca2b8c7ae91af1b8a42b46df8c27174a30ac5d08c25206a426c74d821307d2404c738813d22a616fc5a585191fa54a2e9418de0a35b32e46f48ba7250d4a269448bdb235a3282944ccb91bd22e9c76f8e69250f3a7c58191f2a50b3b74799928396f63772940caa521f241ec93fcb0321e149f657e8a4120a949ae2e0838124db37746ec518fa31e41ea939cae31eba46bc72f8dbf185630940898a9522a638b492cce7119c2498674883e8a15b2f5458b8be7215a498423f832b24f639a492c8c41192549667729259249646fc8148c9b1942377c75052598442187c76f5261a15a2f3c93090ad17aa3d745d392591dca328464d90290442187c79a925b24ae3d7c810527b99722e9c62090ff197e41ec93d917919ce104c73e8dbf1eba31040898a0b013a49cc93c8b4b1cf23b941108e951e6a3ab4697926d14be278c9359128a4e7492c8df8f5d198230ac61292731882324a939cee516ae32848a98b4b1996326c7389029126e088474d861f1e6a3b7c697927324ee371c7b58e8d12423ccc8cc856114be449a93dcc93238d49e6620927919263b9293cd1791eba33046138c2b184a32848a98c9b1ce240a449b82211d36187c79a8edf16863a3428c87051fa549de6138c251fae13cc7e65275984e309438289211fad) (ReplayFast.packedGroup 6 0x326c81482211e6a17b483d92b7238e263c54a8b4b1c5a304404f8ce0a5572f6c95ecca11dbe49d664d92750c3d406e8148c9b254626748e352bb9e12492c8df8ccb2522493c58b8b03160a2c248568db71b7e4a7c7ae8cb9174a30ac6128e0b257646b48788e6920424a6c7bd8af5203640a495e8c9b1dce4a2280dc2211cbe3cd465089c1250233e482a8dc1051e2d2c60889371ce21fdc67752bb97b62194722cca11c8a3cd293ad02904413c26948924f16062c148568db71b7e4a7c5528ba5188230ac6128e0b1dca399474a8ce71d5a104c73e8f091dca3994948924f162e2c0c856929f24ea39a476f921f0c3e219411090f12576406a93acee51cca339c2099291249e2c5c58290ad1b7e3d745d38ba51c1643fc8d6902110ca3dec79a927504413c26928898f018e3c247348edf243e187c11090291cf2326c9558be917de17b46088937013e33848768733134e2a5473b8ea920fa36447bd8feb15ea341482a52aba53e2e9470590f1204226747bd4f09a15a493c5828ba7174a382c87f9021133a3dea80dd02124ad4a465ab929099b304847aa5291a522088430f924f1612336472f8ca1215a406c78491c725562c5c6db85d31eaa3a9476f8e689d4b36fc6138c29235a4a345f48bef17d62a5480b8e2d051a3a946705291a49e2c2466c9029193632849399290a0373364955924f162e2c2427c91ad1cd23b7c30f82212052326c6509273252133667848ee4a52f4a7c94b8cb8a557492c8df924f160a42b45d28e0b2556336480d82210c3e497c7bd91bd249e2c249558cd9215a406c72f8ca1162e088430f925f1c3a2d2c5828e0b174a3dec6db8dbf02423d5485191ad1dbe39a28ded1c7035a031c8de8ead1d414ae66e085b120aa340467750a3984e30a46128b9b17de2fac8514e1da49e2c148568ba51c160a3c7bd525f974e408476f925ea0371bac209924b237e332c5818b05161236fc94f8ba51c1640a464d8ca117b630b46178c6b18de43c477f90211ef60a3c80d91c7035a031c8de501b95ea36dc61581f7237a41546e78d012036387473a4cd9a556493c58b8b05161242b46db8dbf174e309c5d28c411852382c74a92a31d5a326c3cc815d2052088430f8edf1cd243fc8d6902119b22fbc5f58f7b168e2bd41478b4b256a21bc6fe90171eaa26d47fd52b59982309c6128fd31f9a29ac6e392b4a5574aac77251bd94be2d1c57a91bd224d33666208e951d5a297c74c8b0519722e94705902120f63dec67c8d2f168e2bd482a9127195a2e3c66c524fa53e2a9465c8ae3249e339495c8b5724d2498c77286eb082639f493c8f39173949e6927929f154a339495c8cb9174e47cc7348b5724d249e49318ee5249646fc5ab8ca124e63a8293ccc9b2052088430f8ede9e73050c8d2526399722e9c8f98e6916ae4a7c5528c411ef2399474a8edf19ce3a6493b921f0c3e104c6ee82af037208845bd90f92052378464d8ca124a2044c5f0cbe11d5149a694f8aa5249e339495c8cb9174e47cc73490ad249646fc7ae8ae319964a6c52f8f091dca1bac2098e7d24d2498c8d791a5045a13e474390f9238e34bc089809d131e06b48939153233e39e45a18e6f0bea3ce2931d2691e123b9465c8ba7249e47cc7348ca1193640a4110861f1dbd4ace0598f1ca4d3492c8df92731d41493e5ea8f5d1972493c7729269249e3b945f38bd5215a4acc23f832b238e263c9318ddf2521498e6508b4b19364afa934d2692572033c79a8b9d24c54afe0d690290442187c95f8ead14be3b7c7349278a57f492c75091bea49f310464952799b5636fc65c8ba721fe41ec697811324f2449a934cba7204243fc7348dbf18822f545e78be717c649a4743921f1e4a1fc436d90f120fa2c3c76f861f044240a464d8ca11dca2d5c9288e9502262a5404e924f1ced4ae665c8ba7215a4acc92b92b923e64afc9508ee5257236fc8148c9b25123b9c95e899d238d4afe110861f1dbe39a295ed02919361bac2098e7d1b6e2b8c43289c107c646946508c2d185e406c3038c11051e2d2a950ccb9174e4ae48f98e691ef2399476f921f0c3e08848148c9b19424aec4ce9250a577339c2098e7d1b6e36fc5d28ba110ca270481a8c11051e39e295cd2b71eba4ae47728bd5197240a464d8ca1173a1fc44ce91c6a573088479a87f1133a471a927cbd519ce104c6158c2519363aa492790eca56f310464952b396ae4a7c55292b3256e3392959ccb9174e4acc8f98e692572492c8df8ccb19722e9c95991f31cd24a6c70f925725764a84772902919362f6c6508ddf24963a848df52bba53e4ac487852b98442187c76f52b798822f5494f9021179e43c45878ba721fe39a476f861f044240a464d8ca119263b926a7cbeb17de40a477286eb082639f46db8c27185230945cd828f133a048473c8d4f238d4a8692591bf199632e45d392b323e639a494d8e1f24ae4a847328f7919722e9c8f98e691dbe187c1109029193632846738413215a36fc93acbeb17de40a473e8db7184e30a46128b9b051e26740908e7924a2353e77090a39296405c0ca828d21463abc6a78fd2a543495c94f92b121e14ace92b924b237e332c7ae8ae325662f549508ee51882324a959c221235e187c95990ad18823b9474a8edf1d5a39a493a8a3d133a4942959d2b318823a5476f8ead1cd2))))) (q (q (q (ReplayFast.packedGroup 6 0x3fe65868b0b049e429495b824496672ccc65c8ba71ff247cc734924b237e428c5ed8ea11ec23b7a851cb570dd6104c73e8ae3234a428c92591bf24e63a82851cca1193640a4110861f1dbd469e92591bf070217048d3526b98de49aa95ad273257949be20485b11ce149665868b0b214a091467d9200a54743fc83d4ff996662f5492591bf1ff239a47508ddf25793fe67fc8db7254611742e9924b237e2ccc608832b17ca2f9c65c8ba7184e30a4612917921fe32fc9448b4b20f646f47aa8ea11d5a093c92c8c1b016636d478e51c38dd6104c7ae8ae31eaa3b848e14db58eca2b046fe8e031b6a218c46f8c651c913fe69518b3317aa493c7fc8e6924de278c7228ca1193640a4110861f1dbd3fe692591bf16ae4a8c5998c11019e2e74195924f1c160e042e091a69c1732e45d390ff20f634bc65f9179214e2cb489391291f762ce42678b27023a1af441f8ef721be1b7c7058e32a14f055485886bd1f763e7434f86df1ded4a8e608847f1882324c8e34b2d99722e9c87f8cbf20f62cb46979128a4b32c345858c11249e33043828f871d1a071c92c8ea4966731046498ee4a55f3c8c7e04f0999fe415293bd2731d4130466088c4124ee2c247848bdb1942326c81482210c3e497c92b92af10ca2ccc4ce8c93238d2cce93b8b0918223c245ed8ca1193640a4110861f24be495c65c8ba71dbe39a487f92af0bda41ec927924b237e2ccc7568ea096672c1c5828799049e4a546688f8716664a8a957cba71e1249dc5848c1117b6328464d90290442187c76f8e6921fe2c5c92f925717d62fbc57e924f1972309c6148b9d255e2d1c6db899d02420a3c7aa8b4b202e065414690a71d5e3fe464d90290442187c76f8afd1882252c8e38e951d5a057495a8d4f19e53fe67fc907b214633e469784091f7233bc3ec87f71d7d353e68087f720a93c2693b8c1116062e9c65c8de91d3e39a45848f092052088430f8edea5472b941224f09a49646fc5ab8c9b194249cc75050d99b2204ac86c8fc2a4ef3044927924b237e32e45d38e1d24ae49dc5ed8bcf23e639a45ab8ccb24ea4a6c4f18f0919722e9c93b8bcf23e639a492591bf16ae332c94d8c1124ea387492b86eb082639f4927929f154a4a8c4ce828f238e252c87c8d2f1dbe187c11090291cf2353c2048f3b1d514a8e5a38cb9174e2f3c8f98e69249646fc5ab8ccb25361e6457b8f989e133c248e3899d1c8a328464d90290442187c76f529989fa3bba93bcc111c3a495c57b924f253e492c8df8cb9174e49dc4ce92991822387492b9277133a2bdc94f924b237e32e49518b57199649d494d91c7247a492c8df8b5719964a6c1278799168e493c94f8cb917aa28f48de90f124ba41ec30f82212052326c6508b1116263fec9008f8715ca496291ece1f256243c2951cb4715ee38749278cb9174e310473490ff23e632fc9518e69256232fa951cead1d2a471c51e907b254634bc5948b25223a48f47c352a39ff63c7c0318b2721be3e1a94ccb9d2532267457b924f19722e9c62087f10db6471c74a92a31d5a326c12790290442187c76f8e6921fe32fc83d8b0b161a496a94cd1f31c3e39a48788b5716162c3466592752536471c12789c12502496e7c381c7048a33ec55a904aa37b2f548de5277a4ee40a4110861f1dbe304470e925724b6493c65c8ba71cd243fc8f98cbf0db641ec9348ead24963a848df52779822387492b925b24ee493c92591bf19364a245ab8e6919964a6c4f18e45194249cc94c4e45969e2d347da5277a49e4a7c92591bf19722e9c93b924f253e492c8df8cb925464a245ab91c71cd2332c4e087f125364a0470f8799049e39148785277993640a4110861f24ee2d5c8e38ccb13821fc494091f31c3e39a4878929b24d31e641278e44a4ef493c65c8ba718823a547568799049e3b7c73490ff23e632fc36d9276a4b730445ce8c111c3a495c57b8c111c3a495c5a3924b237e496c7348b5719964a6c3cc8f98a4b7304470e925719722e9c8bc91f317aa328464d90290442187c92d528999722e9c8bc91f317aa32825cecf5d19723b9c79a8b9d044240a464d8ca117aa4a2293ad2a324ea3b7a70ed29f154a2e9c8108ce521fe2f545e78e6921e246f658792bc9d4b34cc7dc4ce199f249f26f5d11b1bd648ea608cee51882324a80dd10f1d6e375a728ce511fe9382e68e8fb6a56f33ec5f0cafb248d42960e38f86a57731946f05277a0f639166688b251f0d42b60e382449e77093c67e8f3a9e1332e45d38bcf10ca47cc90f8e68a52333f4900524f9eba493c58492911e1242b47228b5724ee3c24948924f162e4aea93bd24b237e332c9278b17235a39a494d9277215a3c24948924f162e2c2494f8cb92052326c9448ca125463b9c61691c7055e42948c79280a4ef088430f8ede9c8b2f6c0a18e44a15b3c24948924f162e2c2494f8cb918823b945ab8e651d2a339c74c8413257649448568e691dbe49dc90f861f1bba050c157822116f64a048148de102262f82856d0ad249e2c5c9488f091dca4aec92880c718823a54756928f25194aee0dc84f9243e39a48d64f0996ae493c58490ad1e124aec95b8e69255639a45818b05253e2e9470590f120423dec80d82210c3e3b7a95bd2bb1e124a449278b17161242b46db8dbf1eba32e45d390ff235a2f6c5f48bef1942) (ReplayFast.packedGroup 6 0x39a48bc91f318361b0457e92b91bf240343b28ac11bee399c8ba8e030a2a0194431921d1816026a980cc27184a4c02593cddf256937be6f79110a4cb110c7ae525fa53e2a94672925f16124992571d24b237e4ac496086eb082639f457191a5235a39a495a8ea0a52b495c5a39294a57330b465092b8a5f7239471652b1a5624bec9608b9d164e2d5c92591bf24ce492c8df8dcf1d42278c52f92c1162e38744ce9257178211747ae88971b6e2f3c5ea8ddf1a8a2cb465092b52592326c73492bf1f61499e7568ea0964f2d5c92591bf164e499c9608b9d25f64ac492591bf1b9e2f3c5968ea0964f3ab47504b2d94be4b0465c8de9174e377c74c8e77256a4b5c6988e691bc244a474f8c67165948be5b9922ea4cf4b045ce92fb2562499c5e08dc51b9e2c5c92591bf1d42377c5938d45256a4b247055267a4ce4ac697d92c125622e72762c4091e6d4ac66208b5725623b1464991c6a5632d5c9608b171c3a310492b92b1168e3a546e891c69d8b2f146e78bcf17aa4b04599924b237e32e46f48cc11cba2e9c7628dd1068a3a845a18ead1bbe39dc1278a5f19424ad46988c9b1cd23a34894902921fe3a7c10682210c3e38d46bb82911e8e3d0483d870524b23d726e8cdcf249646fc7628ea11d5a39dc52f8d31224d4bee5ab92faa317223c8c54dff9aa203b45e28bd525822ccc5718c29184a209c1a29159228a37fc3c990c71b7e21a411983652032381c7ae91531c9227544a291c31f4a475412e89731ba238b2980c8691fa547ee7648ca6a5f7492c8df92fb1d4149ee8de8e9e9c1739a47058cb9174e43fc83d8b1717aa4b0493d811313f6454a972d2e522a5499e9608b171c3a2e7492b899d15ee492c8df8ccb179e32e46f48ba724ce2d1c3cc8f98a4cf46dc9338eab1cd247ec74f4f5d8dd6104c73e8f5d15c639e48d78b4aa4b3110c92c52fba5822c5c70e8bd5173a2ccc6138c29184a4bec6db8bc5260235144ce85d324ae470c0598c1b1b6a4032980cbc51b6e4b046ef8bcf174e32e46f492b51cd23a7c87f8ead049e2ccc6148c2525624c0498191c6a5f7377c96092b51cd23ab45ce8b331852309497d90ad1782466c5938d45260e35449648fef1cee0aa496b92baa5f74b046ef8bcf174e32e46f492b51cd23a7c87f8ead049e2ccc6148c2525f62f0498091c7068a4c0a958cbcf174e32e46f48ddf25824ad47348e9f1d5a2c5c70e92b124ad4c1e6e28b1717aa4b045ce927b1c1535167568bd5086e27ec6f0915316e63512964cd511d5a4b045ea8b33185230947f782a909c2218c66d8b4118ca454c6f08d459a8a48ba593cbc1179e2e9c65c8de91bbe4b0495a8e691d3e3ab44f18bd516661cac28c91c316960ba47cd8fbb09fa36fc3589305a2a64b9473b519b9d320e042e0919aa15b2f3c5d38cb91bd2377c96092b51cd23a7c7568b171c3a4ac492b5303904e4c0c73b90ad20f64c146988bc114be093c5ea92c116662dcc0118d3d20ce44a42428b2722a635546ff8dbf1f0d4c166f08e071e520aa46b88feea15b377c756824f174e4b0495a8e6921fe2f3c65c8de91d3e2f041a28827260639dc5ea8b33185230946a88dff1fde08cc15491531c0e218c6a08de11682008c8565303904e0d145e08bd525822ccc65c8c41260641ec697930525ca37fc7ee91531ace35c4682896325923ee47948c73125622e471653059b7e4962981cd51066637fa980cc4119254bfe5a18d2d19594bf6660888f1d1a2d0c6968b68a5f72f3c5d38cb91bd2377c96092b51cd23a7c7568799162e387492b8b4724e14be64138bc51bfd4bde6b39158a5eb0a147b2528b9d321acc31b928aa5e74b5c6f0524d8d664932596c4cf1bb93ec65968fb0a5774aec43152f18d464922977cf5120114bb667491aaa5cf32e450585bf25ce41ea7b1cd951ec61a8c863914ea5d736348ae52e9a13a0e92973ccdb1d514b966aa89fb25b24b8e7f784e09c7b38f464752e1933a495a96fcdfb22914b761748fb4a5b743c481052d78dbe2dcc54b92d6a5b330ac6128d551b223faa968d2d11d314b5e69e906697272e4c73b52d598361b04278900d1fc64b4e6fb8514972732e483d8cf917254b4617d827725154b3e0208d9522a1353e57e8d4ea52b4a5492b52cd9bda4462965c9d51e094b266ff8fdd1ae2092473f8ea29ae73f246b952c79be63f72962cd55020637fa961c86906aa3cf2960cee51882324a92dd25b1d314a8625a9046a4f33ba47f78d67191d498e60c8c8ea4b711142a2928a972734dc7dc526b95ee0a3c7cc5297a54a3f3a856c48520cd493e863914498234a3460c8fdd22320bac2a88e48a51b11142a28e48a14735f46474b339666428c9468e69249646fc5ab8ccb24ea30449278b9d0372471c94d8b17215a33e493e524fa49646fc599928d1cd22d5c665929b049e493c94b8cf924014a5e59990a3251a39a493a8b1718224a5c8e38b3321464a34734924b237e2d5c665926b2536278c52f924f24fa290468e8d151f6244a48938ea117262ce474c922f233549766338de0a51b2ccc58b8c11249646fc8d6928d09f23cec91eccf924fa3ab47504f3b9882324c8e34f618a323c72851cc4119263b928eed1c31dc24772935cb091dbe187c110902919363284635926aa15b4a7c65c8143055e4a02752cb0d16163a947c38cfb2159)) (q (ReplayFast.packedGroup 6 0x32e47b4911920f615447528e49022631947b19152a49f4b245998c29184a35446bf8f2f1c9231dc63c924f10c53ffe9648c2118464b045998cb9174e35f46478f651e5e3df46ffc88f0e0a37fa978cba71cd243fc9588bc117aa278c9648c2125822ccc65c862d0e5614648ee8f5d05d24a7c83d8d511afe45647f7875d09c23da47978dcf1c923eec9788c0a9bff41ec7ae929f94163fe2944d2c1251246b47348b2724963a848df52759a664482944d2b125824a247349275238e4b24946929f258246f48788bc1162e093c6108b33197230a46128b9b068a209c6ff92c724f237cc80c907b1b7e0aa42628e071c92322c64291190eba2aec8ac90bb193a359c6828d5f22863ee47ff8d2919c53ca67a8914ea5132c5c9608cb91bd22e9c8bc90ff1d3e4a2464d90290442187c96092b117aa093c9648b3319723104794800d0eba3ba46fa851525f62f045998c411aa245644138c93238d4bee83d927f1d2a471c1a2928d104e3f7480c8dbf098a4bea794d2c9256230845998c411e524b048de92b117822c5c12792c918422ccc65c8cc118822e4c96492b118422ccc6208f6924b6324c8e34b93a0f62e4c96492b11842308c9608b33198239745d38d7d1eca323c7978e371efa49342c387051cee49947c34b939d1a3a946df8b9318820d1464991c69727324c5c991c69e533a548e3928d2232323c2a88f28a4ff3d4496091bd25622f0458b824f259230845998cc1188249fc7ae851919861c147468ea51b7e3b14649924d2556471a794cd691e5239225c9d28d2557209c96353059b7e4ac45e08bd525822ccc2218837260949fe5ea92c11ff236fc22188371cee4b6696c91529e4334d43ee9122a5634b049588f211c3a267492b4e1d974e408470e927f21fe2c249558e68a43b02747dc4f21a49646fc79092c1249646fc90e8b271d414876960921d17b62f3c958924b237e4b2465c8ba71cd243fc8f98d4f148249f48a9928f1a0a41ec7c0875d1bea336c97892f31d413c867568ea0a4bf33fc2c68cbf99ee4162676cfa504ba38b2979d2f31ced487692591bf243a4b0492591bf19da4b0492591bf197e39a45938ea0997f4b2495892c124fe495c65f924d1b9e2f144f1924b237e32e46f48ba721fe3a7c92f8f2113c61e6492591bf19a23a845958b931ced3c867ae8f2125821e645ea855b238613a46684f219e421a7c7508e991cee377496b925c99db46b47348b271d4148767568ea09f9b45643b64af19d4a3a328eec6eb08264772790cb331e423eec6e08dbf1d8a45125c9c6b11f7532fe960924b237e32fc7348b271d4132fe5e28bd513c61e64960927f25922ccc65c8de919822e9c87f8e9f237a32fc7468c191afa323c006875d1d36497c8ac8dc113f618b48a98b930f32275466891d515e12e4e7ae8b931972309c61289211f9a36fc372926920f52e4e7628dbf1f6a2cac6684fd98eba34148ac525f97aa4b0465c8d551aa2454c83d811324d1302e2df9152a5634b049588c0b17b62f3c92f8fd924ad302e6208c0b1926471a605d2c12562492c8df8c0b1d422c9c7344c0ba59246b49468c0a9d8b309c61e8c2518723a6c8678fcd1e5a0c8c80352e1a4b63a82958d2b125c2310476292c9249646fc5c9925b1d413b1664991c6a5c34b8492591bf1d8a4b2492591bf243a496c7504ec59d5a3a82970d1c71882324a7eccdb717b64b046208af7051e04847ae91c31fb2492c8df92e102762f3c5ed92c1249646fc7628e69164e3a82970cead1d413f6664991c6a34f2c249554ec5a5822ccc65c8ba722f247cc95c8d4f1d8a454a94acc93238d4ac6756924b1d4246fa5c9d2c1249646fc5c98b271d412e4e9608bdb179e497c92b8af7049e4b24599924b237e32e45d38c2b184a39a48bc90ff23e64ae46a78ea1183206448a991190eba37d47388dbf0f0208cc5c9511396264aaa605cdb71882324c60591c6a197456419b4cbf968a49c2596d2df1ed1487692591bf258248743cc924b237e4b0458b8b2d197e39a45938ea0a43b46b47348b271d412cb65ea92c124fe495c60592c1115a2cb2605c827178a2c5c9648b33185230945cd8c1924f237cc15488632032302c6328e490aa2251490e9119001a432c866911301352cb68e184e919a14bee97d8f86a4ff4a7c810927f1c3937e64478f4ca5932d5c964924b237e4b046fc8b271d4137e66fc8b2d24fa33e468a8d051a9e29045848a5f0f324ac49608b9d166632e46608ba71cd243fc8d6902120f62f6c6508c9b2052088430f92951b362f0c36091a71fb24b84676845d19e54b2692591bf1d5a3a8282bd0571e6f459485952e19b36278c52f8f9d1fb236fc6765295a5c24a526fcd2b12582492c8df8cb9174e47cc7348b271d412c4658892aa965b492c8df8b2d1d5a3a8279dd0b120ad2cb6960924b237e2cb47348b271d412cb659692b11e7632e45d391f31a9e4b048d68bdb22a643fc0fb928f20f64af48109179122a36dc5998df9257208cc92b8f37024204ec8e151dba3b6415a571cd2f22394af65ed92bc965b492c8df8b2d2562310457192c924ce324c8e352c9a5824ac45718bdb24be1e645ce925715ee2d1c7cc4b2d9d5a3a826a2c7f71a023afa68dcd1b2165499e960924b237e37e45938ea0a57b45e495e4df9868a2f0c9608b3319722e9c6208c29184a) (q (ReplayFast.packedGroup 6 0x3cca992cb0b26054c8e28c8cc2a5df4bbc006532198a6394a98fcc630d26325298ec5c5176a3f4298dd07d1efe3b3c98ccf47232e473483d4f479e8e41e298bcd3b176a3f4a98acbab1fc14c4e58182210c3e3b7c7348f8b1d9e4972855cbfb18862ffc6bf8c231b6a35445e286db261a3cbc98890471fde01348555311978a10dc632930f982a4522986cbc517f62ffc611800d0eba434c026915895bf04bc1448adea6171c0493f4ce39a06338a984cc191afe0a143808f6525773c5c71453078db62f146a88c191afe308c6ac864d1f621db47028ec724ca456455d84371e5e4112599c2210c3e409c8108ce5239a3b3c66a8f8b1e4a2cca8adcd0b22b542b609782892131472e8e58f8ea607386472e90f29b6b389c7c752599bd23d1e8e590fc9ba3305c705c97f0c9a329a7d8c97f194d4afe72f8cb11eea1db4763906f147a35445e28827228949767138f18a38738646f252ab8752412a932cc5f18b241c25c9ca83203d4bee6a982331f9d338e1d4907e982304ec3238fe5040640ea927d1c518863ab474a8b5723923aac665527f86f232f2787cb9912fe3c3a7fcc15d2096448c6d68dc71fa947ee4bf8c170a5e19348fd8d3aa543340c9504fe59fc60c9c7f24f5b84ba3d6a982cead05aa2ddc7778d411ced4a7e18a90989d4b2dd45bc90609fff06846ee52a1875241fc0ad8b68a5ab1b045e18c1b068a40346fb851525aa4a847ee4ceda1f2465c8d84f8f996e408c87e8e1f232d37e66c18df8981f44743b9911ea5cb1eb460d8d83195548ae60d8d211a5a383474651bda3c638aa675c22d0f5a337c6759008a34f2f3c67291a719e239a47c58ece973732c47ba8f7f1d9e3e0c7698b9b1bd22c1470c8f7b1cba32945cc90fc97373dfc7678f831da62f3c70f902315e23972769d1e31da54b66713918695e32f3c70c8ce51efe3b3a94acd51178a4b046d08827251a2cb2605c43722b1492e92591bf18164a547348b5715e24b647724af1964e3a826ffc6a924ad4b666208c929817492c8df8cb91bd22e9c6058e1d24ae4b64605924b237e32e46f48ba71bfe302c92591bf15e2387492b92c109762e745818b0f15ee368465c8ba7185230945cd8bd5237a2f14413928d1cd243fc83d8d7f1aa248ac8ac82a909c228dc0c5875d25ca323c8a98b3f181e30744318db712ce22b47ae8f8f23ba2c7c4ea91ab00c636fc1b290e119d92bc68d68e6916ae2c9c7504dff9d3e39a45ab8b271d414b6696c92c1188220b464991c6a5b33a7c7348b57164e3a828eac00f23a9302e7728c4119254a569608cb91bd22e9c87f8e9f204216d492b4b33a1e246f473452c993aa16fc7d352b196e2455a972cc2b184a040c1198e70a5832d5c960526797e23f82960d24b237e4b049338b271d413b1661086c11f0237b48065267a49646fc9338ead1d41499e9338cb91d8a2f3c5d38e6923e6290487f92e525624b24599928f252a41ea933d24b237e499c7568ea0a49b357c65e52679d8a2f3c9588c4124ce324c8e3529598421b047c0800d1ea22f0c80652f39afe3e0478b8f0aa56b223c88752e5a49646fc96092e5164e3a82972d2e51d8a39a465c8bcf174e47cc95a90ff20f633e492591bf24fa3ab475052b59d8a2f3c5ed92c92582492c8df8cb9174e4b943168ea11d5a377c95a8e6923e63e046a7927d0eba454c6828df519b6492497951d796e2475a972d2b125ca3ab47628bcf1882499c94a52e5a4963a848df4ec5a49646fc9608ec5235a39a45938ea0a51339cc7854ec5a49646fc76292c125124b9422e8f5d25622f046db92c918422ccc92591bf197237a46608ba7049e49347508ddf256a39a487f8e9f20f6302c006875d1ea237d466192d91bfe2bc2605ccb925624a246db92c125ca11747ae924d174e492c8df8ea11bbe4ad473490ff20f637a474f824f259230846608c0b1ffe3a92762cead1d413a9673b8e8d013a3a92972d2e52582492c8df8ec51cd22c9c7504ec5a5624a246db92c1249646fc65c8de9174e43fc74f8ec5258236dc958924b237e32e4620821123ba3a8464991c7253e41ec9828ff89d8b3d74926907b1d8a00343ae8df524fe3a82762d2c11eba46f412792b1259230845998cc1174e3b146df8ea51d1a35f49278c8e9d8b4b249588c2118164b047ae8b3318823b143038c111926471a972cead24963a848df524d97824b246108b331aa235fc1aa8e0919864a349268ac103da45646fd90db25c938266108f6906aa382294fd2c9251a2f046108b331ed200347a891d2a5b336fc96c8ec4a49f30846118d7d0e0a3d947978f7ca5cb3cbc63c8fa0a5b32f546df811325b1302e9648b331b0249346474f639f4e3eac2c6888704894a2692591bf25123ab47505289a49646fc9609289235a39a45938ea0a5e31b347b75289a582492c8df9289164e3a82944d2b117822f5494489e3049e4b2461092c1166632e46f48cc1174e2e6c73490ff1d3e4bc47b1800d0eba3d44864900d198602cc8ee82e91bfe3a34605907b1a963a946df811325ca3b1297acd7525e9302e5e08bd525822ccc6a8835522b23d746e089fb18163ed26ffd2c11bfe32e27b1cba71cd243fc5e08bd5049e4b2461092c1197233046158c251ffe3a347b1924d249e41ec94f8ea51eba36fc0898ec522a624dc4fd8e709ec72f5496492c11666) (ReplayFast.packedGroup 6 0x386472e90fd1bd246f46528f031f064c4c78c8cb71b122f1486b92b716964e7c8e18d59182e193429a92051da6210c28c8f1d158249946494b759ef239946508c9b20523dd465882210c3e3b7c7348f8b1d9e386472e90fd1bd246f47818cfb1a0e3294201939718be316c62c8ccb16ea2de45be8ddb256e2d2c9cd8bcf08ae3e3c5a490611a5e34cc7278de518323b043268b3508814e9622b8627183614645e18f1d03da37ec5608765193640a4110861f1dbe39a47c58ecf1c3239745e78f8f19f62bec8ea904b19de36b4417928f1402393c6118e011aca359c6b4926527461a8c84f53a3958237d43b290931cc73fc47318fe8a74333ec57d86a9209620bc82a52058a6a4adc127879919f62bec2da904b266e36b455a8e4d24d238946bb8dbf09d244447aa92051c86156c2468fd2a73f093c3cc8bc5193640a47ba8cb1237a3c0c67d8afb194a3b3c7c18d3323aa412c7a28cef1b7e27ec6aa939d1da6306c42186270a323c749228013019e3abc7278b431ff14e765a29082a1af3bfc5c48dda966b399c1d8539b993640a47ba8cb121fa37a48de8ca51d9e4c4c78c8cb71b122f149cd8bc502ba1e6464d90291eea32c48de8f0319f62bec6838ca51d9e3e0c699906123aa412c59a8d3919de420c8908e4f13f635547698da31832033c8a4884321ae11029cdd1c31ab2305c326853520e21db42a188751d8244443dd8d77222d4e6660f81431afa3cba9cbc74f1d293ca6794900ea72b35b48ac5393865608b48d253919b1235445e2930ea5f3354497c538f976a3f5a9c6c26f05de484a9c5c4bb0876484a9c4ce871e493a3e7479016a34b46948ca91e51efd450e71a8e37211b42347869142a70f2fec5ff8d8b270b31948385233906e48ca962c5b11b12355499a92c522964c443c9909f18fe3f6a657c837195d3ce60678f38a6ab2ff4763934926a9351e7dc89ed2029407680e8d231a8e39846318693004e4402877cb8521de43d29c1cf210fba42bc02e81671f553ae66818eb8a703228c7ef537f9d1a4df66c18c170c9a44448fd8ec7234a228c8d54fe79d623f9a9bdcdbf1936104c1be85bf21da3aa45328d531fbd338e671815b16d146d65e2882725d938ae32691109e2f14bc7c08f171a754bb66a892ed228d488636d85ed24414b6e787930723494dc674386eb082639f48b88ca117b62f745ef8f03237a4dc458193790c3e3a0c7bf8f2525b54dc65ea8ce526e23dfc741861ea37b46f456c8e2aa2e32c24587919522e239a476f861f1d063dfc81091b519c94de66f4937316122c0c76f8ca11cd22f6c74f5377a1223c3484c8ff518aa44ea861c627178624f4861537596aa3982877c56117062dfc76a8c6721dd4cfe60d933ea6e74dc46508b0f1dbe39a48bb537197aa39ac8f9536f97860d149b2876520194dae9b6922117b22f5c9b5536d97a62f449b5d1bd19493b0632693489e2714d47898ec123514b7e67d8f6525be1d7475c9369a66a3aa29b3cd7d18322f645eb8191237a3d94652800d0c9a3b1c9a4527f91623e647da90b501593ae61d48caf1ffb42e403c4db9a052326c2098e7d1cf236e42098e7d1cf240a464d8dbf1ffa43b49b182010eba446422285451d7136e67f98ab921da151c7fec21f0bce3ff28bbd1771bd13ff65eb886526ca3ff420d89eb0f7e3f6c6de85b11b713b6e5e288270fe20fdc8ac87931db54a862a29150a2db34cc5688e7d234a2f4499a916d1d522bcc950536188ae30647b28abb193a003486683a50eba461c72e902919363a748168cd326ca43b49b18ff31b3a2ae471a936124fe31942a284b51ac245729b2c21f0bce42729b1cdbf1bea41ac8148c9b082643b475888b91d5216c473a536188ae0fbc1bc909d1de613c483b4f2b978a30647b28abb193a1d748c38e5d170a308c74e902b205a334c413896722b235b46af926521d643d47958dbf0a8e3fcc8768d9d157249fc71a535f8bce4ba296fcbc519363a74505883719a63aa441387f11e46355496f52e990ca4ba47914f2b978a2e0c5bf88270fe23cac96384451d754d7696c8ca11c4e33129adca0b16954abe4968abb255e3d92990c8090e564c848195359a6b21f626f7cbc30a321c146f78f1ca6b328044d68b5725594d5e69483a320294d565fe8b991d8e43246a69182a69335f49a4529f951e4a7a9a9cbc30a32189c42a900d205f37c47e94ddb9d5a15842018e951bb640bc6348c6d17023aea9a8ca9b1c5e4d3e72191009e2315847884d1f96ea2de468f534598364d129a6c82708fe4bda9a4d3492305483e6008bfd241d4d2e888934986462c0297bccc31e824bdc56053479b7e20dc9628ceea68714649a1530d978a36245fd8c4317fe35544fd930d1fde4c447979046a68b033c85d53439afa1c147a050bb98022ff45cc82851aea4bd455d90bb193a450e7688cbd0182450a9a0ccef24231024908533f84d635f4655533d8bce3c749698fdaa67719346ac8bc3183614643138f1d1582004c0f68e051c1a38e46b19265034a009c62253399a663b0a99bcd290b0e405299acbc51aaa27ec8ac53339226161c91f50c38a32215478e90c3002548fe697923f22394cc67e888551c594cbe0ae9122a6530abc9949008a65b2c0c9898e19232e39748798de8a6572f0c1a2866919854ca67a88d7f001a3d92993cdd90046)))) (q (q (ReplayFast.packedGroup 6 0x3b1c7988e2f004e4312789cc170c9a3ec4721848d07621db42ad90ad00523c4a8b2cc1722214ef69de8b471a72163414792d915f6341c5668f990e3e1e3453f90b120fe34548b28cad21662dcc5ab8ef6a5e3163457d8b7125e12df67ba8cb1210e46f47818ad11d9e472c72f92d919422bec5be8d691afe393c9e28da11e6d4f169718cef001e340c82692d9159e2b3479b84bb16292df67ba8cb1210e46f46528f0315a23b3c72f8b7d1c9e4ef479b52e3978a35444fd92e31c2d3cde5a38d3925b22bec6838acd1e6e34e457d8d07159a1c7c3c68a7f2162457c7b98b7305e241fc68a8cad16ae2e1a79bcf991ff62ad42db93c12786447468a8f37209d4f0e594925ca783055419f915f16792df68e581731b624b6465086db16fa4efc0ad91cb0db605cc6a893072612470c7268d271d852df65e28b7ca77f2bec0078d0320fd438603190e11f494ef625d8f191c32397264bca3d192d4e163b693852775325e43491b49f2312ec88e4b7d99de33cc976512d8db635fc5e2858d001e2d2c6778cf302e64bb2843c2210c3e409c7929259154a3b3c5998f7e9e8f2b345688ecf1e8e4eb47698ad11d9e421c70c8e5ca7732bec6838acd05e2420c3c6916521653a9e2c68cf6a7673e1c7d28fb904ba34a457f508795a23b3c9d88f7519624eb48de8ca525b232348158e5f19f62bec5678b750c623c647c791c30b6a36245e28d590c9a305c8438d59178a36246508cfb15f629fc031907f21be36b42c6800f266e2d2c6778e4d0a6a27ec6aa8d7722221db48358df524ca41dc6ca93b4a10f48fc59c8b471c9e35f48438c171ab22f146c48ca1159e36b455a858d001e33445a58cef09d23b044fd8d551eaa1db47218e050ab641ac6fa9265091a41247898d952765421e82690e319ee42e48438a71002e194c99b8e4d050a3a9c1428d7d182e35645e28d8920561584760876d1c863814932848d157641dc88d863716ae4ee469b8f331dd643aa753cb4b051e33446cc84e9164a3a9c80a8f870a7a345c5058837225a2e245be8eff277638bc6e38f91192e43347798eeb21d5325e0068f23208a30dc64b53bb8eda38149329048a77316d47a290151b7e2c947898db71c4948fe60b864d0b6a33ec5688ecf15f6341c92192711ff6420c5a585b71b322ca4592904f19ee48fc3298e4f266e40547608e4d1a220ec414290b31cce4ede5988272a76b3fa49d9cff10c763ac29d8d25d275f2d146998cfb15f616d49d78d330f1a42bc76153af9ff64e745928cf70ca640529d6cad11d9e49629d5c2f120fd4ea682f8ef916d12de6116852f1836019422b8d8325ca19347068c090762399c84e8c870c694c1667f8dbf19e61b943fb800f260940e63cc8afd20713a9689e8ff4a073415446e8f98a4872bdc1478b1ea74f04842748eec96eb2dd46368c929c370cac6a88c211ef23992788cd791e2139966bf8f2e9ef32f14006875d1ea245643168cc296eb376c5ba8f791cca328464d90290442187c6588f751dbe39a47c58ecf1f06386472e90fd1bd246f47818ca51c362f3c7c793a71da62f0c11692431ef239946508c9b2052088430f8edf1cd23e2c7678e19183608b43d68bc308ae40240f68dfb1f02393c6758e5d179e3e3c67f8b491a0e376c81c8ea516862de49d48d5323aa33ba9d4cdbf158208b43d68bc319fe2d2457d8d071bb60b548c68d631aca35a46c393a915f60bc482553a9a0ba2cc4838870b009a31949d1928519de35043fb800f1ddd490e9728de49c373de47328ca1193640a4110861f1dbe39a47c58ecf1c323dd46588e5d21fa37a48de8f0315f63e0c6ed8a5f0f323c6470d8b3f1836306460b8ed31c9e470c25d8d2d2735386e7bc8e651942326c81482210c3e3b7c7348f8b1d9e386472e90fd262632dc5e28b751aa2362478c8f75196237a48de8f0315f6341c6528f831bb61e6470d8bc51aa23de47328ca1193640a47ba8cb1237a32947818ddb24862bec6ed815d0f324e748258d151d85490e76987ad10860cac92289fb23aa33ba70dd1c31ab219349838e1b1c9e1db47028d3924ca41dc6328437207a490c5988ed3168e41742db8b1ea74f33fc57d8f791cca328464d902923aa412c923882f169633cc82a81731b4210ec830cf171c9d4e6e7fd8b292239435e6df86e51dde35049424b799996100a81cc2210c3e3b7c7348f8b1d9e349c6968e4d1c9e1914778520586561eb46a8914522b23d440c5900f23c72ec471452ed93f64bb2788c7011c51376e6ed8b7d1e212dd67bc8e651942326c81482210c3e32c47ba8b7518da3b7c7348f8b1d9e3e0c70c8e5d21fa37a483c91bd1e06329457d8cfb1d2a3ab495b8b4b23c62f3c22b8f8f27423b4c60d8bc30c4e146478e876503da3d447338dfb240a306c03284571b4228047278f5918fe31f49cf9038a40b4154417904aa73f2ecc50451e3849e326c8148f75196243f46f491bd1e0633ec6528ecf1f06478c9898f19196e2f149cf91c3182e193429a92051da6210c28c8f1d1bde2b040098d211afa35dc7578e4f1c9a3c4c48985871b7e3eda5bacf791cca328464d90290442187c6588f751dbe39a47c58ecf1f06386472e90fd1bd241e48de8f03194a2dd45bc8bcf1f1e435c95b93a116964e947694b799ef239946508c9b20523dd465882210c3e3b7c7348f8b1d9e) (ReplayFast.packedGroup 6 0x2f0c5688ecf1cbe472c6a88c1b1086491480484370eca004c733908f19d23c449ca9117213e392e62f8c5b01354e567338d7f1c522ecc84f93db98be316c22053e395a23b3c19591caa7bf1bac2098e7d15a23a0c30f90271e4a2a9498d8f471eea32c484391bd194a3b3c72f8b7527be4f8c5e188431836472c6c492d9194232349ed939502123c6470c8e5ca72b4e545e1933f238634cc4218c1b19f6392c6778d55266a27ec922875d0c4e4bd45a58e4d1c2a4cda9cacf191c3239729edd3db1f920d14413900d15824e5493253dba7b63ab46698ea11d2d4f8e72793df1e8e3dd46589087237a32945688ecf1086306c8e58d891786397c9ec91c304d64d6c65590091ace1d949228437213d4f864218c1b17863564135864d04e6150c73390710eca261478e50a79a5e2d0c8904eab8fb248029eccb4327b1392e67d8e4b277e1f629edcbc3068a209c8068ac103da45646fd8d67191e151483b50e59ae245629eccd33239633ec96c8afb1c32397478c93311696163483f815b16d14f7e7a38f751962421c8de8ca515a23b3c4218c1b239636245e192d9191a2dd46d080cf08fe393c69793df1f924d6c8e18b4327b22d5c69c8cfb21ca418a9efcad11e8e3b3c8e580cf1c9e11fc5f38da1210e4b647ba8cb1237a32945ab93df191a40ac7a38d2f27b6470c875826b1086306c5e193dd1dd63bfc76b8eab18ca133c89490a71e3a4f5c56081ed1c1a479c86d8d691f4645729efcf191c3239729adcc5b18be356432692650a8611029eccd3915f6341c56693d8a14f36dc28c935b214d4f767568cd31d423a5a9edcd2f1a7233ec6468afb1a0e2b345a190e51dae481c83193d996e617049ec506395f6341c5668ef720ca418c826916705e22cf29ecd3c1224d481e9038cd2a1cb2d0c69790e525fd48566a89309104e48529e2cd7d27894f5e70280131edf210c78e4fc9986e39ea671c8432015396e0cc8d7726954cc63138d33178233ec650851926462b0400993351d5e33bc9df815b0fb2448c7a28dc71b7e22e499850e5867e43945b452ef9842210c97792f49e8f3d1c5848e5b2052326c6508c6b1dfe2c246508c71191a40ac5ab8eeb21d5396e9898f46a5134a2427053d18b1a49ac976d0e300c52d060ad8b68a61305cc4348d3a98272ecc5d88272a55f35f49a48e05255d3afe67f8afd197e3e6453f907f105e3afa65fccff15fa07dc55a8cbe9e8f3d1c8148c9b18263d1c8148c9b26ba3a7437584131cfa2b345688afb1d06187c9bc8ed326122c6c5a78b0f169a461c8b991a5205a3b7c6c4936d1cd23a7c5a090791aa22f149768e7d234a2f1430f8edf230e2c3c7348e9f20f2362472e8b8519363a74815817325423a346ac864d182e329c3b692651dd643aa976ce7925da0a3c5e28d5117a2362464d8e9d205a2e145c18b7f15f640ac5a292f1279239849e88f99186e356c87590f51d7610dc6c9915922923fbc8a3875d09c2396c79a8d2d0a72338c6698fc91d514bb67468d591b0625fc983864d182e3cd46538b470eda3b1c9dd88a3086e45646d08a3d19a64dec93f53099e8e40a464d8ca118d62d5c77f9029193632846388e9d20563bac8754c13a6e24e269c48aa49f9308cc8d94e5b9afe306497a8fc91cb54a860b98bc51aa2187c57d8c9b1d3a2d149e493d12542304c0b98bc51aa235fc9848e351a4e4ce49764c139e6a304c6db899d024216dc6698ee110d2209c0979159066e3f4c7e886931b8e3dbc7304c139a5a2d1464d8e9d15f64f447cc93390a723aa466992e31ad2325a99cd3bf02b63b0a9e4cb4515f62b3438f878d14fe457c85793c920fe345476153c9a15e2bec68382f1279242ca9a7ceb91d514f466d08a3d1f32267466952a195f62ad49508da11f314bb6754895325d94a8664d8e9d001e0efc7548e611b2e4b8a5a0d02919363a7437584131cfa2b44741861f1dbe40b48b99187170a2e0c5bf8b53169a2c3c58d8afb26ba33ec5e28b41178a33ec566902919361bac2098e7d15a23a0c30f937926da36249ae8e9d254233ec57d902919363a7453f93d1277e41fc59f8b45168e3aa46d683bf1d1a3cd47308ec11b2e318c9a752a1a54233ec57d8c9b1d3a2d149e98da11306334c99c862b18263cd299cccfb20fe056c99c52a19d1a4f5460b8d5920563b043b692651dd643aa5a0ce79051e163483f90e319ee29fc538868b0a7a32bc59c8b4116e23aa49e98e611aaa27ec6d0862b130630dc6cb8fef22963cd466992a1213d4f5679a862b168e4f4e57d8acb1ff63e640908ab522624214826534f804e4d3a609cc9b1d3a36b400783bf1d5239846aa8409020630dc6cb8fe909c204ac7f78c731826151474953d199f62bec8148c9b1d3a40ac73e878d14fe42bc9df907f1d5236b42c683bf1aaa39e47308c371b2e4f2c8758e8d21ea009c75d808d18c23254347812b27694f3e5328dbca79b12cc4d38fb49e0f40a47548e7d1e0e39e27a1c5b51a722d1c58f8ffb0b6e2ca49e08f42a79734cc5b44f479eea32c484391bd1e062b347698f47210e3dd465891bd1e062b4476792d9194a397c5be8b4b2796472c98391c3168a4f342c68afb0f1a29fc857907f1a2a3b0a9e6d2431e32386472e53cba77a393a9e4cd1116d14f1e01390429e6f26747764f319d8e3cc4717802721a94f167b2800d1576)) (q (ReplayFast.packedGroup 6 0x2704770927726f63e946d79033202e00a421e8e70a70b360c5668bdd12fe35646d0935d15f6341c3cc86eb082639f465091a51b122f1436d8f350c9a305c69c8b4722224e14598905d0b6e3e629e6c2e909fa4f347da90ed1b7e4f3a93bcc7119a62d5c93b8e969d1f36848148acd0c3e4de45ee935d15f61e6437584131cfa3a3c30f815d1cfa461c8d28edf0db63a347208f349d1f32845ea8c2d185e30c46198cc51dbe3a345a291d51d7e3fec7cc93d91b3213a46db828f1dc239e4783812f1d1e24da8becacd204e1bac2098e7d15a23a0c30f937917ba4d747678e3f22fa2f0c97b8e3f0dd6104c73e8ad11d06409c9ae8ecf22fa2f0c566861f26f22f746de8c1f04d637c41358c1f17862b4456791a52346362495b8e791086193428c935b1e3a2b040098e051c72069401391a89be332845ea8c711dbe39a48f488430c9a4adc9f18e78a5ef39d460f826b25ee2f546388edf1cd247a4421864d256e40249e38e78a5ef2b349bc8bdd1cea09ac60f8bc315a21bac2098e7d194246948d18d89256e39e4421864d0a324c8c9ad92f70eca10dc84f4e7597862b349bc8bdd15f62b3c12786eb082639f473a8bc320522b4473e91a523464adc73c8c1b0c4e4c8c8ea9369158139d66508bd5185a30c46198c71198a3b7c7348e8d23d2306c4218d3319f64adc8ea904b1cf236b4313851926461d945608e031bea218c73a8c631b7e46a47f98d9d253d4f8e28c93e29b7b3684566861f26f22f749ae824f0dd6104c73e8dbd1b422f0c30f8afb15a2461c8d18f391dbe4adc79a8e8d1cf2306c42186270a323c746f893e89b7b32845ea8c2d185e30c46628edf1cd23a348f48d3319f64adc8ea90151a8e3ee473c8d9d21da36fc6de92611ce945f6566861f26f22f749ae8afb049e1e6437584131cfa3b4c8be861f26f22b347698bdd26ba2bec12787990dd6104c73e8da11e8e2f546628e5d1dbe39a48f48cfb256e4e8473c904b27b2420c9ce9337167e2d1c7468e35272a3cd27a3cda120522b3430f937917ba4d7456887990dd6104c73e8ca1161e461c8d291a31dbe36245f18bc517ce33ec95b92551cf23aa49e982e1167e2d145a38e8d1e6a35647a3517da7aa32845ea8cc51cba3b7c73491e919f64adc9d08e7920964f6484185b5273a4cdc5a38e8d1c6a3cd429a917ca7ab40a430f8ad10f3239f45879187234a468c76f8cfb256e495473c8ea9266a1db48968e8d0a6a305c326918327a944b60ae8b4527954e563268285255d4fae54d89b120e94f6665b8e6b1d3d4a266d890291d524a247834be5969a2d446df89531e023aa2813cc9b20524c4c5688ecf1eea32c49d691bd194a472c37584131cfa3a0c30f90271e4a2a9472f8be5263635449ec8bc10f5a0cac60d8843201249143b280131ea210dc733908f19d23c449f58d5127294fae88b8e4b20894f6664d902926262b4476791cb0dd6104c73e8e830c3e409c7928aa517ca4c6c6a88d891eea32c49d691bd194a397c5668e3f1da62f149ec93eb23964b6464d90291cbe2bec0ae912d260e470c5a2904b1a2a2da29f5ce4f27d6470c6ac8c170c9a3ec4605c76d18164eea9f5c15d1c814f669898ad11d9e472c5e28d891eea32c49d691bd194a397c57d8d071c7e297c3cc8da10db6393c69c8b4727b2470c6ac8c170c9a3ec49c28b3120ba0bc49f553ed851e3e629f5ca5f0f323fec82593c31a2a44729eccd2d1ff64f0c88e4be5993640a49898ad11d9e4b646468f7519624eb48de8ca52396397c57d8acd1c7e093c5ba8cfb256e2d2c5f28ed31782189c28c8c1b10863c743b28ac10026399c84790951c0a4f64067933523aa33ba9ecce4f1a5e4f6464d902915a2393c28c9313275a3b3c60d8f75196246f4652862723962f044218f1d00263abc7028ac11b1236849f491c30c9a4d6c71c81a5004e41d29ecd33527b233bc8e1864d1cb638e497b9117034a009c4138a091cf6394c0bb8113215a36747db53e99a5e33ec1278b43240236fc7fc4be599f6326c8148f7519624c4c9d691bd194a2b4476791cb15f61e6492a8cef20962f949d88ab5266a470c3b68c171d82393c3158b471f312f9667d8afb209636b49898ad11d9e472c6aa8d891eea32c49d691bd194a397c3cc8da117ce2f949d88ab523863e646ac8c17168e393c7a3cec10eda4eec8358df51b2a398a71fce3f16ae3d1a71fd38926e2326c81493131eea32c484392d3a37a3c0a7a3cf471612323481592d3194231ac6388eff1dd643aa969cf47193640a4989505f99fe2d2457d8d07159a163492f90e31406455482f517b983609ac3268d7d22f53d1e7a38b5725a640a464d8e9d26ea40ac87591731dd5436e4218bc318361eb480481ed21b6004c7578ce91bee31c463585191f421b9471f8d3b20862ed432b8fd0a5a73d1c8148c9b19422d5c6388e9d205643ac6358eff1dd53f6e3d6886901d23f6c9698ce2a7cf35c48a84b41a0fe2d025efcd2f19f640ac8758acf16864f7c7dc90151b7e02746ce90ef253e38fc8d44bdd8dd6104c73e936d234a32845ee8bdf27cb46f46524e159d924dea9f1cf1d278f004c6fb8e051c7206949e34ea799f62bec75353df9a6626b48578b68a6eb40b461b93749c8b33ec57d8db70a3239e42c68a0b217202b47224f479e8e3dd46589087237a32949ef93e30f5a) (q (ReplayFast.packedGroup 6 0x3a846164acba12633fc6468afb20f2486c9f48acb1d024d0490890e319de1fdc82d4e819a5a405c76b8b691d024bfa86ecde50c9a38e49ed81a5004e311257fcebd15fe306c5e184d1032245ec6f290dd214d2bfe7278aff1bca30c490d905e95ff163467f8afb1a5a413c8578b68a14f3a3c83c50dd95f6163467f904f215e34cc5b44f3b9d5a3a82565cd2d19fe2bec5658a41197e3cec86e90df1df240546a390a713f22bfa9d9cab91fe54d4e67f8afb197e024c86f90e31f72351c6d68dbf26a638b279dcf3b223944c657d826f1482497a80bcfc9202d35b61168d651ada46328bdc191028645ea65fc0931482416a616cfc91d2e334a830ce3f15a23b3c5e78f8f1c323972747c7ad265130c611692e4a6831634007934116952e6e71f8bd917ae4eb48de8ca515a23b3c9ae92d91d0e3c9455291a715f62e6c6188e8f19fe4e8470c924723aa412c72e8b4b105e43f482a90791b4210ec679817320c13a3e71f8ad11d9e2f3c7c78e191cb930c671f93ad15a23b3c5ec8bd7237a32947438f25154a469c5cd8561186238647478dfd168a2d1c6168de49d1f38fc5688ecf1862386472e90fd1d0e3c9455291a7173633fc5ec8bd7275a46f4652845726ba326c96c8c8d15f62b2c58c8bcf17b62dd474790791d7e32fc59f8b45168e37947278d7d032244c40c88bd917ae46f4652864d08ae2b3429a936726922fa41d88e67212a4a7c8568e53141144c675e858d1d4e497c83f86190ca629041b58a7f118a389489893b307a638b410f935f1d5a334c7e48ea11d2d37f62978ad11d9e386467f845726ba326c57d8acb16323afc6d087b10876393c6bf8f0f1f02064460c8de5001a2aec8668ce91c9637f40ad836b14fe231486d8f811576327467481911afe14bc96c8c8d02e64c247148f1716ae357c372920726162da47ed8f32a1b73af4147858d199244c430d85df1f2d405e5ab92069fb734ac7264c2d9e1e393a617cacb06d6231471d9130986338fc5688ecf179e3e3c70c8e5c986733ec8254dfd95f64efc83f8cef0b1a354c6798fe0a7a32bec9e8513b96de3e5a98bd02b21d6151477f8b571dd546966be8c1d1eca4ba40068bb31d8e460a747d0fd1f1e1aa483c517d979e3afc7c78af11cb938fe71f9087a7124dc464d90291eea32c49898f03210e46f29f6cafb27d92f765b8905ca78b30749e250279b8e375a71fc6eb082639f45688e830c3e2bec5668e3f0df2409c9ae93791d9e2f748be8e8f1da61eb45e191a5198a397476f8c1b10864c5c97290091d1a004c0f68ce91bf644ec8be8acd204e1bac2098e7d15a23a0c30f937917ba3a3c76987ad1c7e4d7476791a5198a3b7c4218bc318364c5c80481ed1bf62b046fa87651bfa4b947468e691cba30cc6188c2f185a2f5474e8db11fb6405c78390db1ed23cd45a18d2d27264e3493b539394be353c88e939327b144ee73c92471a0a343468a8f111c6a44ec5a18f351afe3d947148da91b3a29947c981b521d944ee57d92471a2a05745b453178dd6104c73e8ad11d06187c8139379159a3a3c7698bdd1c7e4d74767917d234a331476f8843183630c46168bc30f5a40a41578f35262e1bac2098e7d15a23a0c813935d22fa187c9bc8acd1d1e3b4c1578f351b422f7471f8ecf234a331476f8843183639746198c31185e30b45ea8bc30f5a297c6d885191e3a1d9456080131bfa37d470290171e0e48ac6a793d9272644745a18e8d0c9a3d2a98bce79262e3a346c1864d1c1a1db41d88e051d6a37d47338f0d211e424484a80131e3a1cac21e8ee1227636dc3348da117aa3a744f18d4f27b249dc2df84fd25b944ee7548d531ce23fc401481831ac24264990913b141231547fb9116a62f05745a18d2d16d14e4e84a8e671b52083471a870106f24a7c7298a08a34b2f0c566937917ba1eb48148afb05aa1bac2098e7d19422d445a691a52726354460d884320124914009862d06b227ec6748eaf1d52003c6818f01248e36fc98b8e789d1f45f4568902726ba3b3c8148acd0dd6104c73e8e830c3e4de45ee8afb1c7e1e647478f0b12fe360c6058bd518d6193460b8ca71c8638147638a431576228c7d08e3f0dd6104c73e8ad11d06187c813935d1d9e45f47478f0b159a4de45ee8c0b12fe30c46168d8323aa4a227d0ce79248e47546828cff1d523f3c9ec814b0466490c5a38f351f42323a80bc12f0512156c80b4c0b92fe356437584131cfa32848d28d891aa22f143268c171816329a785cacd26f22f7457d815d0f321bac2098e7d1e1640a457d849f082639f45a68b53230e469476f8e8d23aa3aa49718e79051e16346f3853c9e1732845ea8c2d1862331476f8e8d168a475478590291d5236c40b982e112a63c1c944893709c2348474d8e73224634ec6e3938e9e1739e4923924319fe4f62971d335031605cc9718d691e153a3e8148acd0c3e4de45ee935d1d3a2bec07687990dd6104c73e8da11d1e25fc6c1938517aa30b46178c311866193460b91110eda0ec47638eb51bea37f445193cf1d1e305c6c18acd0c3e4de45ee897f0c9a44441d88e910eda37d46388c31185e30b45ea8da120524d7474e8afb159e278c3cc86eb082636c47898f071dc2353c09093d9274e2d1c79a89c1279a49da9e7ce79051e16349238e2523aa3e6467f8d991d522d1c9ec8f3509d2) (ReplayFast.packedGroup 6 0x328476f91871d3a45ec7008e8d1a424f7c83092111cc24d8285ccf351a7234bc88492111d52003c8ea90b921c6413c816807922aa42cc80e8ccf1d193c066768ceb1b7e254c754800f1e0135b673c8d6d170a40ac57d925322e64dd477590ea9adb33b4297822d0f5a33ac6b68c31201236fc7468ac1002607b475c8ce91bf63aa47c08d530306052c1198f351c5243b46968d6324ca43ac9b3845d23124e0c4f190eea6cf30b48db815d16d139868ea8ea897bf2bec9f48bdea213461c5bf910920c23a3295dc1911de235fc95d52db8f1a42bc5b44d199c7e1bac2098e7d15a23a0c30f8bdb173640a464d8ca11dbe39a45c18ddd17b22f5c9bc91bd194a461c5bf8b53169a2c245a7935d1d0e3c945528afb159a2c645e78b751a322ce459f8b45168e3a3479a92db19da33ec73081911afa2f645eb91bd194a193422b8c9b1d3a104c29a8ec126ce1db41d88e051b422fa44328e67213242b455d9109141236bc42a8ee1223626746e490ed1b9e3e3454a8fbb21ce0c02730d12d1cf1346671f8bdb173640a464d8ca1230e1bac2098e7d15a23a0c30f8edf16ea3a1c7928aa517b22f5c9bc91bd194a39a49ae8d191e6a39847468c170c9a34e422b8b0916322f3c9d48ced0a5e25fc6c18fb107623b1c84c88a31b5e404471f8bdb173640a464d8ca11d3a40ac5ba8e871e4a2a9437584131cfa2b44741861f26f2461c76f8bd917ae46f46528e6926ba346479a8e611d1a305c326845716322f3c58493a919da3ec41d88e6727b643ac76388a30a5e25fc3b68d83170637745c28b7f15f63bf48848de70f3245cc77550119cf20a3c2c690111a0a48247ef8da11b7e43849f6512d851e163485c87770a7940462c6828f08ae14bc326897f182e3ec41d890991b5e2bec9d590b91f32103c6d08fa51b7e47ea884d0171cf637646318693004e3aee6c99104a7572bec6838acd27554ea669c8afb1a0e2b3467d93a927571c7c3c68a7f22be4eac8594e61961240a464d8e9d15f62c645e784131cfa36949e48d2d275233b48198d051a063aa46f38e6119363a7475d894b26713aee61691b702ba2da2730ce7925e239041198e6102ba2da287ac43d1fd139862d88b8517062dfc815902d26ea398487590f5186a318c8d98d9700fa3aec49b812b1d26433c88482772021390661691b702ba39026f3c99d0a723e62819cd2d279240a464d8e9d15f62c6473e93d31b4214e483093391cf20a3c6178cc8a67314bc0b993091146062c74d906b1bea484499c8ea8a75333ec31593d29a332f645eb91bd194a115c37584131cfa2b44741861f17b640a464d8ca11dbe39a48c38b4d16122d4474e902b15f6341c58c8bcf0322306468c8bd917ae46f465286eb082639f45688e830c3e2f6c8148c9b19423b7c8c38b8516a62d3c74e902b15f633ec5a08e8d27522f645eb91bd194a193460c819108ae2b3458c85351d824d9c1d88eb51b422fa4733903327a642b45048daf0e3e3b846e4908902423e329d4ce7924a645cc9ba8eeb21d53466676852f1e1e17b46bf8f811d1a003455d93c9219a33a472590eb1ffa39e4147858d199230bc68c8d051a2a340c7148fe11d522eb46df8183029609cc8768b3127064ea46f390ee985f163457d907f0bbe30ba7fecf81157633a46bf85ed0a5e2bec0b992f31e2e38a47548dbf1a0a003c7fe4b4199f62f6c8148c9b19423a7457d8b190dd6104c73e93c91a664f7c9e98da1130641845a08d3319f62f6c8148c9b19421bac2098e7d15a23a0c30f912d26c12d0673c858d16814d864b38db11832064422b91871cba2e145c18b7f17b64d846c08d751b7238d2830cc2d236e05745b44f019a063ff67fe8f0097372bec5688e3f16322f5c5ec8bdb16ea3b3c96c935d191a326c9d691bd194a2e6c268906119fe386472e90fd1786306c57f8fc915fe2e6c71f93ad15a23b3c60d8bc320c2386472e90fd17b22f5c8de8ca509a24b649ae8b750c4e146478e8765002607b47338e05214e2f645eb91bd194a134460d86271786146478e81ed1bf61d947338c8d17b606440a18ec51c02392c7ac90791a424d4c9d2854518e54e965ed8c2d274a3cea853ce4f1686379432693db1c7206940138c449f933af47e4858d18362f0c67f84d115f6064492390e319ee194c65f90a69f93393c5a18de504d630c483c921b1a5e4adc753925f2262194c6e092011a8e36fc7168fc909f20d1499e4fc99f924f7265fce1922f637940a1819118362f0c26892d9191a2f6c6998cbf21ba0d149b7900d1c5a07b41e98dfb1fe64bd455c8e4ca1bb3ab47508c2c95ff2e6c71f93ad15a23b3c5e190611c32397487e8bd917ae46f4652935d19362c6457f8b9b1c7e4eb45688ecf18362f0c8308e191cba43f45ec8bd7237a329426892d926ba2dd431385191e3a1d9400981ed1cce381486e8bd917ae46f465284d11836189c5e185191e3a07b46fd80131d5e2b046fa8765212633fc96c8c8d26ba2bec5ed819102864bbc7c08e011c9a41e4690935315964d04908936f19ee33bc716865311724eca565cbdb185a4e947568ea0a1bb393c86e84d11836189c5e185191e3a004c7578ce9158237d43b28db119fe2d246468afb1a0e2c646968acb0a5e08b4675930519e64c2437287f71d0209bc93e8d4520b6144c68f912725fe131c76a90f69d03)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27ec4218c1b199a4c6c9298b4b0c4e4bb48e193318c9a4f8a666cbc10f5a0cac92250c5a10e35b464d902926262b4476791cb275a2b349d88ed317823dd465891bd194a4e246368b75218a35b464d9029210e4eb456693b11da62b447678c1b1eea32c48de8ca510864c4c8e58bc1271233348438c9b25da3af42c68d6d20524eb456693b11da62b447678f75196246f4652931323962bec67d8ea71a6641fc329814102b60dac9988b4316d14cc66998c9b2052393c9988cef106e3d147dc900508ba177c9644ccda6361eb46a8832b1c36491472789fb168634b467793bf02b62da2862d1c3218a326c5e090291eea32c49d691bd194a2b447678843183609ac32693e31d7a4cfc727856125b2323467d8ea70ca61a2c8138cab2012359c6c28ac122b24cd46e0882719de333441b8f3316fa4802862d31b15c70cac9724b7d82ee405a813cead1b4211fc9008a0b1d4230b299fcbc1019e4cfa998c551019e306c4218bc11aaa27ec99a92450a861d745d68a0918fa4462976cd6d193640a484393ad159a4ec47698ad11d9e306c7ba8cb1237a3294421931323962f049c48c6d0c4e146478e8ac1002607b46fb8ce91d5e4bb46b68c9b2052421c9d68acd27623b4c5688ecf18363dd465891bd194a189c421931323962f0428c8f1d25b22bec6378cfb1a664cc460d862710862f0428c8f1d03da37ec0098eaf0eca399c56080cf0aa23cbc99a91191ace33bc63e9159277e28241ac815b1b462edc8139136a663393c5a18e191cba3c649988be317ce2df44898d390eca3c340098c9b20524eb45688ecf1eea32c48de8ca515f6341c5668c6d1b5a003c1788cef27824e8c5718d691ac2365c6d4820d218a39345478a211da12df683f815b16d14bb698d8d510656386c8ac92e31c9e0d646778b431a5a4efc0ad91231b8e375c5da83151c52410c6b4931e976326745d853b1a10e35b464d902926262b44767938927624c6c9768ebd1eea32c49d691bd194a2df49de8e4e97633a846164b7da3960a3c57d8c6f0db64c1c60c91c31cca2d143ae933519de340c9df8a7f248630bc66453b1a10e326c9768ebd0b1a40a47ba8cb11ada4eb48de8ca515a23b3c57d8acf159a4c4c67d8ea720fe29fc9d891c316fa1934329828f25b2154460c8d7d20a64b6463785b5266e38947268d9909d22c947aa8f8711be0f4c5048e2d113602d449e8c9d1fe92df67278b470c5649aa976cc9b20524c4c9c492ed16fa4c6a976cc9b2052421c5688ecf25da386472e52ed9e32421c67d8c9b20523dd46588d6d275a46f46528ad11d9e4b6457d93af23864bb460b864d0b6a15447608d7d1c7e0ec47028d9917620a247868abb1eaa446c63d81211fea3894726806321be4cda976ce4f1a722d1c9dc92ed247d38fe60b864d0aa23b046be83b11c0a399c55d8a0918fa446a6b6cd6d1c7e40a464d9371232a2a9271fce3f17ae2f646b68f03237a3a1c7928aa5234e3dfc7679258973735c47144d6d9ada38fc37584131cfa2b44741861f173640a464d9379159a34647698bc317b6328476f8e6917b22f5c8de8ca5230e2e145848e9d20564d747438f25154a2bec58c8bcf217235b471f86eb082639f45688e830c3e2e6c8148c9b26f22b3468c8ed31786306c5ec8bd7237a329422b8bdb19423b7c734918716124d747438f25154a2c645e78b750c4e146478e81ed1bf63c047468b431de233ec22b8c1b0c4e2f0c28c8f1d03da37ec0098eaf158237d43b290931cce2d345a78c9b1d3a2bec5688e7d16863cd479c81912232392c6e78e8f19363a749088e61262d3a3e747937513c6412c55a8f9b017a3eca9bad02b21d62e148b98eea9d1f30b46ef8ea09de33cd467681911de142e673c90b91786306c22b861f1dbe39a45848b19179e2d0c79a81911d1e2e1464d8e9d20562bec929917326ea3bac8754e8f9d1e33b285cce8d186233b4929917326ea3bac8754f0188ae306c3138bc30a323c740098e050eca399c0f6864d1c724f6c0d28027188935b671f86eb082639f45688e830c3e2e6c8148c9b26f22b3468c8ed31786306c5ec8bd7237a329422b8bdb19423b7c734918716123a74815935d1d0e3c945528afb16322f3c5ba8d6d1c7e1bac2098e7d15a23a0c30f8b9b2052326c9bc8acd1a323b4c5e18c1b17b22f5c8de8ca508ae2f6c6508edf1cd22d345848b511d0e3c945528afb16322f3c7808e3f0dd6104c73e8ad11d06187c5cd902919364de45668d191da62f645eb91bd194a115c60d86271786146478e80131d5e1d945608bdb19422e0c6ee8edf230e4d7474e8b7521722f645eb91bd194a115c60d86271786146478e80131d5e1d9484a8e6715822e0c6ee861f1dbe461c6d084f917d22fb40a1929f1c963cd4697910917be3a343268a09215a394a85cd0b9267633ec0f68dfb0eca399c60d8457230e2bec5ed819122f638047258e8d1ace35a469093e903da36b40078ea927461a8c63953e9a09e42bc5b4533b9e6a4cec0bb8afb27d24dd45ef533ba6763a3285cccfb08ae306c3138bc30a323c740098eaf158237d43b290931bee1bac2098e7d15a23a0c30f8bdb2052326c6508edf230e2d345a8935d1d3a2bec6838acd217233ec22b8c1b0c4e2f0c28c8f1d03da37ec0098eaf158237d43b290930dd6104c73e8ad11d06187c5ed90291936) (ReplayFast.packedGroup 6 0x48848dc8cfb16823a3471f8b4f1cf22ce48964bb19e6a2d1c9d491b912962ec25a0cd6d18de3db465086eb082639f48ca8aa522e22b44741861f1dbe4f645898b0926e639a49b5935d1d9e2dd45a28b40a78b4f646b68c6f1eda328458986eb082639f48ca8aa522e22c245688e830c3e4dcc76f8e6926d64d74767902915f631b474e902b21d6229c9e28d7d183a39e4797828f001a1d7455d8ec719d238bc6e393eb21de46e4297897f1c5234ec6a98dbf269d43be2c68afb19f6494c83f90ef06d6110c7d34bb19bbe2e145d88f990f3245cc7754b4fa7b22fb46d086eb082639f46b68c6f1eda32848ca8aa522e22b44741861f1dbe39a45898b0926e64dac9ae8ecf15f6377c5a68b4f1d3a31b45ba92211afa219460e91b919f64f4473c8f31001a2ec488d90871f3147d660f88430c9a4f1c80453d99eda1bac2098e7d1ada31bc6509195154a45c45688e830c3e2c3c58493d916264dcc76f8e6926d64d747679029230e47d44218c1b234647d46b68c6f1eda328437584131cfa4654552917115a23a0c30f8edf230e306c5898b0926e639a49b58843161e4f645e0935d1d9e40a46368caf0dd6104c73e8d6d18de3db46509195154a45c467d91f515a23a0c30f8edf230e306c5898b0926e639a49b58843161e4f645e0935d1d9e2bec6368e9d205643ac5ba8f391e6a409c9ae86eb082639f45688f391e6a34bc30f8b0f16124f6423f8be717c6368467d8d9f1dbe306c58993731cd24dac4218bc120523a746d28b4327be41846de92011c8a3aac04e8a0b1d5243bc73c82e11b22189c9d18f1ca04f3a34135864d27c639e49298ea70ca6409a657ccaf1b3e31bc650861f18da3a7481590eb170a369473a91731dd532be746826b0c9a40249f18ac11cf24cd47538ea90d1632ba8d1d1a30f5a354470d8ae3199a3cd474689fb168634b475493bf02b62da267bd3bf02b64f2a9beca0b24013aae67d93bf02263aaa8facf6d0dd6104c73e8d6d18de32848ca8aa522e22b44741861f161e2c249ec8b1326e63b7c734936b26ba3b3c8148afb230e3a745ba8ed323ea468c9be861f1dbe461c57d8ad11cba39f40b98cf70c3e3b7c7348afb18da40ac8758ddf170a36849108a3d1e6a2d1c5d88f990f3245cc7754cf7a5c63aa40078d0323aa33dc816868b25422f949bf537d9cf24df48c38e6915f62d345a78da1244228f479a8b4727da1e649e491b71d1a30b44bf8d83182e193470a927ea6fb4df41478bc51aa22bec6ef8b0f18da2d149e492f1199230bc6818ea913f64cd48a3875d1d96438c79a8de71c8208cc8dd537d9d1a25fc60b864d26fa3ec46df876d1d724da28ddd1b31d4246ea871cc191cc9385670a8fb0a3eb3db46b686eb082639f46378ca1232a2a948b88b0915a23a0c30f937316263b4c587935d23ea35b46378f6d19421bac2098e7d232a2a948b88ad11d06187c76f918719f62c249b98b131da62c3c9ec8e6926d64d74767902915f62d4c5a68e9d16ea154460c90e30c3e3b7c60c8551178a33ec6cf8e6920522c3c5848e9d082639f45a293c91a664f7c9e98da113064f548308445104e44643ae916d22b239e46b38f2aa1c73a346be90e31afa30642a88ddf169a2d3c6368e3f278a3cc46cc8da10fe200345d89227210e3892871ce79051e163492990e3205a29c496f853d1b422ce49e851f59e6a2d1c9d450879b9e1e6485a91b7015a3e6c6164f6d9ada3db464d902904423dd4658861f210e2c648fa8d6d193640a49d68ad11d9e2b3465f8ed318362f0c8268e4f1a72421c0328f75196246f4652845725b22bec6838b191eda31bc6e18d6d193640a49d68ad11d9e2b3465f8ed318362f0c8268e4f210e01947ba8cb1237a329422b92d9191a2bec5678b191716319c6368c6f16ea33ec697913119f6367c69c92d916322f3c5a18e191cba3e3c90d8afb1a0e2b345ab906316e619bc82b5131a71209ac32693e31d7a494c75385610ca6414c500913124be351c3378e2d1bb2405c27c936e9b874c64297822d0f5a2de4675900927121d945a18e67213a370c36b8a35190e38b47aa809b14122cc46d191fd12ca056c8429089277e3dcc8978cf30b6e07047ad51f59e0646f48fa8ecf1f163b7c73451f595063e0c8fa8b0519e2407a669cda109f248045058cd2997f326c8148ad1209a393c5a390871d0e3c945528bcf218a3e3c5788e5ca09b35b464d9029275a2b447678c191eea32c48de8ca5210e115c96c8afb159e2b3458c8b75209a35b464d9029275a2b447678c19210e01947ba8cb1237a329422b8afb16ea32fc67f8dfd183201948148f75196246f4652845725b2323457d8c6727421aa42b08ebf168a4e246be8e3f1d7a497c520866f1bb2405c27891a49bfb4c642f68f0f1f023c6c9c4800d190e2d148668dfd141215845d691d5248e33cc78b4cbf993640a48438e871e4a2a945e78f8f15e23972826ced31786050c63f90090f5a189c98c8ebd19f616349298ea721c641343298cbf162931fe0a18c1900ca115c3b281ed1cce37ec7ac8c7f18fa4e7c84e51a590ca46945d592e8a18b10ec75f53899c323792571cbc115c5394697a8d751ca14976106925ca76333a47885087a10e35b464d902926262b4476791cb275a2b349d88ed317823dd465891bd194a4b6457d938918da43148ea8cef1aaa)) (q (ReplayFast.packedGroup 6 0x3bfc4c28c8b1e9d493e5a38d391bb647249278e6c9e3f2dd45cf8b99194a2e8c9338e69108a2a9458b8bd51942326c8148b3322d63db466a8ecf1f06465c6f493250f1e386472e90f304462d5c57b931b239a16d40e38e4f1a7234bc5a38f1f218a133c38f878d00c63bdc8af90df16e6346c80a526796ea335c30f8ede99e74cb46da51cd98462bdc7b68b75191a47148cb8de919aa30045fd8c4317aa2c5c6508c9b20523b3c7c19325239a1e3c8b78bc5183233cc3cc92671886324a933cb5724ce2ce45a291d926aa35f4584800d23f236845f187f1270e40fc8e490451a46267475092271c4a37846e7822320a21b7c71952678f322bdc8cb8de9218a43cc70c8e5c99e73ab475091c4a757233c89050c58b6a35b61118ffa9edb2dd47b690291936328464691c516ae49cc7504f6d9eda2dd46468b9f173232948cb8cd51746397c7678ca1204a39a44228aa51ada2f3c8d3916b257e43145fe8bff275638648ea8cef1aa635fc2f68bcf15f639747c7819118323e0467f800d1576491c8668ce919e6499c13953aba38a3ab475050c59c9e2d1c8628f8f1c32397281ccb4715f633fc21d9038a57f41ec71390229adb2dd466a8ecf204a39a44228aa51eda2e7c5cc8ca5174635b45ba8cd51d9e40947348845154a4c6c72f8b7519aa3b3c8cb8de9265a31ac72792bf278243cc70c8e5ca57f2d1c8cb8de915f632345fe8ddb16ae386472e90f3230a4f248ec8d83182e4afc69c8afb1a0e2b3438f878d2756457c8588d15216632b48f852bf9bce490c8e48b4b257e4d2a9e0ca5f0f322d1c69c8afb27724aa49cdcb4709764e6a9e4cb471a722bec6838acd1a5a4f2458f8ffb0b6e2ca49e0911c98d730648555039a072412a7b6ccfb1b3e2bec6838acd16ea32348e28cd70c3e2e7c5cc8ca5232e2e8c5fe86eb082639f47b6902919364d746508b5717aa2f6c6358c6f198a332c72e8edf1dfe39a43cc824f248e412c4228e7923ca45ac9d08e1f21e216d49ce8f4321064cdc7468f35167e4aba7b6cb75191a47145cf8b99194a33545d18ecf204a39a44228aa51eda2f3c8d3916b25b6386472e52db9f1e4e847568ea09edb2dd466a8ecf204a39a44228aa5173e2e646528ba31ada2dd466a8f6d2752393c5ba8cd51d9e397c6cf91971bd24cb46da8bc5161247649d793029613310c6be8c1d23f24e1c9aa9045001a3cba7b6cafb16ea32348e28f6d1b4233ec6cf8afb16ea32348e28cd70c3e2e7c5cc8ca5232e2e8c5fe8b092052326c9ae8ca116ae2f545ed8c6b18de33146658e5d1dbe3bfc7348799049e412c422882f156a479482a916b1c3e4b6c9d48f9921e23a3479a8b3f266e4aba584cda116ea2e7c5cc8ca519aa2e8c5fe8bff1d9e40947348845154a2c245f68beb234e45ac8be92db27522cfc72791d926920ec4733827296132dd466a8ecf204a39a44228aa5173e2e646528ba31612308c5ba8cd51d9e40947348845154a397c6d08d9f173e2e646528ba317f62ff49968b331b6a45ac5e292db23b235f460e934b23f24e1c1d893bb2116399c9e94b099c9e4ea46b64f6d9696494c7568ea0a55f38dc9574d6da2d64cb459953a99a7233ec57d8d07159a2d1c9d58f4327514f4e2a88f4ea5b733ec5a28d33275e4b6c9e94b758dd6104c73e8b751ada31bc7b68e9d26ba32845848b13232a461c552917115a23a0c767861f20524dcc76f8e6926d64f645878ed309a22f0c0328c1b205a46e437584131cfa35b46378f6d19424654552917115a24d747678afb18da3a7481590eb170a3bac37584131cfa35b46378f6d194246545529171205a2c245688e830c3e4dcc5898b0f1da62f0c76f91871cd24dac9ec84d126ba3b3c8148e9d18da2dd43138519176247d43b28ac1002631fc74690931bea3abc79a8b431a5a33dc754921120c205dc5ef4eeb9cf2494c8b98eeaa37346e429787ad16f233ac99490091d1a36fc79a87651cce42742788a35190e3b845048da31a5a2d0c8fe9367215e174c35e9188a05b1bac2098e7d1ada31bc7b68ca1232a2a948b88ad11d064d749ec8b090c3e4dcc5898b0f1da6050c79a8edf1cd208b48dc84f91b42461c60d8bc326d613447678e9d18da2dd48168e790c4e146478e87651582004c7578bdf26623a325efcd2f16862f7c830502d99f62bec9298ea7205a194c6694b539b2e3fa25d8cbc30a32403a587cd6d27b231bc7b68ca10dd6104c73e9195154a45c45688e830c3e3b7c8c3806516262c249b98e6926d6115c9ae8ecf161e3a745ba8bb116a62ec46b693d918de3db465086eb082639f48ca8aa522e22b44741861f1dbe461c0328b1316124dcc734936b08ae4d74767902915f62d345878b5118324f147468b4527922d048dc852f21c63c6c7fe800d190e39e4866828f141233245d68c2f1a0a4aea5a9cf35168e4ea48dc852f16a614bc5a3806508ae40a457d8ddf18da39f49e490331bce34146818ea925e234b499c8e40a5e339e49788e4109e208cc84e83e923752d4e746864d182e3ec41d88e67213a321c5044bb19ada4f646378f6d19421bac2098e7d232a2a948b88ad11d06187c76f8e6915f631b474e902b21d62c3c9ae8b751b422ec46b68c6f1eda328458986eb082639f48ca8aa522e22c245688e830c3e4dcc76f8e6926d64f648c3845726ba3b3c57d8b53169a) (q (ReplayFast.packedGroup 6 0x3a8a5fac14318462f0c5ed907722ea2b043ae8e571eca26145fa900ca63732348e28ead1d412fae6be8c3f17fa30ec9c3876d0eba1f145808c8f0c6e33729a1d28117b632849968c8d1f0a1c145ba8bcf19aa326c8148ecf1a8a465c95f8f831632307c5fd8bfd17fe2f0c9a18e4f17d62b040098e052696358c6b38d691aee41c498d870b009a093c9d18cef19fa47547b6878ea63747147568ea09edb38647268e5d24364d5a5f5c51917864c8c5f58f1ca6872f0c0a19342a503499c7348845154a2dd48cb928116ea323466a8f6d1d9e40a464d8ca116ae49cc75091c49edb2dd47b690011c323972940d28126362f5494e4f6d9eda093c7c2932d183e2dd464691971bd233545ea8ca1193640a47678f83264a31dc8cb8de9264a3e0c5ea8ca11782093c60f8bfd019e35f49a18b4b256e1e3c9868d29268a3932986d30d268a33bc72683a3246531de7278c771886324a63bcc7716ae34bc52f8c1f238a465c6f48bfd0e0a14649a691c902ee42348798e191cb931de5a592b70f1e31dc5e08a0b239211fc1a292c498ef31dc8798e191cb931de48990a4a11b4234894919b1d4142366008bfd173236a41068e4d1aee42341d8934a9edb2dd464691c51d5a3a82962cdc517aa2fec6218bff1b7e20dc9628ceea69b2f0460f934ca65b3e145ba919719aa2fec6218bfd17fe4cb45ed8ca1193640a476792bf23b234cc7b6815d18ee393c5a18b6898ef1b0460d8bc31846064463b8273130a399c72b4f6d96ea32348e28ead1d4131de3608191028630846118bdb201a1d9456081ed1cce41c46fd86351eb231f463b9076a65b33145ba8c8d238a4cb47b68b4b24ce39a44228aa51f0a2dd466a8bd51942326c8148ecf263634cc5cf91971bd24c947c18b3302ba4adc3c793451c9a233c2ef923696673ab46468ea123892e7e7278b43173e05745b44b9f973e3232996ccf32052326c6508b5724e63a82800d197200237a2662d26716ea335474691d9198a4a747674cf399aa3b3c6794f6d96ea32347b69029193632845ab92731d4247127b6d2671cd221145528c8d16ea335472f8ecf263632848ec8f6d1a663e145ba8cd51d9e33cc5e091971bd24c947c1932d1cbe47140678c211666093c28c8e63217633bc67e91d50f1e469c6218c92a34f2d5c72683a326ae3fcc05e91c9104e34cc1d18ff31b7e4b849634b3396ea47147568ea09edb393c8ec8b431a663db40ae8b689edb32345cfd1c51d5a3a82731cd5513f64c3417091471ad242f47658e62a00343cc5818f8e96ef2ddc8004f8596ea3e145ba8b9f1732329466a8ba31eda499c7348845154a2ccc5ed8bcf1942326c8148ecf234e3e0c8b58d450f1e2b946f38ae51eda2dd466a8b3317b6328464d90291d9e3e0c5e78d450f1e2e7c5cc8ca51746499c7348845154a469c8b58c8d238a2ff45ff8d7f19b22dd464691c50f323ab47504cd999b22cfc5a291d903223e040068ec7219a4d2c58087bb04e62d2c6e38dc91b32191c1478f5512e639547568ea099b32dd45ed8ca117fa2ffc57b81911f02306400690cd04e636643238cd91991379e7278de7191a47143cc8ead1d41379e70c8af7168e379c6cf8c8d232e310c5fe8e5d1f1e46147088ffb1b6e0a3c5738b4b1eee05746a791fd19de47641708d83182e29ac9a58c931e2a4ae48e44f8596363e548e28ddf1f094f2e5a293ca9eef47147568ea09cab03b44088f97100639529d5cd2727552b967b68b7519aa2ccc5ed8ca1193640a47678f83179e35143c78b9f173232945d192671cd2211455291a722d62bdc58c9197257e2b945ba919716662f3c66a8bdb1942326c8148ecf257e3db47c18d450f1e2e7c5cc8ca51746499c7348845154a469c8b58c8d1eee2c54127926b167e2d148ec93551afa0a7c00692750d5233e49ab8e4d241e2fa497a5275979e39a44228aa51f1e2bc472e526b96ea33545ed8ca1193640a47678bcf24ce39a44228aa524d61aa47c78af11cb949ae0ae8af717fa2ffc7fd926b1b322b9c5a5927523b230749a4819116692c567568ea123892b967278b470c562b947c1871f0f1a29fc5ab92ad16292b967fd8ae526b23e3c5788e5ca6b334bc67c935920292cd659a82729a8b2c146da50df9cba3e3a7bbd197179e4afc57b8f83238a1e6453f80631eee15846ed90df16ae38646658e5d1f1e2c143548cf90f1e35149ab905919de39346e08a410cde35d432291c91bb221942a28d95222a1d74632915c96672dd464691c519aa2ccc7679029193632845ab92731d412cce599935d193640a46794b33a4ce39a44228aa51eda2dd48cb8de9173e2e646528cd517462f5458b8ca1193640a47678b331f064c948b5878f15ee3c7c3cc91cd1ada2c5c5ea8c6a9adb393c6b68e191cb9473678f8a5f0f322dd45cf8b99194a2e8c9338e69108a2a9458b8bd51942326c8148b3322d62bdc66a8ecf232e37a498d91cd1c9e34bc9cd93029adb2d1c6f490f3230a35b278fcb75173e2e646528ba324ce39a44228aa5162e2f546508c9b20522ccc8b58af71eda33547678f83232e37a4992878f191a47145ab8e191996397487982231e3e42d458b8bd518d542d67278b47230a3fec38f878d14fe42d485880ad249e4c4460b8ed923b24bfc76b5311947a2f146a8882722b21e4c2a1806d1b122fec5ff93112722) (ReplayFast.packedGroup 6 0x177c8e39295173a4b866968b43224547669608da117863b12645cc411926322a5fac26f05de45da645d1bf19162ff41aa8ee5257a2e747ae8d2d1686177c891815d1d5a3a82645d1bf1b9e2ff41aa8c8b17ea31046494bf596ae3b9495e8f5d0bbe3f645fa91d907660ca47ab86b125c2471a5fad1bf16ae3f646e78bf51a6a177c5ab91791b56367c6cd92c11b4205741d99137178649ec69e8ef704563b145b691ad1eae2c5c358900297eb3ab475051d9a37e3ab4750527b87662db47e54fd9a37e3a849458e769917310464991bf1cd22d5c7728b271d414a8e9518df3a58232e45d38093021245da5fecc4117fa324c772528da58232e45d38a01122645da5fecc41257a324c8df92c11b4232e46f48ba7185230945fe90ff20f634cc5e1928d19722e9c5fe90ff20f62d5c9608bcf23e6024c50091c717fe2e72946d1ad1d3e2c5c0848913238e2e74413928d184249e46f992c7055236fc7508e071d5a39241278c8b1e8a3f6488c52bd9d0e32e46f48cc1174e3a3473792bd24f646b25ffd1bf18422f0c9608da10d8206448068ea103da496c6fd8f5897fb46fc5ab8e69164e3a828ebcabd23ad2fee5a38af30f3230cc55a8f989f0b270464653438d26441291ccd9724714d466c28d8f26a149ce8df8b5724e63a8290ecd37130648725edc285223534fe69f8317077e455a954c15d25523b0a9aecafb248e34749585191a3223f0a781d16b1e053e566cb8f9496df2dbc89b4cd599f6412a6fcc1b9191d2c6e1948f569fa3141c6c79106a21b360c88752999a06003c6a0891d25312b66382910ea35f40345d48cc298a33a8c6288fc2a56307349584c8d9b021c4c64752279832489a769ce231da53bd66f48ee71cba43f274bcefb1d2a18c28e5d19323ca4c4c7bf8ecf239546f67ba8cb1194a2d648de8ecf24b13cbe60e8d7d22b21d7479751bf880618c45aa8e9d237e2dd474b8c371cb13a5e74e91bf16ea3a5c77a4f25954a464e4228e6923263a1c7924e9d9d3a326c8148c8d25b32d648d792d89c3b38745ba4ad595aa2b3c5418ad922193e2e7ba8cb125a546468828594a1a7356c63190d295b72b6c5838b0d232245da773cee71c323b7c79a8e691f163a0a7ebcfd712e23f42812d02516b23b3a5bacb75163637e45ba8cd526ba2f6c6508c9b20523b3c9a18f85045a2fec5fe8bff178647646bf8c2118462f0c1168bfb18862ffc5fa93870eba3e025facbf51cca003486989851d89476672791d902ba33ca7cacd5320e52c6e58d8f95238a377c7504e5f95fa33fc9234bf189e23f926fccead16ea323475091c4a3b3476460f8d831e96223c6fc8f410eda3b1c5f8898520e2228c6b58e28a6bb2dd466a935d1d9e40a464d8ca1191a2d5c9398ea123894a4e5b9929299e734b45a18b68a6bb2dd49ae8c9b205233cc5ba93431f0a4d7464d90291cbe323466a8bfd2156393c8c58cc5168634b4940815d16d14a068e28ead1d41462e195918aa1572c5c61090aaa6874d0c5a58b7525022f3c66a8bdb1942326c8148ecf1a8a465c95f8f8316323e1499692671cd221145528c8d238a4c6c7278c0126fa35dc6c28b571996476c95b878f21f6280490d8af11cb943ee12790fb08863b748c78db4a6fb30049408bdb1942326c8148b7519aa3e149968ecf232e4afc9a1931b1c9e2d2c58c8c1f24ce39a44228aa5191a4df48cb8bcf257e2c645ed8c4317fa4e5c6ed928f1eda38641278dc71cba2c047c7921b0eda0ec467c918f20ee3c349008b8b15024744221919ca6fb4df461f8a0124362bc472e4c3f849e2f6c6508c9b20522dd466a8f851d9e4c6c7278c1f191a30fc6218bfd187647245ed8ca1193640a45e792671cd221145528b75191a471491e8f8f15e239728e4d1c909f20d146ab8b011f4614540c4904719ba13c417d90191fc616c46df929119dd4df68e28ead1d413d4e7a98272a3b74afc2b08dd9264e3ccc70c8b731a7a39747c7921b15fa33e433791da9f4737dc7d14d579c0a004c7d1c6c11c5b2f0c27c8345201930069408bdb1942326c8148b7519aa3e149968ecf232e2f3c95f93432636393c5a58b19183e32346008d691aee36147b68e2d13c63e8c5ba9281179e33545ed8ca1193640a476793431696465c95f8f85191a4cb498d8e4f183e2f0c9c38c01163235dc7b68ac11b4205dc8e483450d8240327d1cbc3270e13fc5608bff17f6362c63290d31f4613e41a286c120193e8e5ab8c67238a47247d1845d141646647ce8dc1229d43ee7c39201074633e487d90de9edb35148cb92bf1f06376c70c824f256e39743c78f8f19f23db2600cc1f17864e1c3e2876d17f62ffc6c58c65207a434c5e79197257e2c6461f8bfd18762c046e3928f1c5a093c66e8c651b1630045fd8d8d207e34146ab86a3229e09dc8e4817726f92fae22e8a0b1f0e2bb47d54e2da38a3ab4750528fa32e4afc6978d451f06376c70c824f01da4adc72e878f1f1e486c67c928f202a07dc4178aed1f2d4c6e60f8bc302864c6c6be8c3f18862ff461d86451eca00343ae8abb074a3b1c8679387193a2c048ba91d119b94c6e5e78d451f062d2c98d92b70f1e093c6be8bdb19422fec61f8c4317fa2ffc61d8e191cba3e3c67c8e4d1a520e8c9198ff319de36fc1e98e2d17d62fd49cc800d15763b1c8678e7f160233743598d911256)))) (q (q (ReplayFast.packedGroup 6 0x386c7bc90a31efa3d92951ccb9174e4a8a94acd31223d4af6535910c9a132f3c5e0924a9e7f2c749608da124a24a3460f8bc3256a223c79f4bdd9a122f7258ecea1163a3b9495e8b57252a376c94a8dc7163a3b946ef9387193640a4110861f184e2d5c5938e6924a22e7480391c724b637fc6158f5d10d235fc95e8e1d24ae492c756815d168a4b046d08cc11cba436491891d524f64eac71a888b0c8a4a9488a4ddb843639da94acb1d1dca377c9c38c9b2052088430f8c2716ae2c9c7349251173a4af470e9257249637fc756815d168a30ac7ae8cc11cba448c69a8d27252a38d258ecc4119254a563228d7f2582368473b928b0dca4a5455d9114a52b35e494a532fa582368462085151fc63f7427884b5208d4a9655d8ce91cfe4a947f04c2b984e492c5e78cb9174e30ac70e92bd24ae4cbc73491f3163a376c2ef8b4a963b4b04613924b179e2e9c65c932f1cd247cc58e8c2b257a387492b8b45051e2bdc2ef904f18564af46138e1d24ae492c5e78ba719724cbc73491f30bbe2d2c2b09007238e45e49c38c9b2052088430f9251173a2d246ff8ef7168a0a3c57b8b2f1e4225940ad8ef9216e018c2078cc915d2457c7cb82f11ee53c865ab8ccb0bbe35fc9608da11982397479093ab1e6638d471b8f810666322a827d27b0b1a413c83f90af06d644ec89a4b4b968a0a3c57b879902ba400c5a5532f98564af46138e1d24ae2d141478af71b62492c5ab932f22262c446658d152536177c923879902ba44d41228ae7199130ae7728c411925400e6648ae7226937fe9258bcf258232e45d390ff23e640846ff907aa4a3492c5e792c119722e9c87f91f3204210ec92b4b4ba5822c749238b4a9c1f0ccc7f28bf31a752fc628a8d7f25823684620896710d2383c5f84b4b960a2c1c1224c8b95764a5664e8ce92529401e9258bcf258232e45d390ff23e64084803529591164a52803c7b124ad2fc65f89046a52b3f846af92951979309e6138c4119263b92613cc27200e2d5c6458e69164e3a82645d2bd184e322c2ef8b4b173a49448018ef7174e43fc5ab8c211b6e4b046d08cb91856309461c80ed0c5a0d1473d8df31ec64b2483d8dbf0d6248c46bf8fd91c7a39c2928cead1d41401e28c8f5c969731046494c8b984e322c5fa8cc116963a345a18d2d200e0d146134b4b97ea2d2c1a292509917309c6208e691d0e322c6498ee499172d0c6968519265d4a3665c8ba721fe4a3483d532f9eba2d5c66585df265e4a6a803d1c71bb605745b44c27984e401c64592c11b4232e45d38c411d42324c5ab8b271cd243fc5fa928d20f6471c970930110d212346fb8bfd18363cf25fecc0d17f92d2e8bc9387193640a4110861f1dbd309e6208c931dc934fe5b88d3ea00f31047508c931d5a377c5ab8ee5173a2c9c7349387193640a4110861f174e43fc61092bd02ba322c9608da11982397465c8bfd03da3d448038dfb184e2d2c97a907b0bbe38d491b8f6b119e2cdc929927a984f37ec61092c11b4231046bf8e011ed2438c8d68c731782354463c914497fb4b046d08cc320162f045fe5007a00e2f046458c27174a30f45d08c2518721d9400981ed21363abc85f8dfb0322375c7968ce71eb1401e64592c11b42309c61e8c251872330c79e80131d5e42fc6eb8507200d339e37b900697fb1b048d64c8b9836322a970cc411d42324c7568ee502ba4af47ae85df25c1322e6458bfd06aa339c2098e7d258236846608ba7188232847468e87257a2d5c87f8ee51bb63a5476f80ed0c3e08848148e7919364bf490f8ee51bb603b435883eb08ba4be290fce771b0e2fd490f8f690eba2aec1d28df51cfe4b9c66d8ea908ba27548ea91531f4a49ec6e3852b21da015c7a48fc31256476297ecca116ae4af47728c411d2a4bf465092bd24a22ff47438c8b06664b5297ece77257a49446608e8d1dca3b7c30f82212052326c67384131cfa2ff41aa8e791bb603b47438c8b25aa36fc11983651d5243b44ea91d524f614ac1f58fa8a3b3363484f515388ba4b225fad2c119722e9c5fa50d99b0e436466d4ca199423b946208c92a5f33eac7d388870b1a49ea96ad2c11b42310496a92f9235949ee77b900304894a566d1913499432ff46458ea124e60d547ae92c11b423ab46ef80ed1942326c81482210c3e3b7c734929524f62d0c5ce845d17863b147b491ad0eba4cd42ef92c922a54a569398ddf1942326c81482210c3e3b7c7348ead06aa3d7465c8de9174e4a545818e9f1d5a05748ec92fd17393a5e9398e96a77749cc9dd51e5a3264792792cf2519d939ee73d8e9ca5ab49cc96a4af19e4a2bc2918d27322a53a2693986eb1d1248c48744ecda4e63b32750cea1237d46de8db91bea0fb3c9483e4cb59e4a32d281ad2732069426e939909aa1e3464c8784e879d0e39ba639d27318e541169399044a09349cc8245047a4e6411a84fd273213d41de9399076a06f49cc81b4ce59e4a3392837d27320dd3bee9398efaa1f33c9487c4ccb999646fa9c3d27319413e269398f8899cf49cc673500399722e9c5828b0b22ed3bde65c8ba7160e2c348bb527ba4e639a4076815d2582368465c8ba70bbe448c6968b9d1ed21d7493d91f308ba4b2499a9152a48f2bec923527b9cd232e46f48ba71606476474f52959cd2057465c8ba723e64a546208c92a52b) (ReplayFast.packedGroup 6 0x2a0c5688fd3236e30cc1df8ecd186e326a7e9c4131cfa3a0c30f85b5275e33ec74d90cd0f32093c61992b717f64cdc6d69083156a39e459f926919a23f4c6df8d9909d22c945d685351dc240546f2855b1a6e4f6c7738baf1c6e3a84504858121aa1cec5ab8e769fa716d45418799186636b455a926919a236fc2748ee1025e156c7e951b79dfe46da8efccff04de49f28dbcead236e3a5a969d0fd1c8e37a483c93a11da5479643288a722313da6334886906aa03a46108e091ed247945dc875d157641bc6748bc91a7545be87f907b20f245bc96991dea01732ec83d936c97ef2c145858cb6a3cb30848f28fe317ee2fe4966900aa3cb181c3c98f51201d30365ab8ccaa01f401c91a862709a2403c6068ce2995313e423f91eaa39f473c5ba4ad79bbe2d547664cd7a00e3b4c66b8e8315b62b4456b8add19514a1e769928723ca2e645d1916b1bc5326e7508c931bbe3bea689cbd717a239ae7359286996b32d45ba52ffa24a4bfc52f8ead1d414bfe5ba85cf099e36a45c18d3925fe32b46898d151a5e34c464d90b324fa2bf46a790551d4230ec6e08c4319263bec87484132482187c74290071dbe2d645c08b7b1716318c6f08e771b1a2efc96891511d262a6c850812b1bca3a345d38e191c6a43f45ec8bd71d9e41e4854902906664c2c7548d5f23653a165aa8e58a16742cc8038b8315f63a8461d92131cd23b7c742861ea1673a8461d8c431926401c5c18efb082639f45ac8e830c3e3b7c7349213159a2b3c829905122d242cc178904a99373ab475053879d42310c6494ee59bde39e265bd17726da32dc74f8b2797b22f5c9f252eb905e2ad47cd5241a00e2e0c7508e859886324c77d8b591d09310e5c08b7b18d23782909ca8322ee4b4c9b6921298772dd461d8c43192649025dfcbbf1b1a319413b84b525d61db445985951f8a3f0c199889f20f243f4746922324763b8a98ad0071aa2489498a91aaa00337a47694db3a0f63b4a5dfcd871b0a41e474690fca5a72f645eb92d29dff2d5c6658c6918da3bfa8b1c15d1d5a3a8265ace952481317669a809d1e89380e5bf8b8324d93dbe3138f6ea0d341a47018c5d10c54ed649b82dd2769467e73b919f1d2d3c4e4bf8ad51e254b1e3f88b17258d463611687ad2319394660c82851ca132ae1358c1b195532a66548a8319694ad66c18c1f25692e4e6548b929a17342c8b1514d9a1645328adcbcb22b5317662e8bbf1b65324e64986309d2b3a54318527394163e1a967c515259d3b6e4568edaa6b7305c9ad531d87b24c72922cbc124893d3660f8f4ca453306c9144f7d98323df28e9cc1b23a53e566ad8f94a69b0d149a64ccd9aa2333290aca3d178a48528daca3d236937be60f8deea74f2bdc9d352059782481278bc5ed1e2d4c2e6bc930a99d71344675532998424ca2983d273260d4cce1069332a6472f0c9914ec582863b12979c5ed25e538261578e08a4d316d4934517f87d645fa6fccc211bf12fee3158bfa9d83305c7605223982e488a87ccd3316d1383660f8e0ca6bb1b349ae50a3983a428a9a4cc1d269130ce5798c32a5eb306497a516fa1f245ba8c1cc1d230547ae80091eaa1f343e456a51e19c4647829b6ce2326d943c636692b099cb40848788ce499671ec482a524da49a3f7a943d2871bd132f65e48bcb197947de6a8843723ed48665ab8efb243218c461b8cb298832e9c7c78edf1d192e9e5818edf1d1a3c6265cc4131d512dd68038b74a1f341ec5828b0b21f243c65e790f0a477305c6bb923aa59f24349678fdca00f401c65c8ba71882324c7508b271dca377c734938724b2326c8148221187a2e748e392a31bb63de48d651c79882324c7728c3d173a2e9c5938e6921fe3a8475682d51bbe4e1c5ab91c7200e2f0c58e8c1f2582368465c8c29184a30e473d925b214600343ae8f51218e330c703888f0e0a378483d8f5d2492401c8e38c4119263b9461e8b9d16ae2ffa924d1ad104e49249a3915924623414965c485259530f65938e691882324c8e3900717862c7460f92c11b4230f461c928d17ea360c4478e7b1e7e4cac9f392c30eca004c8d690bf19ba004c6748df718820ccc99782772291471e8038c41068a324c5938ee5238e39a45fa92a3173a376c8d68d510c5a3422803d0071cd22c9e5ab8c4119263a847728b26a00f310461c90071e5e49446208e49163a37fc60b924b1f02003455d83a51bf63ba476390cf19d245d44b18bf1221a31046088c931dc930466ff924b1f0237ec1d29175258236840c8896318222e9c7748b1d182e2fc455d8ce921fe408492b8f5d23ba35cc1838bcf174e32e48f980ed1cbe4cbc93d8dbf046625cc7d289d5246135ce7568ea09c932e746498ee49e5f324c73d5175988215142229174a2930bec8ba4ddb9bb62c725d2d27922a1342658e8d7d179e492c60f8d091b1235649608da1174a45248a38f2f1bf639248518f6518ea0a146b953e7904e2c745e7924b183e34249608da11aa245644478ac126554cbe28a8b1d1b064b046d08c411fca4cbc2788bf307c2261482393e71fc1443658e92c11b4230f461c910d1c1e33726edcc17111e3df2914cbc324513df60c88bc30d824ca2924cd09163a4b046d089fb1aaa3fbc79784e1249239227bccbcf2496362458e8c17258236845d392a317ea360c4478d511e6a)) (q (ReplayFast.packedGroup 6 0x466e5ab919aa50b4a1466552d196ae4b42945cb572515496e5ab925a9bc32d5c6f04edd9dba332a6eccdd919952e1e5ab8b869d332d5c74c506596ae41928ced19d199539de5ab8e76a0e73544839522fa45e393a670c09319c14a366c68c65096a453a918c7f120694d1e31b8c1922352ffe6ba8bda9f5b35047d652499a622d1c89352038d3e480c44b8fba9ebb19bc89fcd3d227d3fb68508d81157639fc7f6512b933244aa703cd59183a40f265cc62718424c8a5bbce8916ee32e2863c5191e81396e60b8e5a99972d5c6654e7b9d1238828b1d163168643e279bcaf71e6d4f9657b899d1f312ef65de8bbb04e532c64fd91449eeb3dd465893ad27c930e64ce8cd0984b01f47f84ec99d924592614ce43091a3f52960c07d2209382e7058ae31d8e4862759c6db191d47fe5a28ed296432c848934fb19b0e052c7e14b219642447a7f5cf7b19493f9e6fa906b1fce3ac42938feaa1eb3f7c09e8fe09fdf210c4fd8bc1266a3fbc56084e121ea40327bcd11b17da323a6d7c43722b931ee0678c7aa6b72d144ce9270994f43f46f48afda6da2bf25edcc1917b537ae1428dea9d273074851910f0e0a3f026edc7012411331e1578c7a9c2b311c8594e098a323822626caf7105a3cda936c5d505f63d228f1cfbd1f9d30f63d68d5117823084647800d15763d4467491e318792dfe6bd81231f893b365ec8bd71a91467e5de8bb920e130365aa8ad7186e2d5c8cf8c0ca507154460c9118a4332e545cb9034a58f209c5e292c69d2f34c40118b64a0032d5456b4f0395062f645eb8f02995343f465490009c072b5c6068c3716ae380c74b921925063a6256bcb5715ae3b346658cb516fe2e0c6348c6d24d94bae39d8ad716ae332c65a8c6918da2d547018ecca2cb2e5c5ca91ab1a763e3c2978bb31d1a41bc3b691649f2334941068f909f9b2f144138fcca5474a8c87491871df6104c73e8b99179e2a0c78c90fd15e62b441278799278247548d6882725d641e467d8c330b6a4adc99b83bf15c22ad46688e791cb249a45928e4f177e36fc80a93891c9a34841428c4ca5d7209c5e28a8315a239f47418b99147a45648a2818b163a40a47548233262a360c6bf8f3527112c765418ad116394a8e8c38efb08262e6454190fd179e3c645798ad1278247548d692a313f62b847548c3320522c7483c52a397322f3c5418f19105a1e64579899d19a22cac58f8b3f178a4f048c38efb21fa278c9518dcf25d63eec6198dbf20f238546638d7f22b245140c593149c2b2a0c56884131cfa3a0c70a52a395062bcc8c38efb17322f3c78c882d0f324f044ce8b1f167e334459592a31506475420989e318ca10dc6ed904b1b5a4bac570882f1b9e36546aa8fb51d2636fc65352a3964a36645e28ad1082639f474190fd13c64a8c9ad8bc515062b448c38efb082639f47418b9921fa36fc44e8daf19f63de26d7ce7d15062b448258be11b5a0efc5708e791cb2393c5df8c631b2e4e246068fe91afa4d4427092851dd2489a9add2eb18663de2951cbc5150647545688e7d1d062e6487e8d8913c603b41278fb51f0e20bc83c92a3165a393c79a90291cf24e247548fa50c9a4d6c6c1897f1b5e3ec48ff876d1d8e41ac8ac88a300523acc5ae9074963b393c5df9307271146b66828d5515c2412a7bcd079165a38567278f35205239e49c4864d1b0625fc70a4b2d979e331c59652a3973243f483c8bcf126e13847638fef198e3cd47059388994f04ac7f44ddb886e2f142098e7d17322a0c87e8d0519f641e46ed8437082639f45418ad10c9a360c4bf9307194e393c3b68ec7205239e44518ea926f636549518fba9bb7379477386db1afe45648a2818b0eba4c546478dbf1b9e3eea951cdcf22b9440603e910096473ebc5b58fa8989b365c6ad8c23183a3c8c006875d1d8e37d48398fe91796312c6268e2f1c61491661086271aaa033c42192449f3b3e745918fb298f730846474fed9f8631ec7f651c785d6453a5cecc1b0f5a210c5e08c3d865640225d3cd85244542866c092269fcf41ac6fa8fe696df2dbc7d451519d8e460a7b8cd9f0bda331a9e3d007278d4f8e80393e295b7401c56d51cba00e472a8ded0072379409680390249deb401c77a4ee7a00e3b9a9f5d00727d54eb680393ac9e63401c7984f0fa00e3c3a989d00726252bc68038af0a46b401c91a5225a00e48925bacf7116e9430680390c095a7401c56950e9a1d22dd2741d0071d05410e80390429e4f401c7935075a00e41d286ad00721a931168038c44a063401c8184e599cb22dd26a4d0071a9141b6803906c977f401c7674e4fa00e393a8aecc6522b92e060c8886522313a1678d89271e2d490670c8e5d1c8d456e8ad9072a36b14040b98d8723693eb648e8faca41737a476988431bd241e46668ed29f9b35447d88a3d1f9947fe60b897f23fd46366bc918c98632f0c618530b8a6a38e275dcc650d263aea8c6c37906e614bc60d8bc3045a1eb48c692289abf0dcc7888d5f261546368c687651abe482a984c52f26112bf659391ea9637027458d50b39ab642ca9a1cc631b1e4d0a859c75d1c62378e5e38bcb20e52e8e80392350eba3e028c0cbcf0db635fc6a892f5230144066318d97220142a680390a8a59b10ec65b4eff804e32d28dbcbd922d63292854cbd317a242a27e9d0072052) (q (ReplayFast.packedGroup 6 0x305c8e58bc524ca19347e693b727863cdc64990e8a76f45d492b8c3b1d5a49ec6988d151a2e40947ba8c251ba23b1c6838ad1177e4eb47698af31f1633045a393ed0eda4edc6df8d991e7e356460b91cb178a49943268fcd1b0634e45668d9f25b244948ce86e502963af470c8e5d1c8e4ee48b3917524f6383c2db8a031dda2ddc5958fb4a2cf4174598916720e243a45bb8c651d2a2e3c6f05241a23a4f0c79b8c9321d14f269c493c924812c767278b1d0bda1b6c8e54d99979e3e3c70c8e5ca76f30ec8128f75184a374476388a312fe360c9d68ed3168e3e2c6608ad1177e4edc5e78f8f1c3239729dbcc3b24ae40945688bbf1eea472c6a88fdf0e023934692925d2239467692b911d224a34c475890e9070217048ce4d11992639627c5cc3b1b4240949d68ed315a22efc58e8e4f087612ec7238e191cb92c7661d902515a22efc7ba8c251b562c7461d9025275a2b445df8f75184a38647c58e5d03224e7478c4f8ba2ea3ab46bf8c191eca00348668ed3168a2bcc6838f8b1a223454693904b1c9a2ad41788379199241746cc93b69f1744347618ed2963b4e2458e8f0f239533067568af319fe4154417904a984b30ec8ba8bf11d5a40945688f75275a30945df8ed327124c646608c1719f6386472e90cb1f1630ec756902515a22efc70c8e5d16324b4a7c5cf1923964cdc9e08e4d077e2ad47278d7719a22f6c59290151a6e3f647588deb1cb2009c9515025a04a39a492c8f8a984b443461d8ad1275a2efc76993cb2631496661d90ff24b240847bf8bbe99eb2d5472c4eb19cee3ac473b8b8919ea4a12758cedd18d23a5298ad27b1e0a3bbc6a0919c9d93309c35883eb1ead3a5e6138d3d1d2d433e61b90ce9c5725fc6c18ec91c5542f66498efaa43b2fc467d921c99673ab45798a4119fe32ca765d2570a724922701cb551c05386e61d8ca70f5a386c36d8d7f187a366c87e8d511b3e30645ce884324161d940098f5118f2399c67490451c522ecc9ed539da2ea3ab457d8ed3273a4aa28a3cc3b22ea1b6c65892251aaa27ec5e291471d9642f46bf933503164c540c18eb1184a3c1c87e8de9162e391c1198b751b563fc48bc843d240a4d6c58e4c259b2e309277bce771b2a365c9428e5919eb31b474a4f0795ae36ee61d8ead184e1b6c658922515062b442098e7d1d06187c72e8bc51aaa27ec8a390bd1afe4cd40c5931503063ac46df8ecb0eba36ec70c8bbf24c64bd48148f071b9e38d4710924719ea3f628bccc3b1c1e45d4814936d1afe27ec6aa8bc50db6451c76590bd19624cd40c5931503063ac47f8843d240a3b4c03e82331b7e1d746dd8b171c8e2d5456b8b7508263884416899d09663c1c7dd92431b9e2cfc759504f9d5a2a0c0078dad256e40a473e8ea91cf236449224cb1978a3554658524598763ab487e8de9230e391c7c78d5513f649149da8fd31da52d2e72f8eaca54b363c39d931ea3cb30648f24c039412300c3575115a45e3a62832d27b056a3c12917cc671bb9459e756800d1662459c8388c65208a2e2c6ff922f20c939ae61d8e6aa75730ec5e98bd120d93b464248ed0a21730ec5e3910b17a641b286ccd8d1f89330661d8ead24b24c646198ed29c3b2f0c42183451e3930ae7568c3b150643f483c8cfb2095309e1d98eac9c1f278c756527b85aa3ab26b9c8111d5947760768eaca4af297c7564c118df23ab2886c15d1d592fc61278eaca2eb1e64756cead1d41342e5e38bc91fbd410628c8f6e9caf0ccc87a4ba9a1462fb488d524b83862a3c5045183987643f46538ca91bd246bc7694f6f97863dba872c45703222822985c64d2615323e21b8bc5191e2e94872875c974b31945e284371749392661d9225019e003497a4ca79876329a8decc3b1cfa46f48148e791d5230ec1708e48a61f316462f8d551b122f144fd930e97b730746be8d5917b630ec3268c1d1cce460c60e8d7d1b1235643b68ec7001a37fc9259077178a49928c1d18323da2ea454d89b127b63c9a5edc3b123da2a6c4d88bdb1b12317c62c8bc51cad2f6e61d83a51bfe2f446c49043196a4354945904524c62f6c6c68be31a164102867cb5515ad492e763800d1b1218dc9a38be324c537fe3599226a68f3b1c006876d1b1a4d1c142915a9c9348944fd8d552769494661d8c1f1b0a2484709910f177641b43b64c919f3627346484f2f9a5a2d0c5b44d098faa3c728a4c74b0bbe44da85fccfb02124cda98ecec72691432e61d85b50d52391a7c8cb471f214aae6818af325554d6e9ad8ed2a42b05cc5e28d51192e485441390cb26392bf661d90fd1bd22bf47b88d7f217d39461bc8e50a17f42fc69d852f23d5331e6bf8cc6a65f252c8fd4cdd9862382a85fc6db2355376e61d90fd23d637a46a88ddb26d94b0e51e8bc5228d3dd661d8f7496470fac1d980ed13aa35042618b22a59b30ec6988b4724922c849664d499a922f1c7e74d4998763d446a491c797722eec8044ccba50a3ffc6654f7d98762e8c3d68f7c970330645cb8b95001a48c45c08d69206a1fc4941904518c2471a918c00d24c62e049184dd998d231b46ee8dd8a7cf43a45ba8c371d293cfe5cb8b951b1240d25fac35922b93ca65e18ea11bc239dc6348d8d18ca324c874834504ee3ca2993ce830c3d319e6338de099974c9c6654fd996ae3f6286bd0d71995) (ReplayFast.packedGroup 6 0x49ec7774fbb9c1e3eea7c3cbf11f0d3ee65f88fb89f6f2fc47db4fb59c1e3ed27d9ce0f1f653ebe6138fae9f5747747d54fa9a3ba3ea27d3d1dd1f4d3e968ee8fa49f37383c7cd4f99a2ea3e627cbd1dd1f2d33468ba8cd0999345d46644e3ba3ba38ea8e5c7011fe948366b49104977f3ab469a8b229eeb1cec9a150259e6a4e22727d0391d594f8661d86570e763112626d175189940a68148c24963b466c7504c25984a2f0c58e925718764f846d48c251c9e40947ba8ad1177e48346d08bed2252472c23f8ec4963b2c7492b8c2517864f846d48e4f204a3dd45688bbf241a33746d3902515a22efc7ba8e4f184a458c13593891686389c9995163987630945e1902527c236a47278f7515a22efc90688431b56306c8048765211e458c58c931924ae2fe40328bc31836210c8048f510c0e36a490692e519d64e245a1911f181e31cc6e783450666406425a8cca98e743a46398b89270e3a5298cd21b1c3239728b1d1cb222e31b48b1931925ca33349c488271686303c64990e899bb44748948b43271232ac6c28ea119ba3a6473b80651ffd31ce0f68c73186e473a9f0cead187644346128e4f204a3dd45688bbf241a4f8460492d91b42306c4218d0715f62b349c48b311a722d0c82e82f119aa4c643d6900915821d945b98e4d27923a8474c8de118ce47dc6ee91cb0b9e0e3c675852f181e3d9c84e90e9006a3ca2566cda118124b948b19318a5b33ab461d8e4f204a30947ba8ad1177e48349f08b3115f6393462f8c091086306c96c8acd16864e24326826b27c63af461d92571c9a309472790251eea2b445df920d1b4249747568bcf09f24f2487491df1b6949768e5925d08fe3b148944ebda0124b94655876500264c646b38d691b0a399c7028cfb256e33746018e391d7a2c646278b8d18963c9a5c6cc3b1d5a4f2477d84131c32397472390551a9e37049d18ea8959b495c7568afb1a0e2b3c5668d3920ba32b4893911d171a280c1068b871e12414266ecc3b24ae40947ba8c2504d619347278ad1177e48348e5925d269a44a466e8b57233246fa66ed3c921d13b169e48ec49c9b3ab461d8c251c9e40947ba8ad1177e48349f08c5f1812210c60d8e4d06f233748c68c3b204a30947ba8ad1177e393c6d09163222a4c628c6cb1d231a4c6495b90f9271235dc9f18f531d7a0ec475a93d71e1a399c84a8db70e56300c6e48d7307de4ddc7fa80b50de64c826b9d2571876383c6b9902515a22efc7278e4d231a4c6487c8c251eea483460d8d9b25b24c4c8e5847f27923a8477d90e90826466c73e8ee122522e6417493c319212e665418ad11d06187c5678acd1732420476f8e691706484c8bb8acd159e3b4c8298bc3196e2e545cb8e471cba3a348038e3504d619344218ea71aee44447a691b10eda08b4195906ea00f401c76f8b591cba3a3470c8e350c9a210c7678d771dc94206840912a9d8b3a848cd90e8a1f3443487c518d987640947ba8c25231a0cac8e54b1da21a40946128e4f1eea2b445df8cdd1c9a210c60d90090026381458e8c3b204a3dd488a8c24963b4c647a9938921f32d0c87c4f539aee383288ad3b1231a472a8b1cc3b122628047238e191cb94836692920d1c994f869f08c25204a3dd44218ad1177e4f248749163068a44528b1d10d1c9e40947ba8ad1177e368c3269389168644825cdcd691735445660d8d9b04e62f0c73387651c4e460a74acdd9222a3a52999c7ad2632486c67d9332a793324c63693c899bb443413587ad27124c645a190f8a7631eb45ce8d512762004a9f0d02515a22efc7ba8e4f184a306c9f08d2f1a5a4c6466e9388a7c33ab46128e4f204a477c5688bbf1eea4f846c48f8f1c3239729f0cead1876477c4218c1b27c24e245a18c0f1c3239747238f8f22c6083498c8e4d173a0de47a9520d983634bc69693192712382c116920c981f495c6075163a7c2458c9c44e4fa04a2b4458e8e4ea6531eb499450ada12a4a7c8568e52963b3ab461290251eea210c5688bbf18364b6457d8b1d179e050c0c88ec50a321cac316843d175a3ab40c88afb18361d940f68e671bf6392c7c08e012632359c6b48cd527462b8485e8412975b48a43d68bad17564c6466a83bf105e4344756913f18d23e2c70c8ce121bd43467ac800d074a4334868909d1c96300c6438e53186a3442762cead0322050c5e78bc31086306c8068ec50eca07b463f93191cce37ec7259119213e3e2c6708db4963b3ab461d8c25204a2bec5688bbf23962c7498c8cd5077e4bd461b8c6d2792396297acead18762fc48128ad1177e30947ba91cb267e4e2458e931919f634cc9898e191cba391c7a28dbf15f633540678bc318364b6497a8f51208246bc1a2862d198249e42708c931d5a0efc6d68afb1df639642098ae1235a2d4a97acbf1001a4bd472690bf174a3e2c822844527594f2675093871bba3a62660cfd919260274874513f9d5a373c7508fd9227e37827c5c545275b324c8744ba5801a498c9418d69174a411258ece1b1c323972612cc3b184a40945688b1d187640949d68ed31f1633045688bbf2792495c61d91751f1640949d68ed3168e33045688bbf1eea30946ac8c171ba219343b68ec71b32472c79f8fcd178a49949208c3b22ea40947ba8c251ba23b1c5688bbf275a3b4c7c58cc1168e1db46cc8f3f1ab2))))) (q (q (q (ReplayFast.packedGroup 6 0x37a47698af322ea2c7c8748db7147a485256fcfdf1146062c1b78e9b15be4d0c7eb8ee1062a104c8678c44a33b4ebc6538f1921fa37a49058ed315aa490c6d3817323d635448c38efb21d2104c8ce8ee10dca2b7c9c04b29a1fa37a49058ed315aa3c6459493af2046408487e8de91e32482c7698ad51b8e329c6568de51efe3a0c30f8ee71f2238d46bc91eb02e6458487e8de924163b4c9d791eb1e32329c39d91b5239e45d44168de51dce2d1c58e91171899458664b919d21d245847584b29a486369a656cca7150643f46f4939c95ab2d1c5a28ad4a2c33b8c87e8de91da64584924c4bb249232b40118e94a33b43f46f4920b1da63c648ba882d1bca3b9c5a3919d1652313288bcb292249423e38086e51fbd458679a8ec5271130566ad8c6318294ec67508e77279243a47b7927b011a46a2905d3af23d60cac65387ad1b3635446cf8b9721fa306c4218b9d24164ec43b28ac100263d4421b91611cce423c674911720ee430c6c38e291826301479f8d8f16ba41d2609cbb31826322422050c3994e4ebc60d91eb1b3e366c87e920b104e10dc7b74ad59dce3792757cb1d279243a2812c00f1ddd3dbe9e48ea121d239dc96b8de0a75f408c8108f1921fa3dfc741861f194e2a0c83c93af19f63dbc6f28ee71a5e244c60d92b71086369c82087651cce409481190211efe3a0c9d790fd1bd241e478c8c1b194e2a0c95b8da7208207b40098eaf0eca423c7338ac1108636fc56a8ca7208207b40098eaf0eca399c560884315064adc8c3837921864f6c9f082e11d524d8c9e48efa95ab2b54653862710864a7c6538bb51b3a2a0c5db91051b7e2bec95b8cd51b4e36b48174bb7a04640846538a8319f63dfc741861f1bca3b9c71a8913266d2b5688b8ad50d2640bc42a93e0a04b3edc2c388e51c6a0de486193db1936388288bcc6d222e392a9f0cdbf0a32329c31391871faa4f848124f6fa04640847bf8e83275e329c54190fd20f233ec78c8d331e8a329c54192b71b4e329c28c8a8315f633546d68dbf230e306c421902f1ede2edc42a8765002607b47338eaf27b62ebc9f09025a7923a8477d8e77040238829d7d0fd20f23c646f48ca715063b4c9d793c120492f6687e8de91da6329c54190792196458c55a8cd0a05f306c3138519205e4102882ccfb1a663fca771cd351a6240927e2c8b30b2a3f0c7e288391dc52fd65fa9104a217442c5ec8bd71fd5442e9438bd317a23faa7f6cded23a531466c8878118a132366c78d5b184206e4646800d1d8e1d746c08c2315363834447923b1fda456c3c0910a9cf7350c9584fad9b1e42ca901d0cf19352cee59d9156a30743f46f48ed31786460a782cd031e0936ce9ad92b71b6548c630f90739dbe39a2782c4851e093cfe5cb8b9520de3cfc8394fed8d663fb28a8c64d182e2e5c5ca8d7d24b6454491851dd950643fc4bf8acf2096345467d8cff242e4e6c8d852579dd2428a577cd8b1ab236146c6915aa26f14d494f5035a06a4394836510da21a2bbc89b4f2fa21a3cba8a4d10d22913e4692b8f90a6b74aac7565175a2ea4d6a591cb231d594b3692b92cc96df44348ee8b6e9c1f383c9014f9d9c1e3e72924d25724912c8692b8b20984f309c7d64ca9987632a294ad25725293aa68148ea9022622e473d4ea99d52104c7458a951d113b3661d8ecca24744348914f5d9eba3ab2670cce11d5930e68ba8c38a7cb45d49f24c41987631027b4cc3b1ed1344e61d8d12a5a73ab461d92d2a01f30ec8074ba398762e8a710ce21205143c68788eaca15330ec8544bf798762fda62ecbf118b92c6e6138b1a996f30ec65b4e479876391a909cc3b24254bfe92b92fea3bf477c7564fd3984a3ab461d8fd297bb2f74756516f987645ba949d2931d59335666a8eaca4f749ec94c535da6ba3ab269fcd3f1d59475e8eb8eac9cbf397c75653c798764f1a965d27b25953d7e61d8f5ea5534aa475652b1a5623ab29cdd25722ea4e6a81cd0391d594f2e88693ca97d72fc48ee8bea97f72fec75653c1a7823ab29f5cc3b27d5435e93d90d6a6c74d8c6125247a48e3ab29abcbf126ad3cc661d8f30a71730ec9c553a7a2ea4e9a921d175248547a661d91e8a2c730cc75653a1a7423ab28bbcc3b22ed4fb68ba93ec9ff33fe4756533797e24cda5f0cbe11d594ade95b8eaca10745d4841523397e248ca91acc3b246949c68ba9270a5af4b5c756527da4fa3ab26a7cd4f1d59489661d9224a46f443491b50a597e24292934d2691d59495692a8eaca31f463c756517f984e45fa860cc3b21812b4e61d8ad2a097412c75651d5a3aa3ab28abd1571d59415682a8eaca3533aa48144cada4ae32b278ccc3b1e312b5656a91a8a08730ec8214f2798763c9a83acc3b20e9435661d90d4988b30ec6225031987640c2770cee12051369e73c8c24a0db30ec8364e9f98763a7a87ecc3b21f943fe61d90fe994730ec8f951b1987646c26eacc271ba93d165f88f44a0cf419c756505da0ba3ab258fd175163d2da68868b689d8744347614b65984e2d9264ccc2719313c1693d8f0498233044651501597e2405266ed10d226d44d68869134a26744348995129a4ae44a2893d257224d449692b91249d8b44348915121a21a44827f9cbf11fe5447692b911c993f304464f4f57984e3d5a7e5cc271f953f1e6088fc69ddf) (ReplayFast.packedGroup 6 0x39a25dcce6b1da53d865dd8bb91ec12ed66859031206e2ed46a88fde9ccb26143858c289d6f29ac95e8eb71fad30a6614910ea68f499486a53bb98464d1c9dd4afd9cba4ebe9d78c1915fa399465c93af1afe329c541920b21fa37a47be8ed319663e3c6a88e47105a3dc45d58fe11b7e267461c8b2b1f692bf66538a831efa482c87e8de9275e32e46bf8ed31966391c7c78e651aa23dc457e8e291b7e29944ce8fb5096638848678c9aa64f4c9c76f4fb5a75e32e46538a83241643f46f48f7d1da632cc7c78bc51aa2391c4168d9f1f763ed46e78dc1165939969d78cb91afe329c541920b21fa37a47be8ed319663e3c7b8818b06de37ec7598e651fb247dc99a8e03082649ec8d44f7da75e32e47be90cb194e2e7465c4f7d9efa47aa865ccb9275e30847b88d7f03da37ec7b290cb1c3647aa865c191275d482e90590cb279243a2865cca719721eb49d78c211ee235fc8658df9187a00348f58f511d0a338a905d20b0826433c64d520b9cfa32e487e8de91da6482c8f58d511e32367c9d78ca715063a6c6d3935b248646a459f917916aa365c5e289fb16ea432c5965179a2f23092782c00f1e093a6e65c8ca7241647ac9d78f7115064b8c8ea91a8a1af36fc86b520b994e2a0c9d78cb91ee235fc5e7852f1f1e2d2c8ea920b219e326a905c4131cfa482c8d48da71aa605cc7f088a303163a6c8358df524224f248744cb9994e2a0c65c91eb16324b4c65c8f8f21fa41e467093c921d23a8465c91eb275e050c6108d9b03224462865cda5275d32e687e907919722c5c7238ca7150643f483c8cfb1b36432c8b18bd9164a475495b90151a6e3bdc9d78c0d184a3ab46538a8318660efc58b9187209e104c77d8ad7186e324a77bc4131cfa369c6538a83077e36b49d78ef7209e309277bd1a91dee49146124cb99972104c8678c9a9973329c54192b715f643f46f48ed3275e033c73e8da719722b0499a91a9001e33526d2d25b1d4137b67588edd0a8a43a28c1c545088a41da88cd0fd1bd23b4c9d7925b068a44646f69182a75f4ebc73e8413230e4f2477d50679086306c80452c3904e4b0a5b8cb711a861b7c8334fcf9aa2361c3728fce95e7365c4f793b4a75f4ebc9e490fd15e6369483c8e2b21fa4ebc9e48af31b4a41e48c38efb082637a46538a831bde40947698b1722c6391c6d683bf001e3f4c72c91a91aaa27ec6cb93b49c5738ac6d34da5a1d2461c77d84131b4a408c81090fd1bd23dfc741861f1dbe329c5418c311da632cc7c78db11b4e329c54190fd1bd230c47698cb31f1e2f146ac8dd10eda305c6c492651c8e20b458c8ddb18723c4c2748ee09b63329c6d892a31d592bce9d78ca70c9a305c8c393c91df6104c87e8de915062bcc6d3932f23d648245798e2b1b4d482683c8c310a5e252c769920926b6354c8d4532f994e2a0c87e8fcd256e41e2579d3af194e193460b918727923bec20990fd1bd22a0c6f78ed315e64cbc58b8fcd1c8e2f6483c8c2b0b6a3f4c59283bf001e24dc7c38e59235236fc6aa91b2a65f4ebc87e8ca723d6409483c8869265d40968f58b19194e4ebc6f78a831b3e4b4a715cca7256e2a0a6f7c8430c9a2f0c6f78d63278f09ac3268c17278e41026edd1eb1aa2360c60b8bc51b123c645818da51ab2329c5418ddb25c638ac8ac915b235236fc6e08d231a06409286bd0d717164c529e3cd59158249949e3520b969647546d38953235130c660b8c311c154ebe6538a83275e2f3c58c8f8f15f233fc90593a11bca4e846df920b194e2a0c9d78bcf1f1e33fc87e8e89194e2a0c9d78bcf1f1e33fc9d08ca71506461c92391d51b4e254c8d4841327923bea744d0791a663ee404993c921d137966f28ee720963a246538a83179e477c7c74e899d12104c8ea882f2352415490d8e97a1d23a246df89530296060c6d38eb11c423a5c1f580cd1d2a06847ab53a1994e2a0c9d78bcf1f1e4e845a58da6a7434ebc9d0920b194e189c2688a83179e3e3c67f8af921fa412c41790551b422ec40098ce919be41e467093c921d14e8690593af179e3e3c6538a8321fa37a47698cb3279243a2905cca715064ebc5e78f8f19fe43f46f48b97172a482c9238da72742408c8108ca715064ebc5e78f8f19fe3dfc74190391e6a4e249238da724162be487e8de902e6252c43493091146062c7a88e9b20d637d480792111da62b548ea904b1ff246a46d68ee308263f549758c0ca74341e49d08ed319524754268862717862ec47c487651582424c6fa92112352104c8678c9aa0734ebc5e78f8f2416329c54190fd1bd240e47698ca91652397c6d34b299786329c2688bcf1f1e2c645cb8b95230e189c5d88f890eca2b0400990931bea33a490893092436353c8d4841327923bea81ccca715064ebc5e790391f1d482e6538a8312ce2d2c6d353afa75e408c8108ca71e3243f46f4920b1da62b549218da702e62ca48f58f7f1d06187c8ba9023204243f46f4920b1da62b546538a831e323dfc7419249194e3c6487e8de924163b4c5418ad521062bcc95493af2046408478c90fd1bd2482c7698ca715aa490c6d386e51b0e05cc59491eb1aa23dfc741861f1bca3b9c25d8f91274e38d4380837915bd49267588ee324923cd49ce9388a2eb45d46f28ee709763e449d38e351af21c041bc8c97233945d66538a8321fa)) (q (ReplayFast.packedGroup 6 0x310c6ee4cb3997641ec6598ed2a3cb1d747ba8e5e96f73f645bd81911da12dee5bd8b95172e41bc6e38b5516ba429472f4b7b9cee3a828ffcd911f613b467ec8ed11b0239dc7504d8d9f863d246c68d8f20ee175486a4ed19cfa177c6d38b551832446c3ae8e5f1eea39dc7504e5fa792396274fcfd91d3d2c0e5818fd91cbd2c0e5818fd91da1397e73e8cb91efe3a0c30f8e5f1dbe39a272fce7d18322a0c99492191ae23d446fd9041198e369c792d2b723d14ca673e8bc3108630645418b1903223d64994800d1ea241046d392b71cbe3c92768ce7d19723dfc741861f1da23b7c7345123a48e397c68a8ca323fe448a768ce7d15fa32e460c8a831efe3a0c30f8ed11b4e37a45bd819108ae2d7460c911b001a1d748668e4b21aa3dd473b8ea096f735c49438dfb1d86446c6938e369bd339f457e8cb921fe3dfc741861f1a4235d46bf8ec31da641ec71a838f246d3b4657d858d1cbe4aa4586cca31da52c9e62c90d49753003490c8d7d183a2ea2581cfd91d3f39f460c8a8319723dfc741861f1d3e4ebc73e8cb91efe3a0c30f8edf1d193a7e6be864d1d3e48647af8ec71ba24d2c5818da69d3f39f43268d7d18322a0c65c8f7f1d06187c0c88f0f223600347638edf269639a46d390ff16074adc72f8cbaa3231cec8c84b0b9cfa2c2a711ce231cfb39f464dc413219f433c64d4f5983223d62852cd8f1f8b1d746c08bff21423f125c8c4bb17212c1e75a8d70972310ec65b4fb38b6a32da64fc20d22512b6e91a875d1ef12c166868fc69bc74eac8cf8de320dd45766c9915ca4274af4985907896cf280465b516f96ce45ba777ccfd1ddd453e6c9914ea323363c63186930a024642567c693004e318c6c2934326a21db488787052215386670c8afc95bb2b7486784131cfa2d647414add8c3e3b7a585cb0b0c3e2b747414b0b96163b7c7344b0b96162b3c58292129c47388c61d8ada9e830d147a04d0f88fa3f2c6878c9e984f13f448e8c2717223eca9f2cb4527c92d9e6709212a583365c9604fa59f4e2d9c7d24bf7a1fe40845418bf7160e2e4c67092130212429283cd0ff201641ec83c8b03164e3a7a583cb07161a484a6b0c8871f533eac2548fa89af71cbc5bf8d7b0e4235847684f41978609ac7a04b659a82130c5b2528b95fa4ebc9458cb91efe3a0c30f8edf1bd23a347668457219a2dec74c8ddd0aa230648f28c6d17122be45f78bf3190e3214941875d1ca238d4693924b180643546d18cdd1b8e4d0c7b74af9a5162dec74c8ddd23ca3b345418af919fe412c6d68457219a154460c8c6d171219bc82a924b1b4243549418c6315760e9473f909d176643946418f6f1b02363c7e88ea2a517373c9458f5d1ced37a67668b7b1d32377460c8c6d1afa3cc46d38ecd1cbe2a0a8f2cb7b1d3237748f2800d1bf637a4453886509e23b3492d845722a22eac81d525ba3ca00346f48b7b1d3237746fd925b18322bf49d78cb91efe3a0c30f8edf1d1a3b342788865114e258c7a88e6921fe3c6c22b903b1b3a0fbc5d58e351a4e2a0c70e8fe51b7e441483d8ec31da537a657e8cb91efe3a0c30f8edf1cd237a458b8e6b23ca2aec674800d1ea237ec92d8b7b1d3237746368c23183238548d78d7f1ed2369c9018d7f183200347638c231c164ad46248ca6a407310490184131fc22aec674875d1c622f1c5e48bcb21ea3e546df91a91a024b2a718cb171bf635c46318e309fc343547f08e351a4e0d145e1900d1cbe2eec8f09037119e2f1c5e48cdd1cae1f7473b51af99722c5c7bf8e830c3e3b7c73491e91c2a30646f48e6b23ca2aec73f875d1bea00348648f511bf62dec74c8ddd18da46bc57e8cf9183247940068ec724b62dec74c8ddd184632e47bf8e830c3e35f47068ca71892443c6f58705191a38d46d38e771a524adc2218af523c146be6208bc3235e34cc5e18f5118da474c69992b7229247828e9cda701d2318c34991d320d216c464d8413235247548f0874b19ba371c10d93431ced46be1a291af1986403486a8d4b177640dc5e68d430cae49b26a1cb7b1d3237746368e7716e6326c9e484131cb2350c18b915723ae36b493791a89ae32e546b84c479ab637ec3ae8c471892467c6b8cb97206d3f862a88c191aea3f82936c50124d92bd61d18ff29c2b32e47bf8e830c3e3b7c7348b17250e38545b98cb91efe3a0c30f8edf1cd22dec74c8ddd0aa230646f491e524b6308c6bf8af51ae2329a57acafd19723dfc741861f1dbe39a458b928715ea37ec4b1800d219a31b45a48c41165e2d1482e8b3122422d245a28af5165e417459890d302f20ff45b48fdd1a6a0ccc73b5121a1aa070c7f08e351a4e1eec6d191209c2b47a4354918e9893312470a4ca7801a3b1c5bd8e991bba31b486a8ca72446369c6e38e7b279239627f0cabb193a00348668dfb03861cbc6e98cbd206d35c657e800d1d8e37446bf8c19157633a46118c631f5a42cc7188e771a4635c46248bc91bd64af47f08e351b4e36fc1f5847d1a563eba6f4cb171b4227048c791e8a3cb32e47bf8e830c3e3b7c7348b1723ca37a46d089c1231e47a26f4d25b16f63a649418ddca3cb496c5bd8e9923ca377287ecad1264e43fa905cb591d06187c76f8e6921fd329e60c8d7d133e4d2a65cccb91dbe187c5ac8e831cfa480c2094cb9a04239a487f5327a64e) (q (ReplayFast.packedGroup 6 0x4a9c620858d0eda477c6a78da123f62e6c6df833320ca4f9c5ba8de118c62fd2727ccb91efe2e9c30f8edf1d194ea658191358c9a2a0c65c8f7f174e187c76f8afd226a39a422b9287275247a289acafd21fa44d462092b7197641ec7278ed2a26b361460b934b0eda0ec47ba8e6727b62d7483a4b0399723dfc5d3861f1dbe3a32953cd870dca24849534e09978638227c2cf851cee3a827c2cfd9183236047c28b03197244d46e391e51a4e2d7c5b086cd1882352483c8b05001a1d7455d8e7f27923a846218d8d1b7e17d428091a921d213f47774b05a4c6446c6d08da919aa2e4c58290a09a4f2c0c7c291351a4e2c0c7c291351b8e429472f4d278bbe3102582cd33119e4d5c1d18b0499ab2bec66a51e59f0a32e47bf8ba70c3e2c0c6c08c1915b639ac89a8f7f174e187c8f28d271c6e3b428f2ced3168a2da289accb91b0244d48f28b5b1a2e47945ad913519723dfc5d3861f1832352483c8d3319ba3b146d191d717862cdc8d485f519aa2e4c4678d8118322b6c6118e371de6446c32b83a5268e35748a14d1798824d745c98d1726ba2e4c69990f1246e443468e8b6315d640547cb8bc31b4236dc10892631fda3b8268bd079198e0abc3ae8abb1bf633a473f896321e2475c0e68d171a4646a4886814b1aa63e5c75190f51b6e11748e78fe70e6e3f8a66ac3bf19a947968f28c41197244d46c08c1918463eb469992b722922e4a7d6d079198e3eb49e48e58a3cb32e489a8c191a9241e46998cb91efe2e9c30f91e517fe38d41c78cdca14b30d48524d499b02331c15783550dca003455d8ce91a9144d665c8f7f174e187c6c08c1915b639ac7698b451d8a345489a8be119723dfc5d3861f1b02306456d8e6b1da62d147628d3320f2349c89a8da318461b9471b8ef32236311c32b800d21aa433462f8c5b0f752f866208af717c20a3c5c98ae719913bce60c8d811c6e38d488d800d0eba2aec8668c9d1cfe32f46c6906d17763bca5fbd2b714162fda585cb0b159d43f673e90fca41739f49054ce59cfa33946518f7f264d4ec664d93b0a2172c2c8854c3b9cfa30ec7568ad11d06187c76f8e69179e3e3c8f98e5d1da62bc49558e78a37b326c8de5001a75e40046dd51ad993646b47564cd79cfa335a710d0cf1c413bd673e8c3b1de92bf673e8ee715f9450e8a18afca6f7433c9bd9028a45748ac9d752179616485a711ce2322d146a664d91a89ef72c2c7bd4ba79cfa3a0a746ce8d275d3b8664d8ee0988339f46d34b939c462c2c5c94e359c6a2bf2829ce231616414a71bce3715f931b673e93af1efe3a0c30f8edf1d193e167c28c6d16063f6473e8d81183232e47bf8e830c3e2b6c6208b55174d3e1673b8ea09f6739f457e8f7f1d06187c71a93570d523eca5d3cdc7174e4f2472c4ba79ab2360460c8adb1846363c6318de30eda2e9c7e24c6d9fb22c0c6368e7d1616388c60c8cb91efe3a0c30f8d8115b631047c28b5b1e9224844d88da724ae428c88d8da121424ac46638df920f2473c505927319f61d847dc904b1a2e2cea958ce7d1616388c65c8f7f1d06187c7358ed32562073457b828f1a3a412c5c98cd115d23e5a7a4ce7d1616388c57e8c191b0237ac7c28cb91efe3a0c30f8c231e92326c7c28b5b1832360456d8c23164e475c8d44f499b4e3d245e18dcb2146446c6638da120f24adc9588b931a3a2bb27a4ce7d19362c2c7118d5919723dfc741861f1b022b6c7af8e6b18463b4c8eb92b1039a0a3c7a491a91a2e34746918b931f623e9c83c4eb19d6237b48748b89088a4a12636ce771d4131a66348c6d250949ce5c983a317e249ca850ce7d15fa3dfc741861f1c6d495e5ad800d21aa310c7504aeda6ae38da7d3cf971f4e2bb46df90151f86368492b8006964f35646c885f51f861dac2ca8ec71bc62e9c5934f8599723e148508a9b27923962850ce7d1616388c5e18d591832360456d8c231b96428c8508cc71bf236849288da720f24adc5c98beb16ea30d46c78c631bc63f127c2cf8515364f2472c4f859cfa2c2c7118c9b1f0a369c65c8f7f1d06187c60c8d8115b639ac7698d591ebe308c6f5828f1e922e4c7d58e7d1936369c1478d591d8e43248878d4d1f6246a44ea88871f2d3eae006876b214636846688ae91f563e5c6df89d51f814d1e00693470eb941e673e8f7f1d06187c5bd9078a4a32f0c6ac8d8118321c148879251178e4eea6e5cd59001a1d747d68ec724ca2e9c86a4fc19f8636448d44f4999364d6c95b8b4b23523ec465d4fad98c63eb27d8cd911aa63ec48ad85949f0b39f45858e2315fa30646c08adb19723dfc741861f124237ac7c28f4912423f047638ba71936356460c8d8115b6308c8ea91a92472364486a8fc518b2378a7e0cc9b1832360456d8f8512420494006876b21463f042808fc31b2249548d44f4997263d244908ec7174e429472f4f49824a00343b590a32142446c7e08da90a024a347a490451b962b7471a8e69041e30441d19078a14b3dd48524f85924235646c08c23257a1b94535876d1d8e3ad475b88a3001a2ed47c2919f18b2318c6328cb518ca318c62c8a6b03da3d845e98b9509ae0dbc4d9907520ee139c0d28c5318ae4af41d88e671ba615443908fbd228234ea65ac76d257a24848e78cb51bc24b5c73b4b7b9dbe39a2581cb0316f63a7a621ce9918da) (ReplayFast.packedGroup 6 0x364c81f8bcb2299353663190791a9a49545dc8a369f534f2472c4ec99736373c6d293c921d21ac41f58ec916d63ea256cc7050a322f0c61a80270d262b6480d8c290762381445f909100264acc89c521da43a344c60c8b9b1b9a009c6d293c921d2484c3b68ebb1edd48769e48e58a42726745cd92bd2426487404e926922dd31864d5917e95b730dc60c8adb184631827d9cfb30e0a3c3c9e48e589f6732e47bf8ba70c3e3b7c7348d131f664c7460c8d7d15b6308c65c8c3718c6009c3498f0f14d641e492a91a91b2e48e496090b322060494913909f229e1db425a8e929f674f2472c525599fa49547d98b929e1f30646be8adb1846356461b8027221e3186630876c97532ea490c800d1afa30745418b97172a43f4916876d07621934787819108ae399c81a8b4b1eca31f46208be90a6a42b2916ca8321fa48b256cc02715b12ee696091a8a38f35f460e8cc7055e223c0068abb1bf63d4467491c69ac32e6c1f58cb9256e110c6b08b9298c33b1c006922720ee31846c98de29bd7308c6be8c1d17fe31246f5531d97fe0a4498e800ca0371a4c01385190e0a406a7c2d27b235148b66be922c973732e45cd8f7f174e3e1470c8f2f1e692e6e65c8f8517362ee46368b91224a3dfc5d38c1f1ab2386479a8d8517864ad43b683b11d8e390c7028f0d1cce228c197801316ce41e4447932b25a20a448f38c8120da2f245e58d0b12d23fda836d06d17763c744c28f9f1b16467a968cc1f1b0a3dfc5d38e191e6a4ad43b68e4307623c347338dcf16ce41e444792d11b423814009932b1d8e0cbc451861f1dbe39a46ac8e351a4a353c89491a91b5236440a58d5322b6342c5778c0720da2eec04d8c7d1f3d449673b8ea0972332e47bf8ba71f0a2ee470c8f3518da2e6c6e78d131e062d1c7bf8ba70c3e3b7c7348b91163e449c8928c411a4234946d48e35182e0a449a5876d27b60ec25b3cd851efe2e9c30f8edf1cd2373c6978b67225236a45de8d2f1efe2e9c30f8edf1cd22d9c8948291133e38d46a7820d0b9e46a465b918f1bb24fac8809074977b2ef48368bc7197a2bbc71a820d196e463c6f08ea0a56b4ad454d8b7ea7b73c3473391e7997a2ef483652d19d8e381475a88a30026471a5dccb9b19722ee47c292d11cee3a82968cafd25a209ac60f8a8321fa2e5c5ca864d1086479c3b683b11c0a41bc733801327b6384c9148b5b17d22fb483a909918a6300a968cafd150643f46c28b97172a373c65c8f7f174e187c326922d0eda0ec4763906f1e1a228c58c8ea125a24d0c4bf852f249a38d469293c921d2477c6728ed3168e14e489353439b0a2a0c87e922d0eda3a8462193eb25a22e545cb906f08ae390c24683b11696310429a9343279241d48748315226e32cc7eb8d9d1a5e33ec0bb8dbf1f6d2dfe9e48b551cb149361b98ff512d24932916c64d182e2a0c6e8934b169631025dccf7f174e187c76f8e8c973732e45cd8c6d177248b45bf8a9b19e92dfe65c8f7f174e187c7508edf1cd2310c6c28c1f1f0a386479a92b50eda3b1c7028eb516fe48d4451876b002638d469293c923fe3b1c3b58e430eda32e47bf8ba70c3e3b7c7348c431b0a307c6cd8d9f251a3dfc5d3861f1dbe39a46c28d8f18c62c2c8808fc317ea31048d48dbf1bc233f4965528da0ea267c94692b717ee2e4c87483a318a248cc8d4528d98821c147638125178636149469013218d47fe83c888f23fe4a5c8e391a921d2466c6d08d4ea45b39dc7504d4f9a4a353c64f8cb6a56b3dfc5d3861f1dbe39a46c28c1f256a48b4887923b20f2368c3828e351a5e2d9c62092b717260e8c9ab8d0d19f249b47e34b7f9d8e1dac1d88f0d0eda36145bf8d7a96cf244c5b351c7a38e4684818526d841a32da946cec70ed61db4946926d20ed4f9e9f38b5b239d4a5e1998669252d33d69e48cf497732ee473b8ea097732e6c6898cb91efe2e9c7c28e191e6a31b430f8f031dbe39a458f8c41124232e47bf8ba7173631b47c28e191e6a2d5465c8f7f174e187c76f8e69177226748c893c91cb12c7e5a3828f163e0a3c5a3938a963f2c7c65b4b7f982e36146ac923b0eda3b1c3b58b7ea32336148c893c921d1344e65c8f7f174e187c7698e6b1a2646da9c5c43b1f312ee65a38cb91efe2e9c30f8bb9168e48ec3b6923527163e625dcce351f2232dc21d8f989e0732e47bf8ba70c3e2bec57b8f03177135ee83a88491af643625bfd2351b1e318c5bf8de31b1641da709ca831c26310495b826b183e2f0c5cb8b950eda3814837801309a238b48048f1d045a261421e8cbb26a2477c5ba4e13983e3614709892109a22c1c7174b9b96aa2e6a86cd0d920ed2e6e5cd906527512e6e73b8ea0a7534ea45cd8dc715062e5c5ca8f85160647bc3b68ec720de228c3b5913512fe14bc8ff92a723522bf48fd8c3aa75339dc7504b9b9736419473b8ea097372e6c5418b97172a3e149d48e4f182e19344bf8dd10eda0ec4763906f1cce228c3b58b1908ae14bc9ed92a727d631048ff91a923ae4d6c7698ef523f63392832cbc31836210c5cb8b9520ca361432691e704d632ac3b683b11c8638148378e6700262fa45f693db1e3a42646018985087a314c9a89042a0cb32e47bf8ba70c3e3b7c7464b4ba56e2d2c65d4b9b9cee3a828fdca831ba23b1c3b591ff2352340c4bf88a30a5e)))) (q (q (ReplayFast.packedGroup 6 0xb846ca93b49c332d645d3861f1ebe408470c8afd23da2f6c6204e199c3231b479a8b171f6635f4912800d16b22e9c30f8f5f204230546208edf1cd232dc8bf8fb3244a00341478cd11f664adc9ad90792352433c6dd93ae99a32e4c1118cd11b4220b47649262a2ff442c7248c7b1c6a373c7ec917f1d9130565e98bd11f6642a45ae90312182305462f90431afa30749d5876d244a00349a48027254a119498f8f23223631d47b74c159f663cbc5e28c1d182a381c62c9042a28f365c8a34bdb9f662a0c5ac8ba70c3e3d7c76f8e8d17b64cfc95b858d260e41ec6d98ed323520a3c6aa8fa51b7e3a8473b83eb0d62008471d8e211dc23b6c9e490e8a3db3ecc7978bc523da37345ac8ba70c3e2d7476f8afd1d1a30646ac8ec10eda3b1c9329075001a009c8518ebb23063dba851cfb31e5e35646be90a3263a489c5f1915b1b2641da8f6cfb3178a2d645d3861f16ba3b7c57e8e8d183a35f47608bdb23da3cc43b68e7720ea00345c08eff1d763b7494286df227e489a5c0cc691cee4f9c7588b80a3db3cbc6ac8c6924ca24843b691ec979f2f3c7d94b17962e3eca5e8cbd11f653cbe6c48fb297a72f4c7d9cfb31e5e32e466e8e6b265232e47bf8ba71c323cd47d98b9b1a7e308461191331b9e2efc65c93291f662e6c10d8e6b1efe2e9c70c8f351a7e308461191331b9e187c7049079279248dc72c91d5071e318c6ba4bbf98824adc5df93c920f246a472c8d7f1746331c6cb8d5b18c6378c3ae4cdd97262e6c7d98d3504361d2c66e532995fa32e47bf8ba70c3e2a0c7358edf1cd230848998dcf265248646b88f511bf641046638f25188139ae7358d1320e644ca689cb451a2539ae77a8b451da541ce5418fb3173632e47bf8ba70c3e41cc6e78e6aa0e731043ee9073224539ae5418b9b1f6634d465c8f7f174e187c5ae821b1d863b4c60c8e6b1dbe115c0c88e691bd2446c006875d15763ba48668c9d19d2392c83a8c6321fa17b40b98f1725e6357c6df91a91c6a350423e8faea1fb43f470f8cb91efe2e9c30f8e6b20f63a849e491d519c24b3c73e8ecd150633fc94592471b4d4b3e8d490e91bc2259c43292cea26732e47bf8ba722662e5c70c8f35197232645c98b9b1f6634d410d874b19b932665cd8fb31a6a086c64c8fb3173634fc9e48e591d42086c6108dcd19721a4c6ea8da51d923dbc96b927b1b2631e491791a9163641e415783551aa64e8c9914dd598c62e6c7d9821b197230846118f7f174e187c7049079246e37541c78d75a35238d46cb8d7521662ffa5cbd13315fa2a0c7d98b9b1a7e34d410d8ea12792310c72c8c9918422a0c5cb8b95173641043b281ed1ea237dc84d8dfb1eb231fc7008ec9208e359c93d8c7915e646a264ccc41248e32645b68cdca26744cc5418b9b1f6634fc5418fb3173632e47bf8ba70c3e3b7c57e8e691eca2a0c7508c1919723dfc5d3861f1dbe39a487e8b9b1f6634d49e48e5904363b0c6f48ed3250e387c0c88f5d19fe48bc6f083291b263f2c6a091a91ef21a8c3ae915d1bea3b2470b8b1b196544ce6898b459f662d145cd8d35043644ca7b2cc410fba448a7bccf791eca3b246d0927c9f672d545cd8fb3259a3a847818c30a59b32e46364c31997230c49668c1f1ab22e6c6988dcd17861db4702923500264f2472c8c6315b231046b08b6520f246a46c1888f1b2e4cac6f18d8b1edd2f0e7508cb918624b345cd8d311efe2e9c30f93c91cb22f0c6208d6107d641e47a58da3052238d423e8d0f1f96173c69e922e95b3318c60f802715b21a4c9064bc398c62f0c60f8d590e0a14640138ad90d2638e46b18d69192a441c81e81ed1a1130c65cd8ea11e064b3465c8f7f174e187c76f8b9b1cd230c45418def18824adc8f490fd1976477c7508d311eba37846f78c410c9a09ac60f93c91cb243a46c984f91c3a3d0425a8d6716ca46a403e93a29e07008c0d0922ea59b2e6c9668b9b1e06008c0d0922f1d413c0e7818a831a0e3a8465c8f7f174e187c76f864d1cd22c3487e8ddf172e2e545cd8d31279239648748c3516961db41d88ec720de228c58c845716e648bc6339295168e3b4c70f90971b42280483d92171b064bec9848ce4a12f2a0c67f8cb91efe2e9c30f8edf08ae425c84a8e671e1a19347348b9b1a62373489490551b52173c4178c031c6a47747298d7707de3fd484c8a2d22794a5684b8f0d173634c46e68cb91efe2e9c30f9295224e36a42e78da11c6a4d946bb83ef1d492d2e60b8a831ba22d2c620802726154b3668992cd004606849178ea099cb46a45b28c4096e73c0c69c8b9b1eba2dcc67290531da6388c5a38b3c961b2e6c8ef8ecb16194b365cd8cb91efe2e9c30f92cd1dbe39a27d9cb551f653b266d293c921d148be9178e989f6732e47d98ec915fa2ea4763922c9d9332e47bf8ba70c3e3b7c7464fb398da32e47bf8ba71c323cd47d98ec919723dfc5d3861f1dbe39a46be8c19243a2b649e48e589d933b246204fb399723dfc5d38e191e6a3ecc6208fa9238e358483c4fa99f5232e47bf8ba71c323cd47d98c410c3e3b7c7348d7d184630645cd8deb1c6a34ac56d8c491d424f2485192271d3235846ee9079138231848744adb9ab235f456d8c19221e37ac61b8d13188235f46118d59197235348228b9b24722c8c8d45045801a428c9138923208a) (ReplayFast.packedGroup 5 0x133c73b8e351bba048c8e55053a0a6388c5ee93b12792361c72c51dd95fa2c5c7468dd11d8e228c6c18a830b1a2bec73491dd26b64fb48d48f991b424bec8b28e7d1d2d44767d98afd02e635445418ad1174e187c88e4f9995fa22c429c8f989d5f3abc57e511da23a34c46928e77211e38d288ecafd1f662c8488e8f031b423f3c73b507b962e2bf45418ad1174e187c7af8edf1cd23a3483d8b1715fa3ecc6d58bcf15062b445d3861f1dbe39a48ea91a917f64adc67d8ed3188245dc29a8913266e38d472d876d1d8e390c8358df5266a049424692111f7d41ee83d91b127823b4a69ccd3915f936ae6d58afd9f662bf49b693cb1afe354436d9225001a228c32c8e192302438c6c092631b9e2f146589049228a46a41aa843718824a1469a8b64a0932f445e98fb315fa4894006936d27961b6c6bf92631b9e36048718d51218238645e28cb1228a46a421b8827252641249428de11bb22b7469a93e7184e482c734899d2042442a9e5d3cb241640829e5cfb315fa48949b693cb019e32c48d48e4919aa3dfc5c99079174e187c58b8fb319fa38646998d8115fa4db460c92251dbe38d47349357074632dc0848ff31d920be46348ba49b033ecc57e9225001a4db46c08fd924c54f2e5e98b1717a22bf46528e1916b22e9c30f8f5f2042402c9e5916a99ab2f4c58b8fb317a22bf49b68ca5244a38645688ba70c3e3d7c810900b19aa4adc8ea91a9237a32c46cb8da1019e1fc45ba93e522d52bf657e8fb3150638648208c4126ba47548d491ad228e40028d6ca8315a22e9c30f8f5f2082310495b907b1f662a0c8208c4123aa46a44fd8bc515f646b42c68c1916ba4aa49238ed31ade365c067930f1e4e452a7eccdcd1fb1361e5e98bcf0dca361c7ba92a50e76062c19b8bb51fad491e7d98a83208231048ea91a9248e345457d91ad0b1a30642ef92a916de3b4c6df80cf1fdd41065ae8fb3208230645418b5518c64b8c5aa8c6318322c5c7d98ad1174e187c7af8ea127923b7c73b8e691a6a3b0c769907b22ee33ec7a28c5d1b7e3b248748967258d4b8e36d817325c646a4681800f1d663f6493d8ec89d673ecc6bf8d510db62f1475991590db6323a8acc75d157645646748dc121ae46aa820cfb318322a0c06790411bf62b047ec8ec9266a3e12631cea12792310c6318e589bf73cbc7d98bc5183241046fd8ac103da35949324dfb9f6630640679041158207b46fd8c7b250635a46d7907698c71a4c6318d811eea363c39d875d1f8a440c6ff8637213d4db67d98ef526d93a1e7438c6d21fe40826b2cdfb1aca31ea9d8cfb31d424f249d88f6f1cee43a493d91a91aaa)) (q (ReplayFast.packedGroup 4 0x3d4c9158c9f1c6941ee83d8e8717a62c5c57e8b59174e187c60b8ca52416335c76f900b168e39a46978cb724e224549cd5079a0fa41e260bcbd117a63ecc60b93ab0eda40c46a88c4315ee4af40d2802718892bde6208bd315fa329466b8af719723dfc7bd8b1e9aa32f4c5e88b1715fa3ecc5ac8ba70c3e360c6a88c1727561db48608ca524163b7c8108e6922d632dc5a38f911c6a0a449a58c4124e222c496193e6a46332e47bf8ba7246232da7bdcba72461335e5e88cd71ef6187c7af9020a0f73ecc57e8b1720f62a0c5688ba70c3e3b7c7348e8d182e19346e88d8312fe3f341d88ec71e1a34e47d98b1715fa41ec5418ad1174e187c76f8e8d1ba23b1c451864d182e3f344bf8d831cd23a848ee8b471da645dc75793c921d211749bd82ef1c1e3e7436f922ea3bb3ecc58b8afd15062b445d3861f1dbe3a8483d8e8d1ba23b1c451864d182e3f344bf8d831cd235448ee8ed322ee3abc5908d311a4a39dc71a87011e223f7c6d08dbf02964bfc8d48f05245d34e66208ea11a722d1c76993b1279245dc372892121d2371495e8e0500263b1c09288a31d6a1db475b8a6b1b06356458c8bb51ec2467c6118d891ad6478a8cfce65233d34e658b8d391d5e377c4518a8315f6414c57e8e9915062b445d3861f164244746988d251b52) (q (ReplayFast.packedGroup 3 0x2e9c30f8edf1d193cbe7978edf1d193a1e7438bd317a23ecc57e8d8320f234bc9d58ac115a642a49128c1b162e244c5e08ea11d5e4f2489490e9099e48bc5c4929316e23dbc8d48e59153644025e0cafd1f6634bc5e0834508fe209c6588cc3229646a43828d051e8a20dc6204b17962e48c26c1cfb327561db491288a30cb2360c7a5832b111e0a448e04f2f9e5e3ecc58b8afd15062b445d3861f1dbe39a4135864d17823a849e3934d18823abc95b91b1279243a41778f5315fa3ecc22e82ef1086306c5e0876d1c0a37d400990671e3a2f9c5f1872b087a3b841748f9b1f7613f46df86b123523fa46c88e769ea7) (ReplayFast.packedGroup 1 0x34b483d8b6920f62d0c57e4d2da0f634b457e507ba0f63a1c83d8a8315a22e9c30f8f2f1f662a0c83d8ae315a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x5000000002000040080000000000000010480000020000400400400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x5000000002000040080000000000000010480000020000400400400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
    exact Bool.eq_false_iff.mpr (fun a => (j3.mp) (eq.mp a))
  have b23 : plus l z d 23 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 23 = true ↔ _s 22 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j4.mp) (eq.mp a))
  have b29 : plus l z d 29 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 29 = true ↔ _s 28 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j10.mp) (eq.mp a))
  have b38 : plus l z d 38 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 38 = true ↔ _s 37 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j8.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun a => (j7.mp) (eq.mp a))
  have b56 : plus l z d 56 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 56 = true ↔ _s 55 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 55 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j12.mp) (eq.mp a))
  have b87 : plus l z d 87 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 87 = true ↔ _s 22 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j2.mpr trivial)
  have b93 : plus l z d 93 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 93 = true ↔ _s 28 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j9.mp) (eq.mp a))
  have b102 : plus l z d 102 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 102 = true ↔ _s 37 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j5.mpr trivial)
  have b120 : plus l z d 120 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 120 = true ↔ _s 55 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 55 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j11.mp) (eq.mp a))
  have b121 : plus l z d 121 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 121 = true ↔ _s 56 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j6.mp) (eq.mp a))
  exact peel_all [8,34,46,58,77,103,106,112,175,186,205,240,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b23,b29,b38,b51,b53,b56,b87,b93,b102,b120,b121]) rfl
