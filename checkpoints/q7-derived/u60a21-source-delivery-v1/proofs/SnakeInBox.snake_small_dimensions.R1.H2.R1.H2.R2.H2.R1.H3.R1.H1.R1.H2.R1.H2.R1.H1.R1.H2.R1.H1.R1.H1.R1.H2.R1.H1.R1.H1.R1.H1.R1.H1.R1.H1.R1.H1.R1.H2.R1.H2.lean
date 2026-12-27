import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 55417431)) (leaf 4358501)) (.fork (.fork (leaf 49796268086) (leaf 136903762043093)) (leaf 4260105))) (.fork (.fork (.fork (leaf 47514288148) (leaf 4440541)) (leaf 965653078595662189055595044870)) (.fork (.fork (leaf 50601672770) (leaf 51129505521691)) (leaf 460288582399)))) (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 134702322327605)) (leaf 4309361)) (.fork (.fork (leaf 453979579121) (leaf 62125695688749)) (leaf 141304224751809))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 40266702889)) (leaf 663578176264681548157429039108)) (.fork (leaf 70927023825015) (leaf 62128917192721))))) (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 55810695)) (leaf 52883652708)) (.fork (.fork (leaf 31339772813353) (leaf 4407755)) (leaf 106113677910169))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 861672761804897222335639683100)) (leaf 639)) (.fork (.fork (leaf 4489725) (leaf 86322065875085)) (leaf 47245819920)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 4456935)) (leaf 123705863938193)) (.fork (.fork (leaf 132506789404841) (leaf 140203907735783)) (leaf 1109271653573446052925511303232))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 140202833862863)) (leaf 55958169)) (.fork (leaf 458543538941) (leaf 4424081))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 9 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 6 [5, 8, 2, 14, 38, 70] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 70] (by decide)) (by decide +kernel))⟩,(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 120406925860891)) (leaf 4432411)) (.fork (.fork (leaf 136905372803241) (leaf 136904835915945)) (leaf 53331750412365))) (.fork (.fork (.fork (leaf 69825498701911) (leaf 127004935774343)) (leaf 443509318355)) (.fork (.fork (leaf 4407767) (leaf 85218258296859)) (leaf 66524279119913)))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 62129722662957)) (leaf 99517413531813)) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 4211031)) (leaf 141304358985919))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 727958917284696616160911966214)) (leaf 1188499817268446144018875940960)) (.fork (leaf 76425118900227) (leaf 4440565))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309261) (leaf 47782756376)) (leaf 54532587)) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 97318389293101)) (leaf 65426915254343))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 133605898084451)) (leaf 46843117578)) (.fork (leaf 132503030833297) (leaf 1228113899115955196763739390064)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 4292929)) (leaf 4210987)) (.fork (.fork (leaf 64328477483107) (leaf 1158785629363652716749034913876)) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 450892194535) (leaf 4325753)) (leaf 48588161060)) (.fork (leaf 48856629288) (leaf 62129856700463))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 0 3 (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [44, 35, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (missingC h 17 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 4334095)) (leaf 4276533)) (.fork (.fork (leaf 138003407790235) (leaf 445120127705)) (leaf 132506789159081))) (.fork (.fork (.fork (leaf 154) (leaf 4374811)) (leaf 123710025179351)) (.fork (.fork (leaf 53330676293663) (leaf 54499815)) (leaf 66528440164439)))) (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 131404458745903)) (leaf 1010224360840251973481320841240)) (.fork (.fork (leaf 469013799703) (leaf 69823216607263)) (leaf 56351433))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 131403384938543)) (leaf 822024830477183337389646970892)) (.fork (leaf 68727597867061) (leaf 136904835899593))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 123708011454621)) (leaf 106114751783085)) (.fork (.fork (leaf 4325683) (leaf 137996964618331)) (leaf 125909315919971))) (.fork (.fork (.fork (leaf 42817151055) (leaf 140203773255855)) (leaf 136904298930377)) (.fork (.fork (leaf 641) (leaf 140204577906811)) (leaf 70927023825007)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 13745036271621)) (leaf 52229017165851)) (.fork (.fork (leaf 57662313) (leaf 737863646672391243276268879882)) (leaf 172))) (.fork (.fork (.fork (leaf 4440523) (leaf 119311307448473)) (leaf 653673446877058986333161201670)) (.fork (leaf 101716972740661) (leaf 4391245))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12, 20, 36, 68] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 51157071) (leaf 403910255337)) (leaf 871577492225609516479488393248)) (.fork (.fork (leaf 96210421899303) (leaf 40134926082057)) (leaf 455590388467))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 101717107974297)) (leaf 4587989)) (.fork (.fork (leaf 69823216672815) (leaf 473711993635)) (leaf 99513654485043)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 475188568873)) (leaf 136905372803303)) (.fork (.fork (leaf 44535388905489) (leaf 138005287166179)) (leaf 123705863905425))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 48932092846089)) (leaf 66526426882133)) (.fork (leaf 58399683) (leaf 390084141765))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 4243797)) (leaf 55401045)) (.fork (.fork (leaf 130303739125805) (leaf 4440501)) (leaf 110510650499207))) (.fork (.fork (.fork (leaf 4260137) (leaf 841863304062557166928214507588)) (leaf 65427317907539)) (.fork (leaf 4325697) (leaf 4571545)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 96211495690287)) (leaf 140204578857083)) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 66528305913909)) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 139105067229307) (leaf 625)) (leaf 841863303177095435342177665044)) (.fork (leaf 130) (leaf 831958574674831012416107118608))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC false 23 9 (by decide)),(incC false 13 27 6 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [4, 28, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(incC false 4 9 2 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [24, 31, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 56, 8, 104] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 767577834835439091427274178582)) (leaf 57729259741193)) (.fork (.fork (leaf 134702591025205) (leaf 461630923525)) (leaf 96218475782191))) (.fork (.fork (.fork (leaf 123709085524113) (leaf 1025081454921766890906921844766)) (leaf 4522397)) (.fork (.fork (leaf 14844279480323) (leaf 87421711769627)) (leaf 4210983)))) (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 53328528793617)) (leaf 66526426767385)) (.fork (.fork (leaf 92918464454791) (leaf 1010224360840251973481320742936)) (leaf 4243739))) (.fork (.fork (.fork (leaf 42145980485) (leaf 35736342749209)) (leaf 110512261111943)) (.fork (leaf 631) (leaf 131403384971311))))) (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 29140078338053)) (leaf 123710025162959)) (.fork (.fork (leaf 4424177) (leaf 46734412161093)) (leaf 4358451))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 52451565)) (leaf 123705863954577)) (.fork (.fork (leaf 127007083520135) (leaf 55531042086981)) (leaf 58384695)))) (.fork (.fork (.fork (.fork (leaf 49289067) (leaf 42951385169)) (leaf 68725718556749)) (.fork (.fork (leaf 647) (leaf 47380054034)) (leaf 55024167))) (.fork (.fork (.fork (leaf 400822870753) (leaf 97318390276241)) (leaf 111610833232003)) (.fork (leaf 4211023) (leaf 4456873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(monoC false 30 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(endC h 26 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC false 13 5 (by decide)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(incC false 11 23 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 56335047)) (leaf 136905372803273)) (.fork (.fork (leaf 35738356211743) (leaf 30239724216359)) (leaf 4440493))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 140204578824415)) (leaf 4538785)) (.fork (.fork (leaf 1208302022488926717672722595944) (leaf 106115288703129)) (leaf 106113677893785)))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 34638307647519)) (leaf 4325759)) (.fork (.fork (leaf 42686259806) (leaf 643)) (leaf 55827081))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 4489645)) (leaf 62128917192777)) (.fork (leaf 931005867408065628105368862776) (leaf 39192829977))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 4211027)) (leaf 4210967)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 125908377215173)) (leaf 1119161876109595754168954421316))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 4473337)) (leaf 407131874031)) (.fork (leaf 4342091) (leaf 80823165411331)))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 137997233135739)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 137997233119323) (leaf 4292877)) (leaf 4227441))) (.fork (.fork (.fork (leaf 58384741) (leaf 4358445)) (leaf 4391251)) (.fork (leaf 935920755438411884356153589818) (leaf 4342033))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 100, 84, 52] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(incC false 15 30 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292957) (leaf 26941055115281)) (leaf 47797941)) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 53332287348821)) (leaf 871577492225609516479488393296))) (.fork (.fork (.fork (leaf 50198970428) (leaf 140200686117023)) (leaf 4260193)) (.fork (.fork (leaf 131403384741935) (leaf 7129)) (leaf 53957525620)))) (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 70926084087873)) (leaf 96217938911367)) (.fork (.fork (leaf 62125695672361) (leaf 53331750412305)) (leaf 62128917192781))) (.fork (.fork (.fork (leaf 4407727) (leaf 56154801)) (leaf 4342043)) (.fork (leaf 4506031) (leaf 44025258081))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 99513654517813)) (leaf 69826572574767)) (.fork (.fork (leaf 120407060602907) (leaf 58384737)) (leaf 132505178595473))) (.fork (.fork (.fork (leaf 470893077275) (leaf 1109252612881106658073752371264)) (leaf 4440557)) (.fork (.fork (leaf 4588017) (leaf 58384767)) (leaf 100615582834823)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 4424137)) (leaf 464718308107)) (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 58384705)) (leaf 50735906884))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 87421577420827)) (leaf 131407143362735)) (.fork (leaf 88521223397517) (leaf 4276531))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩,(monoC false 5 2 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 29 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (missingC h 57 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (missingC h 33 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 141304358985967)) (leaf 473846227747)) (.fork (.fork (leaf 53017886822) (leaf 141303956119769)) (leaf 31339772813337))) (.fork (.fork (.fork (leaf 673) (leaf 926053502751125314043747418166)) (leaf 53554823278)) (.fork (.fork (leaf 44535523123217) (leaf 4227381)) (leaf 4391243)))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 945862961526514563876414799934)) (leaf 53778831)) (.fork (.fork (leaf 141304358985951) (leaf 53332555702301)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 55630449)) (leaf 70927023743073)) (.fork (leaf 140204578824383) (leaf 4456897))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 50467438656)) (leaf 615)) (.fork (.fork (leaf 4243837) (leaf 4260209)) (leaf 822053845287149898848545570828))) (.fork (.fork (.fork (leaf 4489723) (leaf 50064736314)) (leaf 51944013910)) (.fork (leaf 130303739076653) (leaf 133)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 135805324288227)) (leaf 124808194449539)) (.fork (.fork (leaf 140204578660475) (leaf 4276569)) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 50075595) (leaf 822053844696854088489839919116)) (leaf 49930502200)) (.fork (leaf 4587985) (leaf 4243757))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩,(incC true 28 56 10 (by decide +kernel))⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 51, 43, 27, 123] (by decide)) (by decide +kernel))⟩,(carry (missingC h 54 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 17 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (missingC h 27 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 69825364353055)) (leaf 4473315)) (.fork (.fork (leaf 4506083) (leaf 4292891)) (leaf 91819355463811))) (.fork (.fork (.fork (leaf 54860307) (leaf 67627683438643)) (leaf 911196408632676376074215096368)) (.fork (.fork (leaf 134706081079523) (leaf 4309321)) (leaf 681)))) (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4972590)) (leaf 132507192074449)) (.fork (.fork (leaf 4571573) (leaf 86322064891931)) (leaf 119311441764553))) (.fork (.fork (.fork (leaf 4588005) (leaf 139103322218709)) (leaf 629)) (.fork (leaf 52212482138) (leaf 478410187567))))) (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 43354087511)) (leaf 635)) (.fork (.fork (leaf 4227361) (leaf 1109271653573455062323789299776)) (leaf 106114751766697))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 762606125262424593148619816980)) (leaf 439079592649)) (.fork (.fork (leaf 4211071) (leaf 4489665)) (leaf 133606032564323)))) (.fork (.fork (.fork (.fork (leaf 123709890961569) (leaf 43433863553039)) (leaf 40134925950981)) (.fork (.fork (leaf 4522423) (leaf 29139004465157)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 4407775) (leaf 4489713)) (leaf 53332287299617)) (.fork (leaf 655) (leaf 139105066262651))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 901291679798411096616602468428)) (leaf 4358505)) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 4571575)) (leaf 473980461859))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 7147429601283)) (leaf 70926621139049)) (.fork (.fork (leaf 68727060930605) (leaf 136904835899561)) (leaf 69827109511255)))) (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 4292961)) (leaf 4301323)) (.fork (.fork (leaf 106115691372719) (leaf 61027123585063)) (leaf 891386950410734484999266435112))) (.fork (.fork (.fork (leaf 4456857) (leaf 62127843434573)) (leaf 57727112241161)) (.fork (leaf 4538777) (leaf 134702322573365))))) (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 54893079)) (leaf 72019286728707)) (.fork (.fork (leaf 4489697) (leaf 68727732084829)) (leaf 4309293))) (.fork (.fork (.fork (leaf 4243787) (leaf 451026428647)) (leaf 4588001)) (.fork (leaf 4432411) (leaf 757673105447744466510940487698)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 54712833)) (leaf 137997233119347)) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 135805726941411)) (leaf 65424633258007))) (.fork (.fork (.fork (leaf 4424185) (leaf 58384671)) (leaf 990414901474535384244131266576)) (.fork (leaf 55073325) (leaf 139104127590573))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60, 36, 20, 116] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 20 [19, 4, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(endC h 14 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 57252663)) (leaf 6425)) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 127005338443943)) (leaf 56138415))) (.fork (.fork (.fork (leaf 4391291) (leaf 4391277)) (leaf 119307280490633)) (.fork (.fork (leaf 4571549) (leaf 931005867666333557036501762104)) (leaf 4235779)))) (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 26941189365801)) (leaf 5014110)) (.fork (.fork (leaf 851768033450251791294590943256) (leaf 443777786579)) (leaf 54335955))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 70926621089889)) (leaf 141304224555201)) (.fork (leaf 1228113899115946189564484649072) (leaf 106115288703145))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 4440499)) (leaf 123709622493385)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 1247920940039705221737177874552)) (leaf 4522465))) (.fork (.fork (.fork (leaf 4506097) (leaf 466060649233)) (leaf 136904835801289)) (.fork (.fork (leaf 128106594902153) (leaf 4555257)) (leaf 4440517)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 68725987057749)) (leaf 47235773)) (.fork (.fork (leaf 1168683104938148213610415063128) (leaf 137997098901595)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 4211019)) (leaf 99513654485013)) (.fork (leaf 83022322917507) (leaf 470624609051))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩,(limitC h false)⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 68, 108] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩,(incC false 2 5 1 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276585) (leaf 125906229502117)) (leaf 35738356211759)) (.fork (.fork (leaf 69827243728991) (leaf 861672762837914890463374573596)) (leaf 53332690051153))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 95118293082253)) (leaf 50632719)) (.fork (.fork (leaf 443643552467) (leaf 4243805)) (leaf 18144022454295)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 4465183)) (leaf 645)) (.fork (.fork (leaf 58203051) (leaf 57629541)) (leaf 4522419))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 66528037642341)) (leaf 96214716899343)) (.fork (leaf 96218744217647) (leaf 121506840682651))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 70926889607277)) (leaf 4522421)) (.fork (.fork (leaf 4292909) (leaf 4505991)) (leaf 35736342700049))) (.fork (.fork (.fork (leaf 58384681) (leaf 4358523)) (leaf 1158785629363639204299945443412)) (.fork (leaf 4309329) (leaf 4227345)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 4391293)) (leaf 4440531)) (.fork (.fork (leaf 44) (leaf 1228113899115955198962762645616)) (leaf 950815326183454877938036244544))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 92919001325703)) (leaf 4325755)) (.fork (leaf 841863304062539150880236142612) (leaf 95119232573485))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38, 62, 14, 110] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(monoC false 20 10 (by decide))⟩,⟨⟨(incC true 8 16 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(monoC true 27 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56, 48, 32, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 53188935)) (leaf 4325725)) (.fork (.fork (leaf 40132468775) (leaf 140200686117047)) (leaf 70926889394241))) (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 136904298930391)) (leaf 105015105675311)) (.fork (.fork (leaf 53332689936415) (leaf 4260113)) (leaf 62128917192783)))) (.fork (.fork (.fork (.fork (leaf 831958574674898568059919335440) (leaf 4538781)) (leaf 35737416605737)) (.fork (.fork (leaf 4358513) (leaf 4366867)) (leaf 4506089))) (.fork (.fork (.fork (leaf 1178595087991454503742496931932) (leaf 4440477)) (leaf 67627683438675)) (.fork (leaf 110511187435657) (leaf 135804653068439))))) (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 827006209981051255601953849358)) (leaf 4342093)) (.fork (.fork (leaf 132503030849709) (leaf 55040553)) (leaf 1129071441495734758279361364040))) (.fork (.fork (.fork (leaf 455724622579) (leaf 4506059)) (leaf 53332555767885)) (.fork (.fork (leaf 53823291506) (leaf 4456849)) (leaf 141304224768245)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 119310501748873)) (leaf 99509627953173)) (.fork (.fork (leaf 136905641205941) (leaf 125909316690019)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 1267728283084220674327277469824)) (leaf 926053502972486242928262037558)) (.fork (leaf 99517816021045) (leaf 70925010083873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48, 56, 8, 104] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 126, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 75] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 51, 43, 27, 123] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 123709890896033)) (leaf 458812007165)) (.fork (.fork (leaf 44535523156041) (leaf 139104664461493)) (leaf 34637770743823))) (.fork (.fork (.fork (leaf 4489629) (leaf 132506789388489)) (leaf 4555181)) (.fork (.fork (leaf 4325729) (leaf 657)) (leaf 68725987057741)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 1143923699357457876775989264462)) (leaf 127008023044231)) (.fork (.fork (leaf 113811198697607) (leaf 53762445)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 4587983) (leaf 4522453)) (leaf 58383297)) (.fork (leaf 62127843385361) (leaf 91818415939715))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 58384719)) (leaf 51138609226)) (.fork (.fork (leaf 136905775554777) (leaf 117110136348821)) (leaf 41877512257))) (.fork (.fork (.fork (leaf 4563499) (leaf 58384753)) (leaf 58384685)) (.fork (leaf 29138736029701) (leaf 18143888236557)))) (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 95118829920301)) (leaf 98)) (.fork (.fork (leaf 4243795) (leaf 110512261243017)) (leaf 467805692693))) (.fork (.fork (.fork (leaf 4571561) (leaf 454113813233)) (leaf 1049843277800734667185996464168)) (.fork (leaf 4424105) (leaf 132506252353743))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 104, 80] (by decide)) (by decide +kernel))⟩,(incC true 18 37 8 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(endC h 38 true (by decide))⟩,(carry (missingC h 36 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 950815326183454880137596502112)) (leaf 121506572230797)) (.fork (.fork (leaf 70926889525313) (leaf 96211495673871)) (leaf 1143928535577245169356555534414))) (.fork (.fork (.fork (leaf 4309257) (leaf 931005867666333557035696324664)) (leaf 69823350956063)) (.fork (.fork (leaf 141304358969569) (leaf 1262776220732490710621275799678)) (leaf 55777923)))) (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 85218258280459)) (leaf 4407759)) (.fork (.fork (leaf 128107132035269) (leaf 58039191)) (leaf 96218610196615))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 35738356146207)) (leaf 461765157637)) (.fork (leaf 141303956250817) (leaf 442032743119))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 140203907735759)) (leaf 4309265)) (.fork (.fork (leaf 4374801) (leaf 4342101)) (leaf 831958574674898568059919368264))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 48722395174)) (leaf 4407743)) (.fork (leaf 57613155) (leaf 66528306044981)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 4211043)) (leaf 4391267)) (.fork (.fork (leaf 140203907735727) (leaf 141304224768237)) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 4538849)) (leaf 30238650343447)) (.fork (leaf 4424129) (leaf 51129237069837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(monoC true 17 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 116] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 56, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (missingC h 18 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 54628696190)) (leaf 139105067245805)) (.fork (.fork (leaf 55614063) (leaf 52271319)) (leaf 4260129))) (.fork (.fork (.fork (leaf 54139323) (leaf 1030033819615609698665949691936)) (leaf 43432789811215)) (.fork (.fork (leaf 58022805) (leaf 109410601984131)) (leaf 46732801155093)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 66527500738633)) (leaf 827006209981051255601953816590)) (.fork (.fork (leaf 50812965) (leaf 4465183)) (leaf 52228882915351))) (.fork (.fork (.fork (leaf 891386950115555052973120356392) (leaf 5218508)) (leaf 85214231765019)) (.fork (leaf 70926621089897) (leaf 55530236715013))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 116008879808643)) (leaf 4571527)) (.fork (.fork (leaf 51407077454) (leaf 53332287234073)) (leaf 1064700371882249584611865968782))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 4588003)) (leaf 87421443301511)) (.fork (leaf 4588027) (leaf 931005867666333557036501631032)))) (.fork (.fork (.fork (.fork (leaf 132507192058063) (leaf 42280214599)) (leaf 98416693764227)) (.fork (.fork (leaf 4522451) (leaf 99517815234611)) (leaf 1208304440598833875863278518376))) (.fork (.fork (.fork (leaf 4571585) (leaf 141304224686305)) (leaf 4571537)) (.fork (leaf 50059209) (leaf 51272843340))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 118] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(monoC false 29 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 21 10 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 36, 20, 116] (by decide)) (by decide +kernel)),(carry (dblC h 37 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC false 17 8 (by decide)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4555189)) (leaf 55530505150469)) (.fork (.fork (leaf 55531042021381) (leaf 4292993)) (leaf 599))) (.fork (.fork (.fork (leaf 4399639) (leaf 92919001391241)) (leaf 35736342749201)) (.fork (.fork (leaf 51132995575877) (leaf 1129071441495734758279226654792)) (leaf 4342113)))) (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 69825498701903)) (leaf 822053845287203943693542785036)) (.fork (.fork (leaf 42334217707533) (leaf 950815326183454880137059500096)) (leaf 35737416605713))) (.fork (.fork (.fork (leaf 51809779796) (leaf 4374837)) (leaf 135802505322675)) (.fork (leaf 48929945346057) (leaf 127005875364007))))) (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 4473271)) (leaf 455456154355)) (.fork (.fork (leaf 53565813) (leaf 56875785)) (leaf 470758843163))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 39058595863)) (leaf 35737953542169)) (.fork (.fork (leaf 96214716899371) (leaf 56924943)) (leaf 4358465)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 455858856691)) (leaf 57645927)) (.fork (.fork (leaf 457201197817) (leaf 464584073995)) (leaf 57731139264581))) (.fork (.fork (.fork (leaf 43756789853) (leaf 438945358537)) (leaf 101717107974313)) (.fork (leaf 136901614297269) (leaf 451160662759))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 2 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56, 48, 32, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 123] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 4, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(monoC true 23 6 (by decide))⟩,(incC true 26 52 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926084186193) (leaf 119311039013061)) (leaf 70926889525345)) (.fork (.fork (leaf 136901614280873) (leaf 457335431929)) (leaf 140204444672231))) (.fork (.fork (.fork (leaf 601) (leaf 478275953455)) (leaf 1143928535060736335292688089166)) (.fork (.fork (leaf 51353703) (leaf 4260201)) (leaf 53746059)))) (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 460154348287)) (leaf 58186665)) (.fork (.fork (leaf 461496689413) (leaf 4555261)) (leaf 70927023808625))) (.fork (.fork (.fork (leaf 4325659) (leaf 1143928535577249675704961974350)) (leaf 445254361817)) (.fork (leaf 18143888236565) (leaf 57826173))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 133606166782051)) (leaf 114912858284177)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 4587987)) (leaf 4407803))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 990405230067978467210733617168)) (leaf 4260161)) (.fork (leaf 136904298930329) (leaf 141303956119745)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 127008962797667)) (leaf 132505178546321)) (.fork (.fork (leaf 127008828317795) (leaf 70927023824991)) (leaf 5021748))) (.fork (.fork (.fork (leaf 1148880899717676649354309533776) (leaf 406997639919)) (leaf 42336097181701)) (.fork (leaf 46734143692805) (leaf 817101480593356630685620125706))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 24 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 6 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 120, 72, 40] (by decide)) (by decide +kernel)),(incC false 15 30 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 822053845287203942044074016780)) (leaf 138003407855771)) (.fork (.fork (leaf 109411004637315) (leaf 53331750395921)) (leaf 119309428007063))) (.fork (.fork (.fork (leaf 95115071037477) (leaf 128107668971721)) (leaf 70926620958785)) (.fork (.fork (leaf 911196409186092210184164016208) (leaf 123709085573321)) (leaf 4522493)))) (.fork (.fork (.fork (.fork (leaf 95119232770093) (leaf 141304358969585)) (leaf 139100905971885)) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 141302345474265)) (leaf 113811198828687))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 66526963769429)) (leaf 469282267927)) (.fork (leaf 4227405) (leaf 55990941))))) (.fork (.fork (.fork (.fork (.fork (leaf 25841409253391) (leaf 472235418401)) (leaf 4243763)) (.fork (.fork (leaf 123709622493337) (leaf 408742683381)) (leaf 792339655980340863884071403552))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 88521223397525)) (leaf 425253479199)) (.fork (.fork (leaf 31339638497305) (leaf 841863304062557166928214392852)) (leaf 50452473)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 132504104607917)) (leaf 4587977)) (.fork (.fork (leaf 575) (leaf 132506252353737)) (leaf 4325717))) (.fork (.fork (.fork (leaf 62129856913489) (leaf 425119245087)) (leaf 861672762837928402911926845468)) (.fork (leaf 4522457) (leaf 1228113899115955198964373520496))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 92, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [104, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(incC false 16 33 9 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩,(incC false 27 54 11 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(monoC false 19 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 40] (by decide)) (by decide +kernel)),(incC false 27 54 10 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 62127843418185)) (leaf 665)) (.fork (.fork (leaf 4440533) (leaf 4571571)) (leaf 1084509830362490931463398277174))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 43891023967)) (leaf 69827243532351)) (.fork (.fork (leaf 113809185431687) (leaf 44535120011273)) (leaf 136903761928345)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 846815668756404478836625522758)) (leaf 457066963705)) (.fork (.fork (leaf 100617059377319) (leaf 123705863938201)) (leaf 472369652513))) (.fork (.fork (.fork (leaf 476933612333) (leaf 127007486189767)) (leaf 140204578889919)) (.fork (leaf 11545476112387) (leaf 44535388872717))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 95115071168557)) (leaf 24740152582149)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 5021876)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 4227409) (leaf 139105067032699)) (leaf 4522491)) (.fork (leaf 137997098901619) (leaf 56498907)))) (.fork (.fork (.fork (.fork (leaf 38118957065) (leaf 1158785629216065251710269030484)) (leaf 95111849811981)) (.fork (.fork (leaf 58384725) (leaf 4292941)) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 767577834835439091427274276902)) (leaf 95115071070253)) (.fork (leaf 4555177) (leaf 58384657))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 36, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 6] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 41 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 84122371432583)) (leaf 101716973494325)) (.fork (.fork (leaf 4342109) (leaf 673482905652448238364382052364)) (leaf 53332287332425))) (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 70926620958809)) (leaf 57088803)) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 56515293)) (leaf 66528440295513)))) (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 911196409186092210184164016176)) (leaf 141304358772929)) (.fork (.fork (leaf 53330676293661) (leaf 106115557138605)) (leaf 812149115899509319876720771140))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 911196409186092210183895384112)) (leaf 53330676293649)) (.fork (leaf 4276535) (leaf 66526963769431))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211063) (leaf 66528440148023)) (leaf 68727329169461)) (.fork (.fork (leaf 88521357598865) (leaf 990414902064898750246649167888)) (leaf 136903762026697))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 708149458509379421723259224078)) (leaf 106114751766673)) (.fork (.fork (leaf 66527500738601) (leaf 4407779)) (leaf 65426781003799)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 66524816023605)) (leaf 569)) (.fork (.fork (leaf 55528894341157) (leaf 4374849)) (leaf 4276563))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 67626072694811)) (leaf 53942691)) (.fork (leaf 473577759523) (leaf 58384765))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 52, 44] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [41, 59, 11] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 5014111)) (leaf 101715094462601)) (.fork (.fork (leaf 49108821) (leaf 69826975031351)) (leaf 139105067180253))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 70927023743041)) (leaf 58006419)) (.fork (.fork (leaf 56187573) (leaf 871577492225609516479219892256)) (leaf 40133315338245)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 96216999387271)) (leaf 50796579)) (.fork (.fork (leaf 70927023349823) (leaf 66524279119897)) (leaf 4555191))) (.fork (.fork (.fork (leaf 54352341) (leaf 1257824460501553204927940493436)) (leaf 4407799)) (.fork (leaf 405386830573) (leaf 134702322065461))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 1247918824308831417896466317432)) (leaf 1119166712108040132263515553860)) (.fork (.fork (leaf 4276601) (leaf 4243781)) (leaf 55433817))) (.fork (.fork (.fork (leaf 4227393) (leaf 1049828770395719859609753681960)) (leaf 4260177)) (.fork (leaf 464449839883) (leaf 51714195)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 58384687)) (leaf 58384717)) (.fork (.fork (leaf 408608449269) (leaf 633)) (leaf 88521357615255))) (.fork (.fork (.fork (leaf 122) (leaf 4292989)) (leaf 4456953)) (.fork (leaf 4497955) (leaf 4456929))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 92] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨⟨(monoC true 19 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,(monoC false 21 9 (by decide))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(incC false 14 29 6 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(monoC false 26 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(endC h 22 true (by decide))⟩,(endC h 37 true (by decide))⟩,⟨⟨(incC false 16 33 8 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 4587991)) (leaf 51132727140365)) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 140204578889967)) (leaf 671))) (.fork (.fork (.fork (leaf 452503003883) (leaf 1188499817268455151218130681952)) (leaf 45501833335)) (.fork (.fork (leaf 66526426865689) (leaf 53332287348761)) (leaf 4506087)))) (.fork (.fork (.fork (.fork (leaf 411830067963) (leaf 51337317)) (leaf 54303183)) (.fork (.fork (leaf 4210971) (leaf 140204310323383)) (leaf 1242968575382764907674482425974))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 45099130993)) (leaf 4473241)) (.fork (leaf 4227417) (leaf 35738221977645))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 1134023806189564056888371396682)) (leaf 56531679)) (.fork (.fork (leaf 56548065) (leaf 72018481422339)) (leaf 4301323))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 881482221023039860632889884708)) (leaf 45631544647683)) (.fork (leaf 88521223381137) (leaf 42414448713)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 56695539)) (leaf 46732801122309)) (.fork (.fork (leaf 47421063) (leaf 130304812884013)) (leaf 130307497681093))) (.fork (.fork (.fork (leaf 48453926946) (leaf 14844950634499)) (leaf 56892171)) (.fork (leaf 56908557) (leaf 136904298930389))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 6] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC false 18 36 10 (by decide +kernel)),(monoC false 24 9 (by decide))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(monoC true 22 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 3 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119307817394327) (leaf 4260121)) (leaf 1059748007188411278803332268172)) (.fork (.fork (leaf 135805190037703) (leaf 4563499)) (leaf 53582199))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 1238016210762704572061983604852)) (leaf 4407783)) (.fork (.fork (leaf 136905775308983) (leaf 138003542139035)) (leaf 56711925)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 118210990497927)) (leaf 29140078370853)) (.fork (.fork (leaf 4391295) (leaf 99509896421429)) (leaf 99513654550581))) (.fork (.fork (.fork (leaf 50976825) (leaf 1084509830141125496230477217846)) (leaf 50993211)) (.fork (leaf 70927023611969) (leaf 4243813))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 128108474425541)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 1119166711812874212685653246020) (leaf 48158433)) (leaf 57269049))) (.fork (.fork (.fork (leaf 4374829) (leaf 802244385921482852506127581188)) (leaf 131407277777123)) (.fork (leaf 47834326425623) (leaf 54483429)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 100617327796375)) (leaf 50333204542)) (.fork (.fork (leaf 95115071037453) (leaf 141303419248833)) (leaf 57730333745161))) (.fork (.fork (.fork (leaf 47832447049751) (leaf 469148033815)) (leaf 4555235)) (.fork (leaf 4243835) (leaf 4227453))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(monoC true 22 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 22 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(monoC false 22 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(monoC false 7 2 (by decide))⟩,(monoC true 25 8 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 2, 98] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [41, 35, 11] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide)) (by decide +kernel))⟩,(carry (missingC h 30 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [44, 52, 4] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 41743278143)) (leaf 4506001)) (.fork (.fork (leaf 4538769) (leaf 4424089)) (leaf 911196409186092209084383756336))) (.fork (.fork (.fork (leaf 95119231787051) (leaf 53332555735117)) (leaf 47978187)) (.fork (.fork (leaf 99516339658901) (leaf 132507057823917)) (leaf 123709890961617)))) (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 4407687)) (leaf 122606352326811)) (.fork (.fork (leaf 623) (leaf 68726792429613)) (leaf 51533949))) (.fork (.fork (.fork (leaf 55450203) (leaf 109411541508227)) (leaf 4210999)) (.fork (leaf 95117218521101) (leaf 37933755179011))))) (.fork (.fork (.fork (.fork (.fork (leaf 123710025212121) (leaf 1183547452611514839356069363806)) (leaf 35737953558581)) (.fork (.fork (leaf 397735486167) (leaf 64328745918563)) (leaf 67626341195803))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 78624276406403)) (leaf 4530727)) (.fork (.fork (leaf 693292364427837485998026178580) (leaf 4276581)) (leaf 4374825)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 1084492905179650891422031331382)) (leaf 4407731)) (.fork (.fork (leaf 70925010313297) (leaf 4309347)) (leaf 990414902064898750246649135120))) (.fork (.fork (.fork (leaf 53926305) (leaf 123705863954585)) (leaf 653)) (.fork (leaf 53959077) (leaf 4522489))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(monoC false 6 2 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(monoC false 25 10 (by decide))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(incC false 9 18 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 1010224359954776731096469012504)) (leaf 48933703852101)) (.fork (.fork (leaf 44964896879) (leaf 649)) (leaf 74225826193411))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 48934106603545)) (leaf 136905775440087)) (.fork (.fork (leaf 57729796874249) (leaf 458677773053)) (leaf 138005152948451)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 679)) (leaf 141304358985975)) (.fork (.fork (leaf 124802288099427) (leaf 66528037642313)) (leaf 136904835915977))) (.fork (.fork (.fork (leaf 56367819) (leaf 57990033)) (leaf 931005867666333555936184696888)) (.fork (leaf 1188499817268455153417153937504) (leaf 4227421))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 132506252353681)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 54663675) (leaf 411695833851)) (leaf 4268551))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 51133264076869)) (leaf 4276521)) (.fork (leaf 4456905) (leaf 136903762043081)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 4309289)) (leaf 48934106603603)) (.fork (.fork (leaf 4292907) (leaf 118207768879239)) (leaf 53002939))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 4440571)) (leaf 55056939)) (.fork (leaf 141303419248849) (leaf 463107498759))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 52, 4] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(monoC true 29 8 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(incC false 18 36 9 (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [104, 112, 120, 128] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 141304224751857)) (leaf 70926084153425)) (.fork (.fork (leaf 57056031) (leaf 58219437)) (leaf 136901614280857))) (.fork (.fork (.fork (leaf 688339999733990169691568619526) (leaf 4522393)) (leaf 56171187)) (.fork (.fork (leaf 57105189) (leaf 127005338427527)) (leaf 57731139051561)))) (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 136905775325399)) (leaf 141302345474257)) (.fork (.fork (leaf 141304224751841) (leaf 66528440164409)) (leaf 4506063))) (.fork (.fork (.fork (leaf 57285435) (leaf 136904835670185)) (leaf 4358529)) (.fork (leaf 4407711) (leaf 871577492225609515379708264480))))) (.fork (.fork (.fork (.fork (.fork (leaf 70927023824959) (leaf 38521659407)) (leaf 1129071441495703231432567619656)) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 1049843277800703140339202981928)) (leaf 54680061))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 47830836387863)) (leaf 4292939)) (.fork (.fork (leaf 48731943) (leaf 4473257)) (leaf 128108608643239)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 123709622395033)) (leaf 132507192058031)) (.fork (.fork (leaf 4530727) (leaf 836910939368709853920291733522)) (leaf 68727732084845))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 1218209169838954549289179250796)) (leaf 4596271)) (.fork (leaf 4210975) (leaf 97318524526737))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 6 (by decide)),(monoC true 30 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 3, 27, 43, 75] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 104, 128] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 44, 28] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 10 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57729259986953) (leaf 476665144109)) (leaf 141302345244833)) (.fork (.fork (leaf 4587973) (leaf 577)) (leaf 5218380))) (.fork (.fork (.fork (leaf 460020114175) (leaf 441898509007)) (leaf 62129454227497)) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 585)) (leaf 4473289)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 96210421899279)) (leaf 1183547452611514839355532492894)) (.fork (.fork (leaf 4334095) (leaf 22541666164741)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 53286355050)) (leaf 135804116164759)) (.fork (leaf 53332287348809) (leaf 466194883345))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 124808731320451)) (leaf 69825364418591)) (.fork (.fork (leaf 134704738771141) (leaf 35736342732825)) (leaf 4391281))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 124807791796355)) (leaf 4358525)) (.fork (leaf 58384693) (leaf 140200551833775)))) (.fork (.fork (.fork (.fork (leaf 52091073) (leaf 50436087)) (leaf 70926889607285)) (.fork (.fork (leaf 4276565) (leaf 4571567)) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 4292987) (leaf 67627817787491)) (leaf 4596271)) (.fork (leaf 140204713140347) (leaf 65427317923927))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 52, 4] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 123, 75] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC false 28 11 (by decide)),(monoC false 19 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 49393565744) (leaf 53328528777233)) (leaf 593)) (.fork (.fork (leaf 4325685) (leaf 123709622460577)) (leaf 85218258313243))) (.fork (.fork (.fork (leaf 58384713) (leaf 51697809)) (leaf 66526426865737)) (.fork (.fork (leaf 139103322218653) (leaf 1105924)) (leaf 475322802985)))) (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 467671458581)) (leaf 68726792233005)) (.fork (.fork (leaf 822053845287203943693542834188) (leaf 46173003905)) (leaf 123709622067353))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 57072417)) (leaf 396124676821)) (.fork (leaf 437334549187) (leaf 70926889590897))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 139104933028021)) (leaf 1228113899115955198964373258352)) (.fork (.fork (leaf 67626206978075) (leaf 1148880900271092483464258256976)) (leaf 44535523156043))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 51132727140421)) (leaf 99509896388659)) (.fork (.fork (leaf 4473319) (leaf 95115071037483)) (leaf 1158778375661147563935220793428)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 4555249)) (leaf 426730054437)) (.fork (.fork (leaf 106113677861009) (leaf 54843921)) (leaf 58384727))) (.fork (.fork (.fork (leaf 861672762837928402911926779932) (leaf 4374835)) (leaf 134705544077493)) (.fork (leaf 583) (leaf 64328208916533))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 23 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 104, 80] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 35 true (by decide)),(monoC false 26 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(incC false 8 17 3 (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112, 120, 72, 40] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(incC false 28 57 11 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(endC h 42 true (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38, 62, 14, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 54319569)) (leaf 101716973658265)) (.fork (.fork (leaf 139105067245789) (leaf 123708011454617)) (leaf 69827243728959))) (.fork (.fork (.fork (leaf 467537224469) (leaf 55974555)) (leaf 4440573)) (.fork (.fork (leaf 45636067449) (leaf 33538661785629)) (leaf 4555265)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 136905775440055)) (leaf 54494462076)) (.fork (.fork (leaf 444985893593) (leaf 69827109511223)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 50616333)) (leaf 105015105904687)) (.fork (leaf 100617059360903) (leaf 4587979))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 226)) (leaf 4309317)) (.fork (.fork (leaf 58384665) (leaf 23641312026627)) (leaf 767577834835439091427274276886))) (.fork (.fork (.fork (leaf 54696447) (leaf 26)) (leaf 130304007577645)) (.fork (leaf 4522431) (leaf 4276553)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 4555259)) (leaf 4227413)) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 437468783299)) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 42334217674757)) (leaf 250)) (.fork (leaf 58384761) (leaf 4260217))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(monoC false 20 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 51517563)) (leaf 105015105871919)) (.fork (.fork (leaf 51173457) (leaf 70927023808609)) (leaf 4391287))) (.fork (.fork (.fork (leaf 99516876496949) (leaf 53331750363153)) (leaf 87420906365063)) (.fork (.fork (leaf 35737416622125) (leaf 70926889590881)) (leaf 43085619283)))) (.fork (.fork (.fork (.fork (leaf 4276549) (leaf 119311039013063)) (leaf 53331750395977)) (.fork (.fork (leaf 4473321) (leaf 4268551)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 443375084243)) (leaf 140200686117039)) (.fork (leaf 123709622509721) (leaf 926053502972490749277473914934))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 59930430972003)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 138005018534011)) (leaf 97318390243373))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 55531042054213)) (leaf 133605897429091)) (.fork (leaf 22541129293829) (leaf 4243789)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 46977351692)) (leaf 54876693)) (.fork (.fork (leaf 464852542219) (leaf 34637770743847)) (leaf 452771472107))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 4227369)) (leaf 1109271653573455062324326301760)) (.fork (leaf 4227429) (leaf 1129071441200555326253214793800))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(monoC false 25 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 23 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 51, 27, 123] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 57, 113, 121] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 5 (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 132506789404873)) (leaf 4538821)) (.fork (.fork (leaf 1084509830362486425114991837238) (leaf 34636696870927)) (leaf 4456945))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 57809787)) (leaf 1084509830362490931464203714614)) (.fork (.fork (leaf 4235779) (leaf 52631811)) (leaf 4276579)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 53689057392)) (leaf 138005018599603)) (.fork (.fork (leaf 4276505) (leaf 4506057)) (leaf 132507191861423))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 66524279136309)) (leaf 136905372803301)) (.fork (leaf 132506789388457) (leaf 1193447346517305449837751713954))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 452637237995)) (leaf 35736342732817)) (.fork (.fork (leaf 47834058006599) (leaf 141304358904033)) (leaf 851768033450220264447797690392))) (.fork (.fork (.fork (leaf 4325757) (leaf 4276489)) (leaf 454248047345)) (.fork (leaf 1158785629363652716749034520660) (leaf 405521064685)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 4260151)) (leaf 53332690001951)) (.fork (.fork (leaf 70926889607261) (leaf 119311441666201)) (leaf 1010224360840251973481186525208))) (.fork (.fork (.fork (leaf 4391269) (leaf 62126769446957)) (leaf 452368769771)) (.fork (leaf 4555201) (leaf 4440549))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(monoC false 31 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 2 (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(incC false 14 29 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x150c6874d6982a6343a6b3c9bf1a1d359631c8d0e9ac709046874d61888e343a6afcd110f56343a6aecd1107a2343a6adc9451a1d356668785d51a21355e68786bb1a21355668788591a21354e68884cd1a1d354668780f51a21353e6878abb1a21353668787311a21352e687854f1a2135266878afd1a21351e68782cb05e93516687884905e92e965d28d0e9a87136c6874d41958a343a69fc73d1a1d34f61b68d0e9a772aa438f810a9a731c742e0861510520a8c4cc8183125e2744259809c9a6f230c1804d35802a34ce1f5859a9a03340467e8b19009a189419e834d056a06cc3c28d049a17348c2e58937155a18ec5778d0a9a3726dc39d85db1a5e32a46538ca30c86130c68d8cfd163234046548ca7056a06cc6968785070a341426c834d07b6189428582d102b234ca68dc33d009a10e4168834d02b22f6c2208d1b047134ce2c982389a5f263c6538d2e9a63263c697c9fb047134b667e8b191812301415a81b30f0a340a695c67b0c86130c5ed804d08720b441a68159194a164c11c4d29946e1ae41724d2799fa2c6415a81b30f0a3422692cc4d0d89348e39182431a4334846918b5d161d348e6168c2f0ac22b24373838f101934865af8b0e9a3f2e9c5684d1d867a10e42614d1b8b26223a68cc98f0cf627ec4478d149a2f065c28586ed0b2634562208c9f0471344e14580829a2329cc6864d0f8dc6343641584949a17342c5c18c4f1591342e62686c49a13333c6698d07895e300441e4d059806301c681c4af199a20f2680ca9d19ff285c67ecb19076133ee07b8cf9947a252420a8b3e99ef0ee42f74cf5925217ba679c5b30bdd33c60da85ee99df286c2f74ced8d4217ba675c2b90bdd33a641c85ee99cf129c2f74ce58c5617ba671c22f0bdd338621e85ee99bf01442f74cdd95ba17ba66dc74d0bdd336613985ee99af17bc52f81ea99ab17bc17c81ea99a717bc27881ea99a317bc4b981ea999f17bc0f881ea999b17bc1fb81ea999717bc25f886e999317bc073886e998f17bc558886e998b17bc393886e99871f943684cc180f21b4265fcb070da132f611d886e997701744374cb995ca21ba65bc75710dd32d647c886e996715ec4374cb18db621ba657c30510dd32b643d886e99571efc4374ca990de25842764ca790de0b8c2764ca590de218c2764ca390de2b342764ca190de1d142764c9f90de238c2764c9d8bde08440884c9b8bde104c0884c998bde007c0884c978bde2cec0884c9590de21dc1f84c9390de13e41f84c9190de25dc1f84c8f95161b42646c3610da1322e46986d09913152c3684c8782b61b42642c9c90da1320e32286d0990309343684c7f8fae1b4263ec4510da131ee03786d098f310ec3684c778da2013c17a4c758da22b6c17a4c738da20de417a4c718da223b417a4c6f8da215bc17a4c6d8da205dc17a4c6b8da2197c17a4c698da209c417a4c678da21fd417a4c658da2024c17a4c63890e0442630c6eb0221317e20e811098bb00940884c5b9682044262cc7b50221315e1ec811098ab254c0884c53822227644b74c51822209644b74c4f822201ec4b74c4d82222c244b74c4b822221f41f84c49822213f41f84c47926a1b42622c3f10b920442621c12707e131064c383f0987f18141f84c3d84260fc261dc02107e130e659e83f0986f1eb41f84c3587aa0fc2619c94707e130c61f88075000130be1f88769000130b61f883a1000130ae29981ea985318bc0f54c27846a07aa612c05703d5308e57181ea98431d440f54c1f870207aa60ec09903d5306e53281ea98331b5c0f54c1785fe07aa60ac87503d5304e27b81ea982307ac5a885ee981f07ac3e285ee981b0fa40f54c0b83d629442f74c0983d60ba42f74c0783d613942f74c0583d62b542f74c0383d60dcc2f74c0183d623a42f74bff83d624142764bfd83d616342764bfb83d6064c2764bf983d627dc2764bf7891e0bd25fac0b705e92fce54382f497e31be417a4bef864a0bd25f6c8a105e92fae0ec84ec97d3291c2764be78d8613b25f2c2e109d92f8e42f84ec97c313b42af886e97bf13b4328886e97bb09842764bdb89da0a9c4374bd983d605744b74bd783d6272c4b74bd583d6191c4b74bd383d6093c4b74bd1965e0bd25e7c19f05e92f364ff82f497971a0c17a4bc985320bd25e3c81905e92f1624682f497872a0417a4bc18de60bd25dfc31f05e92ef644a82f497770bd404a86d097730bd453086d0976f1b5417a4bb585ea0bec3684bb385ea21cc3684bb185ea13cc3684baf85ea044c3684bad85ea17cc3684bab85ea07cc3684ba985ea2d3c3684ba785ea041c3684ba589760bd25d1ca3f12dd2e8635e896e973f13444b74b9d81f225ba5cdc73512dd2e663ee896e972f2c044b74b958eda25ba5c9c3a312dd2e464b7882102212e3e4b780b502212e364b78a8502212e2e37b896e971325bc44e8110970f25bc09a8110970b25bc3078110970725bc0198110970325bc590811096ff25bc2de811096fb25bc2ad800096f725bc0b3800096f325bc4ed800096ef0bd41c386d096eb27bc17a4b7385060bd25b8c47305e92dbe00080a312dd2db60008a6f12dd2dae000830912dd2da6014800096cf1e1c0004b65876600025b1c92500012d86000862707e12d7e000846507e12d76000809107e12d6e0008a5b07e1) (ReplayFast.packedGroup 6 0x303439f865b03ed3be62eb81fc9def15fc43c4ee598f6362c35f86111dca01aa748ce9106013bd634888a304f93a7e74f89b69de72bec51785a09c7b38f43604ef192f221fc2f34eef81ae12bc67e870e9ddb200c6ce4eeb869201da764ccd519ae20f41a689b712461f542518ec89dd314ac41e8e719246128a684c5ad056a0cf43d184390a560d34251869f12463422767c50b1a4e19ec2208ca11d9d3b2e706867b0a160f6c39d84d90bb60e144c78ecb10293af66f68ebc9cdb17fc7364e6b83c239aa74ace95004d340668086b29a470abc6914d179ce2345a74bce9705bd349e69386ec9dcf39c42c94ee59c820bc2771c73707d60992681c5ad1a053afe75f89a699472f6c6514ee1956a2cc41a64edf9c8a20043188c3106013b367668b029dbb000c2a387c69db70c0431888009db33314664837e9daf36b45178c830dfe25ac76ac9171da7151c0014e858f2615447424ed19bee1e5c61182249d9f0d344db84391d3d3b362698e6514ad3b2e6688cd7095e0d344db869f0faa3b262958ec796622ad2748c45b1d213b163ea89b69d8724bc2594ec18b3a228a75fc83d124620da75ecbf917fa001275dc0fb02da0fca75ccd871b8e02ec1bf8ae7189737ac6254e459c8a348a75bc3eb0e6d3a966038cd119aa12bc41e8ea5136d3ace46d8a4317b634546038eb30bb62b0c1c28cd119aa12bc41e89b712461f5475ac837156a269c49f4d15842e2054148812f1a293ace682852b0f46130c5ed8d190c8626da682c5ad09461a7c4918d049d6314ac681c4a30d3e248c6814ea39bca1f8a731ca691cc53836706834d199e26dc3218ea3095d3abe42988be9d5b0cd43ce4eab830602742ce82c30a2e1e4a64accd7192a0d32754c59d0a2d398e6c68dc7125a398a723c7931d0939466918e511a42391c4304ea785ae2afa752ce070c863a8e34f84c30a561e8a750c7d510293a7e26186429c87390c5264e9d9b6a26aa723ce3b1c8e0f8271dcd8b1c753a6e21083209d3305bc0438a109a1f37646874d1195862c2a613cc271856343e23d88091a1e057c6884e9796863a5618b8d27832e39c673882d11a0301346808d2706793a4e6fc86a49d231a440a685171d1f1e4c4204e8d8f26116c745c6910a2d3a2673087369d0f34c44aa805a9d0b0b0c04e4cff887233fc06b4e839476233a740c5d70ee139fe5708d9b0e9d39f643288e49cf72ab42e585211422021c4bc816f10fe179c26f4e7989be05bc0434c9b8842066264accd1095e34764db8cfd1a3a190a722ce45055d312e6258c95193633240fa4e77825e290a73ac82f020a195c5884e73911e176a738c159136d398e0508b031cc61ffa737cdfd0a0939b63648e6b959e099c3bd849b1a4539a60c1809d141212cc4cc892e9ccf2fc431b4e658bae07b2731c8b506cd39861f589c49cbf151c0aa4e5d9b16079a72dc2a51cb325e4100887f12c9395e60784669cab262c5d683129ca717b461b82f09ca32ab42e585211c9f20bc4bc8b110236195c52681049c5337746478b4d080e2af416b8629001638a2726cb5d12f2046c52681050cae2c4441785211a1619cc725c6e71c9330b42b04e47855e39165888657020a2934721c11b12f1387670e8b569c8338c44e24e3f81be10841f64e3d87fe05b44ee4e3b9b5a25aa71ccd750622226422f4e2f9bba31fc0ab8e2e9c6f1a744b54e35937a3432719ca3b040d38c61f58b569c5f06a44ac4e2d842a263455e87eb0b4138ae210849c9c5325642d78c789c4f28ec1ff4e258bae17f2711c8851a19388645a82329c3f1cdc70ec3eb0029386e2038547001538665ab8e1787d62d1270acaad0c75348e0ed899f038e348a651cca3194e110411c89fb025d384e257834d19fa384619e84389c1f381c41e4e0d856a0cf421c84c30c8626da705c52b0d3e12ba704c23d01b624bc4cc882916162b0c2ed867b1a5e142c1ed84d908b61a4428b8793108205341804e0796321e1267eccfd036533fe67f80cc9c0b24dc6914d2193863482686c2a91a19380e0618a8e9c031c141974dff914e146a6fec139133537ee30d82269bf310cc0214df7965a1e626fac3c5126537ce2e381c29be3289c3564def859221126f6c4b501c537ae554871e9bd30d444644de78a8205426f2c44500c5378e575875a9bc30e2447e4ddf8b0a06226eec9f10cd9376e14388069bb311e40534dd7824626026eac6030419374e207801a9ba32cdc3d44dcf879e250a6e6ca370d71372e16988569b93132c0794dc78b9e34426e2c1cb1a21370e5168d109b831abc6884dbf859a34426dec84f1a2136ee3bc86689b731de413d4db78ef211aa6dacd1109261b426d9cd11017e1b42647cc8f1a2136c630b8d109b5f088c6884dad885e34426d5c03f1a2136a65948d109b4f1e546884da5878634426d1c9311a2136862e18d109b3f07046884d9d861634426cdcd111102343a6cccd11023e343a6cbcd110412343a6cacd110816343a6c9cd11002e343a6c8cd110f4a343a6c7cd11079a343a6c6cd11106a1b426c5cd1109421b426c4ca6d1a21361e36e8d109b0b0c1c6884d838f9e343a6c0c44b1a1d35fe0338d0e9afb2bc46874d7b8eba343a6bcc3911a1d35de687804505e92f465e88d0e9aeb343c3cd82f49ae72aac6874d718e42343a6b7c3531a1d35b64658d0e9ad7)) (q (ReplayFast.packedGroup 6 0x14fa7bacc8d1b9a121418c86c69c6f362c6eb82891c6d385e70b89689ee72d147b8c3eb10853dbe21682c29edb26745df8f3c9ed715e44cc87e710513da66f3813e9c931b9c7248b5d161d3cb643288e508c23cb279cc03d19fb0cac68bc1a71d2f096c74b80ff07b6345c19e8cfd0a163ce433d4e6d9cda25e27b3c3db09b13d963b98f63817a3d8630a8d378b823d1638e8f5f9ebe11c47a24d2f830e347e68f8d2f1e9a34da79ccf4d0709347e66b8d2e9ebf110c61883009a0b1e8c682852a9e03300c6058f009eb32d745874d0b9c020bba68ccd7d0636169a73dcddd0d813b264448a13008134ae6f3861c9ccf22ac767c69d1e81345e2858d171d9e26da7a0cdd71b1637347a089629a6332346e68015138a1b1c18c806a9c9b1b7c1f24f4d981630246028f4c9c8b37644f94d159c062072681cdd1054139466ba813b177e098a76fcc31060218c44008dd103b63b7c72889f507c13b160ed85210b962ab4690872910c1382622c85049a4b2efc6ba892b08b2222c1318f259e4a1202735c11b1cd53b1e74182069953209c6ca8a889c0b2fbc3c789b50c0d3d466e98064971335a474c4d0997b22f4c5f885e30b213ace577867298730d9c61c4f5d98f631fc4bc8f5d01b624bc4cc88291616236c5218eb31e0a076c6848b85170e2e247a88e050a5614846548ec70602176c39d845b161e1a4428b8793108205343358c2d185e21fc2b08ac90bce1b9c26f816f010e1a54508833507c2349431d8aef0ce60d7c3a04d099eba036c497899910522c2c75981db18223c146848c7d18f6320463f8cd5070a2b0c70485db1d8a3b1c429852b117e340c5878d15043a21e44f68e451c9a0f841af87409a2b3d7406d892f133220a45858eb318223c1468a8cd5070a2b0c2ed8d31190234247628853117e3b1c2958d0312f23824335887f0bce137c0b78087162e2c3c0ed8e671aee2fb42d682b5067a26dc695850b07b63b2422d86910a2e1e4c16181d50e1e263c4fd8d4718fa31ec63f8bb91cf63d7406d892f133220a45858eb31e0a33541c28e09161e31fc0ed8c7d1a3221e44f68e4d06be1d0273dc3e11a46284473d8e451622148469089ed0cae342c43c81050e823d644b28b711ebe020c0b5856306e20cfc54f82b709c21fe422e8481176e347c45b83431416222c6e488d10e5637a46fc89b510c2027406b83630692188c79c814b11b2108429d4f5f962e35746b58d6d1ac2035c1008861063a188c3bb875906c618cc06f8365140e07941778d9b1566124268ccc811eba036c497899910522c2c7598d0918223c1466a83851586176c7628853117e345429b8ec70a56340c5878e671afe35dc5f68d4717be31f45dc8d6916c62d9c4ad83df0f762d1c19f8a9f094a13842b18275176e347c0a282629d67302c7594d159eba036c497899910522c2c66a8f051a2a0e145618d190bb5399e5ae8b0e9c972a7c3fc8bb69a17342c3398e4a972b277c2b3833f094a0a6c470826301062e745ca8b8a9a1b196c2b34d159eba036c497899910522c2c46d8a43136e334c1a68f510a562cc455a87d51a29347e4428d1f1a1a399c5db4f5d83b631ec76f83e118fe30c458783010c622004726835f0e813d6e6ec866e9eb3140c7024f5791b62c2a7aac82913313d4e5d2826899ff33fc1a64f51980a30246814d2f8cf6142c1ed80ff04b6069c195803d0d5226e4461884106021e4c69785170bb61a4439d845a9e9f2f6c7a6ce0d1a3a383a682cd051a113d2e408845c9e9318c41404d2d8a562f4c5eb8c05181234b4681870f05e6035c6be81ee9cf339e434a4c399bc62c0c61c864c9d6b12bc41e89231d693496556879d1a4938167028d249e8f2fbc211812a9c0f323c6ee89589c23302c6968e110699341e0458d55123933f666a8cd1056a33f47038d069e8b39b44bc4f438a8e101a7a0ce1d12d5344e04089510cf92f465e88ddd177e35b42898d129e7f13a46cb8a549e7b37746ba89891ad6194a719c3ff1c6634a271ac8851c693cee4f688789e7301dc1a482389e6f0ad43874f35837e248452b4f33991e1b040b489589e632fc42414f2f86ca2d2c6554f2d83562a52795cddd191e256421b85de9d1b0fac4b44d37870a3a5c12d81a7065600f435489b91a6e210468d8e8c9a3b333466984af1a3a0d32794cb5d1d453c9e22e8f2590220dc2730ce6112d138f663e81a91e0d3bce5178ddd191e2bec71e8ef29e473774647859f01660b742ef8af51e43397c0054f1f8a4238143624f1d9a662d1268bcbdb1a2d3b3e6958ece9d4b196c17b4eeb837e3baa66bc9b719ae190c75284c29d67300c7594e9989be3a641f04f1b9082053278cc42101bd3a9666a8ea49e2f361c4e886fe9d4b3a946008c03107a0d347038c9588720ad419e4ea59d4a3252763c98f13f6205411c8ca5136e0d3476387d49e2b36045a94ca38a56128c34f89231a0d32a64db8ca9194e085c3d184c30c86328a789cde504ad3c464e388d71511328e651834d166208e455a8f0f8faa0a42786c829026d3c2e19f800918193c264c785da9c4718dc7114f07991e377432089589dcb02247724f059a12130c32189b69d931cec26c85db070a263c76488149e0737b41fa4f0197b6345c1ed873b09b2176c1c28ea51a313bfe6f68b529d8b263c76288149dfb2cc40754efb97ba) (q (ReplayFast.packedGroup 6 0x3cb40ed512583b60cd41e3512383b614842e54efd869a3bf445f4c95992a0d32890c34d07960d72693c44100b6223c4aa4f6788820e146938f669e93110402d8d270f6d39ce73984409cef39dc2204f63870a15e47b18ac300f93a561c2805b1d2a136278dc3850a163d9a688cd1107093d967b2836b07093b060c1827d1d2e3b0269bc18304fa34dc50481369ec33d8415181829d53060c74b8ea89a2f345c380827c9e1b09f47868d3699fb0c043fe8cfd085a3c6a79cc301013a3ce4511814c9cdb0c0443c8f491cd93a3e1808e8f0299447e362813d0f39447602486c4a23712bc06b869f11613afe75f84ae9ce3035c41e8e7111613cde79b80d6a2331f9c2bc4f6f8ffa027467e8f6ea22f1ff404e8f5f164e12ca88ac7fd164e036a7a2cf4507821ff2761c09d1d863d7a889c1010f62141c20c4f0f936e3c3c11c4d01936e22fc68086429d433a844db5111936e01b4057510f93f608e2773cee70471443602d850b0f6d442e02d898f12a93bde46f82db09a9347e68f8ef697bb20445638bdc976f20443328bb6a21320441ba5107902211ba882c8110239440e4088480a203204403450ff90222c1287ec81111cd43ee32d873f17b9356e32d84111ab543e632d826aa1ef196c01a50f58cb62be2879c65b0d9543c632d876ea1df196c04f50ed8cb60e2a875c65b057d43a632d897e99b305b44778cd8995705b42fd8caa9ddb05b47764c7982da14b463c50e782da1cba872c16d16a9438e0b686aaa1c3151c38d814aa1bf151c1028caa96c3151c53a8b60a1bb151c34650db8a8e253286cc54700b1435e2a38398a1ab0fac1a7814aa1a70fac2028caaa1a30fac14f50cf8206260c6ad50cd820605ec5db4b8b820624445c550cb82062b2a864c1030e8d431e081825c981b2a344ba8c0ca18b2a344f48bb69caf2a342bb8e56a1872a342cb50c1951a109285fca8d051942f654687429b3b17dc1428d9ca17717dc23e8b60a17317dc51250b78bee2bda7c6c421005a3e3285ac4210cc63362859c4210a76052a7fcc421072e3fe2858c421110e2d82857c4210b5542b621081c4a157108452050a9884215727cdc715068a3e6a853c71511ba2f727cec71507ae3e72852c71505362e2a851c7150095428638a8aa0a13f1c541e4509d8e2a275284dc71508d1426638a8868a12f1c542c350958e2a1c22849c66707f63032848c667003a356a847c6670d122e2a846c66704f2395a845c667166942263338870a10f199c17650858cce1d7a841c66702c942063338a6a9c93218425c85449a4321845568d209d672b243a08eb31c9141fe45a89e719b141f645a8013195541ee45a8a711b3941e645a862918f141de45a8900a0eb22d427a5073916a0742838c8b50ea941be15d8f9aa0db12a47cd506b96b23e6a834c8f51cad419e4f58e56a0cb05fc72b50638ff6395a830c7cb1cad417e08a8c0ca0bb07dc606505b8bea303282cc4dd17b9415e1078d5aa0ab2ce46ad505386ee356a828c275176d413e2b68bb6a09b27947ce504b940a2e2a824c1a31715411e2cc8b8aa08b05e466c504386fa3362820c57319b140fe06c814aa07b25f4655503b88ea367281cc9a918f140de49f8ab4a06b085c5215033925e036a818c1bb095540be4d788f69a472c446914d319bfa34c2772cdd71dc938a663e8e289d9337dc7644f119ba23c427becd7d1ef934667008d189e8f37f47a34e059bfa381278bcdd11e2d3c566f68f149bdf37bc459502d9bda0012815cdfd15e940a66fe87d2a04f37f43b050259bfa113a811cdf7010940866fb83a69bcf379c19b501f9bce148a80ecde71159406e6f389a2a03337c416a50179b9a179280acdcd1495404e6e686c6a02337344b1500f9776275a806cde9149d402e6f481e2a01337e437e4b7796ee1602803cde90cb940166f4808ca00737e419450019be219fa7ffce0315053ff66f882949ff737c40cd4ff9971e24227fbcdd913753fd66ec823e9fe737643194ff19c02169a7f7cded0ae93fb66d982149fd738044354fe99bda23ca7f3cded02f93f966f6837e9fc737dc48d4fe19ba212427efcdd101753f766fb85a09fb737bc10d4fd99bc6115a7ebcde316053f566f182549fa7378c03b4fd19ba21bfa5b0cb610a013f3e7008b149f9b37640c54fcb9c061bd27e4ce010d993f1e700810c9f8b374c49e4fc39bee2caa7e0cdd1068d3efe6fb82249f7b37dc30c4fbb9bee10c27dccded03dd3ede70083a89f6b38043be4fb39abe24ea7d8cde709793ebe6fe812a9f5b37f43034fab9c0627327d4cdf70f2d3e9e6fb80409f4b378c3454fa39bfa222a7d0cbdf12b53e7e6e68a0a9f3b2e3c4a54f9b982222e27cccde710993e5e6c680a09f2b378c3ef4f939bfa01aa7c8cdc90ba13e3e6e681de9f1b304458e4f7b9aea3dea73dcc8f1cf53e2e64c8df5108d39466ee8e509a5b37b46964f539bae3d4a783cda91e0d3cce6ee8f32984f37646134e3b9bae38ea76ccded1db139fe6f68e7e9e7f380479f4f899ba232a272bcd771cad341e7008d069ab337b44b88d590be139566fe8e549c5f323c7174e3d9b5238f2765cf011d953e1e6f68bd317ae0f8c6a185f09f0b323c6d48e7a9f0737f41ca4f81830628244cc4f7f8a8e1a5a7becded1492143c5a94f7b9bba020c15586529ef337644634f779bb2) (ReplayFast.packedGroup 6 0x1c6467c84cea25344a45ec8b6d1e2544a61a1823123ca44a429c89d3121d44a68948c0f2256207c44d8030a25744ac83f90311e0a2a6c817907d22ae11b453383fca2af32c427d86d905d6278a782c11907560322706ce0d122e361484e90971b66388c7ac8c51185a303c6018c1d18363c148ab8e4b1ab619ec1188d49231a3c6c81d92011be203848d78fdf1566373c573910d1f3a343c3fb8f62a403388c72582311b0a422c84490992402373c0fd8deb1e063f7c7af8cc51b66392c5d38d851a06315c83c8caf20fa33ec69c84ad223133ee6628e231c9608c41a18ba720e636146d98d032162315c28682ad06323bdc83c8cfb222632bc89686870646087a896d127192641f489685bb057944b6894912d0a6a1d4a896d12b214e44b4236809b03f144b6896917d23de37e413b903f04da3eca8f7c4fb0db2294c2b45201a132425c7ce8d0f0c6a454c78185711bd538368a7914d01c218d47ce8e0d17f2360c8534e0d9ab63c0c5ff918d03f637aa8f9d1f31c1a3c1433d92011ebe3c6c22d8df11e2a34e468891ef03422bfc8f551efa23247d48f75201a35e3f7c5598dcf15ce3e749008f1b1a22446427f910ca4033d547a24e0d9d96116c34e8c7b1bae3b7c76989171b5a422476d8c511c1a3c2c33d920118223a2c34e8c7b1bae3b7c76989171cca134c3e48dad1b0a425c7118c51174e08c48f391f11fbe373c3ac8f9d184e39aa900ce4b240247c45f490a6a40336148d78fdf1566373c5738f9d0dc211dc8868f62a3ff390c1af8d22a3fb31ec34e8dad13ea44d48fdced51a05478e8f18e3aa3f33b8475051f79eaa3c340a38ec2a39736048e551f589fe3eea8f9cf5f211235d45fc8bdb17fe3af48488e9f1ac219ec73587591fbe34e46888f091ce6327c88751f19ebe37c477f8d391a2247a48f7d10d23db235c12991eb9f023b0a8f4c6e11f75479e48b90711b5a36146d98c7b1b1631446178d4d1abe41ec66591630eb23f7c6818c5720f241fc661907d222e06fc1a489d11b6e3e528f2ce23068642648a7914d0c6a3c0c7ce8bfd1bd61d2c7cd8f0aa3c742c41f651e197e2413a8efce8b206644540088f80a3bb31ec8edcdaf1ca5476663f8daf1c6d475e5af8b0e9ecb31447b251d5936a45ba8e9cd8322dd47460639014994716b465151cf9c16301c70751cd9dce44328e5d02d1e2a139c6f551c99c8639d28e3cad90b5a432c7058f37005e35e483451c59ac2464c21a816b212e3f328e1d0bf0899470675091bfa32e302c6048c05206e3b846678cd31d7d46f65c291b6a3772f645e98bb5222946e65e98bd51f7e1f347de51b79a42313475651b597b22f4c5f88590a3672e146268f1ea36330c476d51af9b0a3f428d6cc3120f9467e8cf8e12a3572e146908ead186239e474791a0a353302460291a79e6e3bbc8cfcccd1c1d3ace6268eaca34b1ca46268d211c9a2e1c5c28c4f234a39e47788d1f01d23cb48cf8eb2a34b2e1475651a3985e3aca8d0c66b1de1467e88e8e48a33b369c89a4bb5832a2ed44fc519b9b4e31ec15982a5233344d470c8e06a32f302460285ad1d6146565c28b871d663ab470a4eb99bda374475c4ecd9bc6362c7664e2d971a36cc7164ed79bae362c76b4ee59bfa3b92779cc8b1bee3bca731cbdf197e398a8c9cd751bba10d43294f239bfa32047914eeb8b12378c7754fa19a8e20440068fa0a3232dac408806116ed463e6a3865b168e3e828c6cd490cb61f643b24e9d981e05b45518e9ca317352408189cf0ec946266a38a8d08023e828c3cd49151a19243b25185999617dc51980ee9fdb2e342fb83151fd9460e6658421098e03ba8c0cd490e2a01c43b2517f974e1c542708ad0a2fb351c33387bb1f4145ee6a4866708a61d928bccc0f116a14bc74e4fb3998a22d43d08fb2a01f22d42ac900ea2ef332c45a885501dd45d65c688b5131a3fb28b9cd4703fe3e828b8cd4707be3e828b7cd4703d23e828b6cd4904a21d928b5cba705ce2b428b4cc0f06823a728b3cc0f019e3a728b2cc0f0e263a728b1cccb0d6a03ba8b0cb8d111a3fb28afcb8d025a3fb28aecb8d0a123fb2654c24b1ba2202c2be8ca89a3335cc68c4d0990662dd46844f359b16375c2c48f34a2b7331c6ff869a9c732f346ee8e38993337d464c80e4a2b3377c4bd4ea397b23a8a8abcbd91e2545565fd8dff0f3d454e5e98df3128145465e98df30ba5453e5e98df3039d45365e98df31469452e5fd8dff0b992de66e78b79022d45266ba8ddd0105451e6ba8ddd08bd45166ba8ddd04c5450e6ba8ddd0ca545066ea89a0a27f377464785dea27b37746478a44a277376c12f51399bba323c0eb51379bea326425b51359b16375c4b54e5d9bae3972899cd8b1bae295a729cdd71b16394a64ecdd71b160bc26f2cdd71b1617b264bcdf3192e0632649cc931bca327442d4dbb9926379464e82d89bd737ac5be8ad69a772df469d4c919bbe32446dd4db79bbe32446db4db99bbe32446dc4f2997b23ca2898cbbb122a20927cbcbdf116a1ffc7cb512f97be06147cb512d823217e43bf8830a257003c11581c8a25325741ab8246a24f17842c78a7a99f714e43b58cfb0aa534be4bc82011a5e1b7c3e14e6b92f239ac1004e4d92f234bc7264e7d87c239f423085a29a470f8469181050cad3ab60ed8ead0d893c7e78f81da9e5b)))) (q (q (ReplayFast.packedGroup 6 0x94c7e852a983723ba2953cd6123253de61d78f789a4f442c33d910f193e349a952cd0505e61e8c75e8eff1e2a35f47778ccf19fd4a8e1a490b0a5432fe45ff9052a53f06e4707529da2864a6e3e69144a533202c63f8dad1ccd4a5e63f8d5d1ad238dc74c52958496202c6548d352021475e8eb91a2a527393c8d952918e76116c7458f45222a3d546288d11236639d476d8e42a51f37dc46b8d851c594a3663b9024a51722f4944cbf522dd4a1e5fb84c909054a161f18f02a507240c64e51d397ea474a719cc891f0a0e3471952818e5a35e458f908ca4ff3e0481950219aee413a926cd9f249932667ee8c99204149f68098ec7204d49ee06e880502c63ec293ccc8b1cf63ccc0ce8ca2a4ef45d43e452758b72108c78552738b7211647d7527189161654651526f97a62f64147526d9aa2353c827526b918a1f847cc52699c823e0a905cc811cea35746b68d611ad23cdc72c920b1d31496e5fb90689eeb3b1c7c151f3920632348f98f7524b644d2933cd6b2285499653f89fd1945498e48b8f88a4c329fc4fe9200a4bf3f4474085309933144464c525d9c1e3cda92dc9910c1240ac76390129eeb32047328e3106b200546988f7520553ac62d6821d12563ac292cc5ad179a45247bd821d1d61495e10e892b1e15495647090eb1f81494e5fb91c6a33f32541dd860d233d49465e28d691ef548766bc921ca49f32540ce80b3225949361528e06a49732543788681225949264418e0ea48f3d0c80852459a6646ba921ccc1248336f48bc523fa1e6155a91ec8c51f3d48ee3968bf7163e48ea91bd237192948ee6bc9060a45f35e491752399c4a159291bc31d052e44b2918d231192948d602a8dc522cd48ce4ee8cc11b7a3a72918c9fd14fe44b2917c78f20c148b65248f14a4573a34685522999e23f8a913cd89024a38b2911d2231929489663e8e7aa447122c2ca912c984b19547ee4c239846309482652219b4e39ea90fc8d7235d48760788bef20c1486690d86992431486e2dc8423240148667e18fa90dc21cb49005217816606741ce91eea42b05ac85e87031f863ea4370872d1e15484e5df8d6b229148462a68efea41f2f545e98fbea41b31f41ce8221227e386484d4f739ee63fca905c221213548267ef8d9b1f8d481e2dc8423132a469a902c7e11f5d480e5f88e6e984f13246c09060a3e32fdc83051e7a2922f147788e98a3eb3254896d12d1c2547be7778f37225b30047074cfb977e26748a34caf8c1a0eec900ce0f1c15455e5f88faca05f05d4686903111c24522782cbf10fc239ba818c5ad0c1a0eec758512b8bd63f1a789c8d1161d2db66de916499f344947788e78a2ab2f6c5bccee71ce534ee18687e11f613fb65e090a1829e3e7a8c1cd49230544a68ba8b4d2021329e81a8ca71e1d426e1598de49a3b327c7394f019e02347433d4d1b9e9a19ea893cbc9179a383474c4f4f9b5e3792649cf1b0cf6324c7b38bbb1d3e34140ee8f0122263d3c6bf916f0292340464a8c011c1e3b9c56088bd19fe188c38b8df9224e31dc6378d1b213637cc3968e95063a2d7c7268dc90e5603b48948e7d224a428479f87c7000e397c8138867234639246c28feca1372dd478d8c931ece077433d8e9f1a0a13ac5dd91131e02426c5ba8f1b19263d9c0ee867b1d3e34142758bbb1afe45bc1938482a137384c6608483106634027f6cab31fd942861b187db1a423aa48918e8f23423a62894cdaf193a39947188359000e409c79f8fc9141e366c8af4f4f9d3e34144b68bbb1c263d3c6608e351a022f0c41981491c11449e78d8c931ece19ec74f8d0509d62eec8898f011492449c70984c923a62c3c5ba8327090544c62cf913ea3cb28546f24c93993e3b9a893cf1b0cf63a7c6828bbb198633047b38d010292474a889cca51dcd3bde21a91449c1b347c77851f398de36b44818c771ccd45067e38e611f0534566268f1e9753320435f8f92a00f0a244fa8e49234543067618f5518a2344284ace8b1c8d3ff677f902d1ffa139c1cd90991bd5453e5b88bcb0a061fcc711814f16ce3e7c56c899d228e35a46b08d6d1aaa35d460b914f0f4e082c2068019212a43048619007175243ec8b784171d25401e8848e2311d635145ad904f0046401c68a8163228208627feceff205a139c7fe4e699c3a3272755cc4d1e3d3a5e74b82030f7a3aaa7afcf5f0022178c7344d399a723d7a8ffcedb1cda475c58791ff1c8639d28ffcedb23fe448c8d98e2316e235145ad8d751db631446c58dd718f61a745c68c4d1e3e140c4ce814f228e2b640b583710ac642f42d68d051e9642243818f9f1b9223443958b6716ca37a46908d851b5a3b7c3e483ed1cca3b4c48b91f3122e140c711814f133a451c1b88f4b1b923e7c2b1908b211205ac84c88e115b235d476d8e0d1e3241cc6c285031c46053c4ce914706e23d2c6e48f9f0ac6422c844816b213a2b6468290cb1b6635d46288c2d1aaa35b46b08e6b0eb23f7c6818df118ae2acc77b9113224e324c6f8875921164224711814f18a237848f28e231776307483c914f0b5e1e047bc8ff32262332c65e8bdf20f947967258e9f0cf647948948c03180237c485190a12136426446a86351a763e745bc91551bdd44a68868d111eaa3d12649d0b1076a1434156831920f23de47f98bbb1b22332c7258c932252) (ReplayFast.packedGroup 6 0x2e468d98e990d3a31ec9598ed31c622d143e48dad1b16063c6c28c4f1b662e145c887292336447c8bb925d2075447e73d8f851b4e348474c911ea6473a9445251859b5a362c7328e811b3a44cc7ef88fb230940360c789d125ed47261dd860d1e154b7e71a8c2d185e4b7c58791c91db636146d98c51252634448eb929125f239b46e4835f0e562d9c5b292af2182362c6d6869d18f644d43e483ed1cca3b4c83890af09a60fe448b92bf201a36b463d869d226a362c9498d8516be2d743ba87e9161a42f48449323217a36146d98ed3122e0fb494990c1178234446e992a7262a39ac60787591fbe4af46f88aff1a723c347b18141118a42f484f90a5133a4bfc0528d551f3a3c0c5fe837b24f63032991d1fd0eb239ac6b092ff214940368068dad18f61a7489a87c920e60fb45ba8dd3156636ec99190ad1c562f049878fed1e1a47dc6f482ad257a40745738f8aa6473c7c7218e74a01b47f48d78f1715ce1d64620873311ae45dc8ad907b20fe370c6db91ad037e40fc7ca84d70bb24032990c4d31fa63bac98fc03920794c765098f9ea6373b4c79a8e530072437a98ccd8b122e0694769907b226a371c49091aca62f381c869c00b168a3b4c79a8e530072434a986d2cd1f1145fe0b5837122fe2eda97ccd851b664a4c6d48c7d0e5237241af872b25824abc8608d8b25d61f247188ed322ee2d1495f903b1f0a497666d907ea5ff2f044ce8ecf8a06450a96fcedb2575472676d91c919ae23448eb53159c623b4c95f9044a6233f9c7f786851895335e76d92ba9e9b313471a8f4d19ae34447aa9033262231fc98a8cd325be3b3c0ba874915b20bcc76d8e431cea3614623835b161e3c7c455880b2532404489492af002a081c6f98bbd1a66389c9858e6d133a35a48a291431d3e0c445cd93131b62368c7358a291b1e343c5fd852519fd4c569888c7f1c6a3d3466b8d111eaa40cc96f81750e922b641798ecf1db6390c73a8d85188e0d6c5878f1f1156202c94c901122524abc5a68015040e37cc5de90771a66389c98a8e6d133a35a48a2914306222e6c9898db11b4639ac97f8a291b1e343c2928c1f24b933d6125857d18fe020424c8dad25321a7471b8c6707da326c7fc8cf50cf94c4e5de8d851ba246bc68187591cd628a46c78d0f1f9a13145b38b6517f614946a68ffd1a714c566d48f85235e337c5498c97098a3c5c8604ecf95b24c4471a8f4d19ae34447aa903325923b6c7218e75188e2c3c78f8f6d1cda03a476753119c6a3d3466b8d111eaa40cc988931525be2b6476d92bb1c86475c73a8d8517824c4c97c8f1f255e47f434e8c7b0eb23b7c7358e31168a4c2c9865315a5be2b649888e351e9a335c6888f55206630bc76d92bb1c86475c73a8db31b0a2f0478f9313255e362c6d6869d18f63b7c3e48e311da62d1495f92f923fa1d64735917720f641fc66d8f85261b4c3473652f99e9a335c6888f5520663b6c98992af18f61a7476f83ed13ea390c73a8f1f1c6a2f049488b7315b21fcc6e88dd31d8a3fb49878e6d05623c3495390c125f239aa989c35f161d4c467a68cd71a223d5481992c91db64aec8eb88d1161d4c3e0a0853d1f3d4c3628192a6a607368c981530b9b523cca8e7cc03239d405e1ad880b1b0a45748ba8f43034a405c984cc3b1a054c1e0179200a60b3b7c61f8d02a6071d6468153018a063fb297fc7a31d3d4bf66d38e529cab2f0c651896d243616a472a4efb9782328c4b68781243639567d68e5517de2fb422c8efa9b1f358c6c752fb8c7e3e0a689c6931a2549866048c0524c1363e5148f52a5d33c5c7c04f0f9112203c8474eb589ae3e4a668ccd519a2300c6038eb5206a2f6c7878ea125d13de663e8da91cb2396c9268f71968a34cc7b88fe11b1e3de2693cbdb1a4d4a6e21a929b232539c65de91b31cea19ac7ab90351f12373c5738759188246bc88c8e591fa635746d48db1145237e479d8f53222210d473852f98eb24af2738c17513be39c484b884b1a1d39c660591bf1ce24b4c89052f79b5a31ec34e91351da6245c8d752f598963f92979cdf11eaa116c1db860b22323e04978cae71b0e3f7a8afc69d226938f62be8e3d1e3a3e22922cd85248a457a977d145219645ca738c5ad181230147388ccd22354b5e63f92d6a5db31446888b851de239e475952eb8d3a4b6a974cc9f1ced4b9e86380c09d673acc70a526b819649aa972d29318a2344269dc70d1a754b8e5fc8bff21214b6e6d392daa5c3051472552a3962e4a8a96fcd051d3d4b6e96d919ca5bb44d496dc3551bc94b666e78de121614b5e1448da71ccd43b687688e0a06f06fc30880391956333c66992d31c1e40dc705911b1d7e1e8c56c8eaf25ab04cc8a24ecf915631fc6e48ab7255e369c76752d3994a3c3c81a52d1859e40447a18da90016381a967ce0b005e3cda923d247001547168e281fb1ec54b363098c411fa5471621a8bbf228647142b18d4d21123bfa965c9df02e2425c8448fcd1a9a3bfa964cedb239347246904c35986a3f82963cc9b0cf94b165bf8edb25614b0e0a382ad16c13de63ac8f78a58331f46d482a50eb2381c78e8d02a2ef35248bb52bf998a332c81d52bd828e0ab485852bb9c2a47268e49122a57331ec95bc9f5256b1a7471d52b393ea38ea958ce4f1e3d4abe7218d22a55b2bb48ce52ab9b0e)) (q (ReplayFast.packedGroup 6 0x1a746d39198976f2fdc5db5345a68a40cc7aa8cd125be38d2668cf571816334468852dfa5be4d148198f550e76116c7458e8f26a64cbc9728f57206a4d2c6028c09237e470488892d322423afc6c28c47236639d43358ef117a62f5c40590331eaa3d5c22d8e8b18fe22ac94c901122523a6400a8207061e02a466f8bbd1a663adc713910b1f02477c9818f851cb23cec6b0929b098a0dc42b18e47220242248dd8d591bd237c4738534ba68a40cc7aa8c511a214d566488f96a3872fc43f0848323863eba9a7c9df219249d433b8faea6a74d148198f5526a64cbc9a290331eaa1cec22d8e8b1d1e19ac7ab903525be3d346028c09181646cc8df919723563bc488892d322423afc9a7873b08b63a2c9aa873b08b63a2c74790331eaa4b94335934b1e7619c40c88c4720663d547ab91bf25a640d4888873b08b63a2c747866b1de2465c8d9929116ea22ac55b934ca6ab03b4723534fa6660c3c9a8934ea6a73144688535185122adc74c534f915631fc62391291b2a399c55b8e98a69b3a6434e911ea697311c8d98ef125ae2adc74c532fa65e38d29a4cbf721894cbe96f835b25be22ac6e9934520663d549728f57206a1cec22d8e8b1d1e19ac9488b75265e46cc8df9197238203a48d58ef122224b4c62384c11e76442c55b8e9905121a7488f80ed1c8d4cbe9a290331eaa31446885347a0be4716396925aa23f31fc88f8f8f263f00547128e311cba06fc98f511f981637a42718efd17e22264937911f24254d0e7aa845b028e22ec77a911901ba4d0a9a2d3451c694cce885933123f14d1696f93451db64a4c99992df18fe4a447a692df1db64a4c6178c511a224d1474392af16ca2d9c6c2835b188e202c7b18e6d1ad2471474392af1ad235d45de8d8506b6311c40592931eca35145af8b5d1bd2042427184631e1a22ac8089129002a37cc69993031cd64d1c94d816b0ac642f485292e30e060c4418691c91f4d471699487c1169a00547a1907120ee45d46998eb71be64c0c7359177086a4b2c8e288d7264a04941878c41216a3f546508db6a667338c860511b9c6200549944e779b62202c08488d7265200546998eb7264a31049668fd51bf2377c6568f531cee43245fa91731af635fc88d50a797e21a647d68537214d4cd65f886991f5d338e76d835b188e4a6426292aea1db0d6c62384c525ae4aba8e2d1c51e3e390c73a51c59b6228a421a8d69177a3d942d691c506222e6c8858d2726623a847708ee91e6e06e4557914521da343a8e2ca29086a35a45de8de31a22450c1b890fd1ea637e49668f891be22bfc8e28d38a59737cc6f18d851b6646bc78b8d3911ae325c9658ce31b6e363481d52cb94522ef46c28d03235e373c6208df11f2a37e49658d8e9ec70d6c623880b1b523d8c6d48d8506b6311c4058109115640448948b4d002a081c83b8d331c4e3c5c7c28cdf192d3d8e7199329202e337c5a6801520ee34cc8d78f1711ae325a743c35b188e4a629a3cd052216349c9988ea11dc23abc7748bf11d6226943f08e511e4a3eba9a2cedb25922adc96f92af265639b49a289891a2a390c73a5345a5be3b6c94992c901da430455b92af265639b46b58d751a7a31446a28b5f16ba2e440b5856325c64d1496f8edb25264b2407690c1156e4abc9958e6d1aea35145c885631ad634f4971816b188e36cc6288b5f16ba316462a84c1214a2e4447090eb06e2440c0b58d6b25be32146e48d111a0a4a444ce93471b4239ac2ee8fc11be23a1c8e48b1b02623d8c7b088bb266a4ccc5a68e251c423b6499053339f1e372c19993331f394d1e6428e37133a0dc4881856302d632146c58dc91c624c5400a8c0f21264d1c8e486e1265e3e3c6e583331f3a3c341c1862124294d1e7188015190a3d948858ea1265a22ac7c75345a14a2e4447090eb1ad64b7c6428c471b9234446829345133a2e4447090eb06e2440c0b58bbf1ad632146e48d111eca4a448e49335265200547128e311d6e4c9c73585dd1f8237c458d8f6311764c847e992d31bf218447578bf126754d169a2810926522d3400a820720e238c475b93271cd617747e08df1268e36548ba8125061e3d8466c892719423d8c6db88bb1fa94d1e6428e66a68b2e4447090eb06e2440c0b58d6b25be32146888f651a0a4a448858ea1265a4ca400a8e31264e39ac2ee8e871f814c5e6d39316a68702947ce53418bba3f0299fd1c926694cf606e830d1f394cee34c8faca67338c400a933791563e3a99ac463265e4cce1868f0c9d0f37c46888f651a0a3d34948910b1d424cb464288ab1f1e005475b8eeb1d0d4cc66528e86a65f05ac6f48463242a3c341c180dd1f394cb65df8de909c6118c7578f0d17e2495c902532b988e03a496b53299156404a993c1b11b424b725c8cf6d1c9e3c7a923cc891156491c92652df971a4b7a695c1471a554c960c788d71f1130ee61f8c3b05254b7e58792df20663d5439d845b1d163a3c33592ed23ae4c9471a872b170a40cc7aa873b08b63a2c747866b1de239e475688d11a423d5c8df92d3238246cc97292911c8e063c1af8e9916ce2e4479d925d1be2235c8858a132372146484291baa64b4b7c8198f5518a2344292ec69d18f64acc76989171b5a2f046c291b31cea40cc7aa8f5725ee3f7c6e98ab30eb2442c72c8a13254e46ec88fd10106e1) (q (ReplayFast.packedGroup 6 0x34f46ba856325c60dc4881816b15b22d7c5ae932d02d64cfc852532d9a0a3d94996910a9c77311c71d4e4f9db64b5c7368f6d1c9e3c7a9aecb911eaa40cc5878cd7185a475c63f8c2f115638d476d8c4725263d949488b751a8a30446698ccd1e9a2ef46e4935d156e2c3a9aed2c91b0a0d6c69890111be62d3400a820720ee34cc75b8e2726064c2c73591771cda358c21a8d7516ce2d9426290c126ba2dd46a2816b06e2158c84e910125c63c2c5fb88130906193c794535da28a4a6c9ae81750e9213ac17992a11b1e4c4c6fc92cb1bd20424271935b0906442c709934aa5974b349b28f8913a2325a9aec5ad1c6a10d46b188ab188e31fc1ad9011002a3adc6998b4d20ee41c47a18d851a622ef48a2929b1c064d749658db1259e4ccc99288d7244e31049668fd5195a36da9aec4350212138c9ae4f73a49a367c7b9535d977e451494d935ca54f34cc981532f8992472a698cc4710160d6c8944e3b86b64a6296bcc4701d24b5a616cb911eaa40cc5878edb252630b4962929116ea334c7a68dc906be1cac5b38b6511a24abc86092c921a636b47368bcb1c6a1a7463d8e3b26361f2448b82c520e636ec69887f315b24cbc6e9923d254e3c349ab8e6a9a631a7463d8e3b07da38ac5e58dad25262dd45af8b5d0b5a34c48fb8b0d21121fa485e934d1b0a4a4c7b292a7228639ac6aa8d6d0eee1d649818ff31fbe2acc0a18df11a723cdc77f854d266547de91e8f0d23ee25441569353203e1d646f48e6b1fda4a9c852816a9a63140c78f8e431ce94d76682910b26663ac475751b98e5231f46d48f171e3a4c2a869cdad19a61ca464190d326154c8e6f892d3264646e2631cd9b1a0531860ce8eaea6c73a9457951c39bd2138c2318efd1dea22648e14ca9849640cc74584eb05e646ec9698de926c632a2629c49918a63184631935ca66331fc5ec8bd320663d547ab910b266246fc7088ad909d646ec4098de917762fc475786111cba399471883591a623e0c6e98e0324254d9e86387d0a6cb042499293639a6a4ca28ccc1a902ae4662693cc4b1fd1442e750910aa6b3244c9ac53339a4e4cca5c8cc4d17214d867279122a6bf1a749a9535da1761ebc0d68dbb20392e465c88b0ea6b72fdc60b84829f6309fc7d853599f124a8c681882321be366c7cb53578eb24d4a73fd075188222ec6258e7ea5632fd48275345977e4a9a995cadf1ea54c5e64193169d0f35949a04b919c6a2e44743932b268a36b4642880b188e399a9a2cb9106b63a1a983d1ef1ada45247bd93069ec72c94510907ca6574cac39d845b1d163a3c9728edb1ec62e44995873b08b63a2c7478e8725ca3b6c9a28c7f11560d6c99c4f639c8e19ac6288d1123663bc42628e9899c73a0440d4ebf977a35a44ce9142a673202c81992e50cd60bcc275873b08b63a2c6288c471a2240448d980151de234cc75b8e9916ce46ec9698de91ce14b4e5e98bd71be227446ac8f809d0f1cec22d8e8b1d1e19ac99592ed23ae4b9476d8e8725221cec22d8e8b1d1e19ac99592ed23ae2e449728edb20664d14179818f206e4b4c6d68c7b0d3a38ec76989171e2e3e048ef9338a5a7314468891b31de20d7c74c4e878e56391a99ccc51235e34446f88bd717a6356281bcbc120662dd456c87f30e76116c6e9923d1dea40dc34e93530eb24ce281bc66b18a234448d98ef106be3a6299ccdd325ca19ac62887291a223cec8d992a726a3396473a4b91a6564b9439d845b1d163d5c9a28b9118a234445ea8bd9180a30248d991ab0e76116c7458edb01da391c6238e751d1e19ac7789351206631fc45591932022005471893391e7635ac5df8ab71d324c9c81b84351cb14ce677892d7156e3a628c9cc7f188e39d43358ef110da2b646e980e91e7635ac5df9267232628740db8e59156e3a6499393391bd2118c7cc8ef4a40b2fc45e19204a1db134c33884e30c224c840c08f949cff388434e88ab18fe19c485892a320fa371c01c8a691f2e39fc63b889f1f1d4be63258dc11fc92e4639d845b1d163a3c33592ed23ae1cec22d8e8b18a2344446891aaa65738d49958f5520663b6c949934517224b2497c90ed1cda3a1c6ba8d451ad22d9495052f99eaa40cc5c892c91db64cac7218e751e3e4a4c7b28cd725222dd49a287f31e9a475c97c8e6d0a064b4c7f68ab31426349a995ce351eaa40cc76d929326564b2475f90ed1cda2efc1ad880b188e36149a282f315b21d240ba8f4d18fe22ac94c8ce3202244a495780151be635a46998b6716ca4c0c735843514524a9c6c7929b228a4c4c6d88f6317364ac2743ce87255d4d364ce92b09ec737cc7b282f30e92343c7e68525183e35347fe8e0f1ec23cdc0929332a62736146818dcf262543b664490ed1ec6430275fce351eaa40cc66b91d71db64cac964929325224d1497c8e6d25a63afc3f98b751ba648f47868ad917824a9c735835f255e06c43ac93529d7f1cac86052d395b24cba9a5cbf11d5d4cbe5e08d8506be4abc8fe87591cd64a9c2818e4f1e3d4d4e0c78c7b257a0fb4959523d9782050491e52f998a230bc97c532b9c6a2e467aa903319ae3b6c9a288d123ae2b645c88edb26562adc9574b91972239b281bc67118fe22ac8088015040e38c434e91d9206e397296fcedb01d22e447365345961e2e349a24cd19b2641e28cccc7f0512) (ReplayFast.packedGroup 6 0x34e6628907ea3ef314478d4ee19dc23d5a9abc5e3090531867ab8d0518c2328a8e7cf571dc2485c757924b19fd493e927819d0166473a786cc03180e469a8e9cb4923a532b6656814106723dba656cd171c8e0ac488a534b91523d6a7b2ced31ec948be5f7922e9de736a477952cb9ba63c5a989c2a5227d4cfe6bd834b080645ba6c7cbbd1b1d4cb66df8cbf22814b8e45786a71e7d33d66e38cf49c9f219c7c14eb5991a3e3c63b8eb4a23f1f8468b50a7839a39ea738cd8317da257c73bc14922dd470e3de91d4a32f224489f53398806350c2a68d831dfd4d568389354a66738747c74e1f8ce222ac7e98e1f1f1d34b66d68c9ca423350c0089210a64703b472352119afa264c908525d9b5e3cd2885c6a3206f11647d1500d9d32434e6428e52986740546198d28996b342c65a8fc6a243077494451ab85663dda969d13f083e37929b3c5bf1b623f1a9acc191242532a663f82890d3a397277ec80b0d624ca28eacbed1af64752902c9a524093fe65de834b1b1d3c1e6d587631cf54a4e660902a9ecb1f1c7e3513198fa44c27aace15217a39d489151999e363a7c33d51a39e3e448c70a91112332468a5c1cb832246385496b91a29d4344346528ee6994f2f6c618933117213d5e7ab8ca717223a847844f2d9c9a3cb27abcf571eaa40cc7b291b1a3624a4a888cb5f161d3e2e6788f8a9f332c3c46891d6a20f441c20651f997b647e285ece431d1e3cea7e6c8a91f994cc67a4910d18a7327c7734cf59b0e41ea96acbbf236639d46d08daf1cb246a421a92d4a06b368c73552339a0a380c75892a91fba48cc7574c2797ee309a9a9d04f04623d4a7a6cbf7182645f2954c5ad259e3cdc66692a8a5230e341ad8c471b0a042446b8d291a6a3f42972cf371afa382c96784c924b54bde6c0925aa493188452c8e032492485a8c9cbc30d32486c99a92051bf63bd423180c71ed1492691d8fc32492382a835caaf066241aa976cad31f053bde6b08ef69ffb3af47fe4d119126328a962cd6d1ef645240178f0a9daf235c6e88aed1dad4ab66418da9255a2bb466aced3122e3c5a5c8ce35172233549628d110e76116c7458b0f1d1e19ac9768ef11cf2464c97b91d70a3e4b9476d903325222dd48d98cd31e9a4d4c81a8e99190a0a2467a91bd18a62d9c0768e470d3a4c7c809810908c64cc477a81912179314e5c88cd5258a344439d845b1d162c3c747866b1de239e48c992ed25ee475c8d990351d3233d48de828926a64b9476d903325222dd47a68dd30a922d9c0768e470d3a4cc485e8ef508c6314a85ecbbf17b22f5431091bb0726113484f90bd24ce28740db8f9898a7051c6295035a6a62efc9628b910e76116c7458cd51a222c3c747866b25da4bdc8eb91931de239e49728edb1eae40d48888cd325223c1c6e48b67098a2adc72391bd0afa31fc7fc936519523bf2783c24b156e46f29a9d2c517221cec22d8e8b19aa3444747866b25da4bdc8eb91931de246cc9728f3b26a64b145c8873b08b63a2c66a8d11161e3a3c33592ed25ee475c9728f3b1912464c48c80e91de239e428f8edb19a637242628ab71c8e46f42be8da926b23c1a9a9d1991d314bde71a9193172233549628d110e76116c7458b0f1d1e19ac7788e7925ca3b6c819929116ea46cc6e48b6706be1cac4688e991c8e46f42be92f70afa40cc7458dd30d3a4d4c77a8141247a4d9c8dd52f78d3a4bdc9a992d31dea1b4c0a091012375464e5c88cd5258a344439d845b1d162c3c747866b25da4b9476d9291232646ac89092c50e76116c7458b9119aa34445878e8f0cd6464c8d58d8516ca2d9c6e48ef125ca3b6c81991b31eae3d341af872b1d32391c8698f3b1796403471a92c50e76116c7458b9119aa34445878e8f0cd6464c8d592e51de23b6c3958e4723660d7c74c90d31e762d9c6e492910cd62acc8198f570e76116c7459037237e4704885925d14264c8a806d00d1f0238d48d98e7525ee47f46f888d70e664b4c3ac8d2d14ba396499990bd253544868eb8e3506b6311c6c28b671b923354688866b1de240cc5ba8c0b19a63d5c81a9111224246cc73a92e5199a1cec22d8e8b115631fc71d901122523a645a68015040e2ef42628d331d6e389c7239303255e4ce472c8f3b0b5a46fc8cb91c11ac628a48e188d71cee3f428e1d077177a302c5e98f5708b6325c88589d1238639c285fccd305ba3e4c496883f20f93bf660591bf232e442c77e8b7518161a6444c91b50726113485f90a6a537358494d51939b924b1439d845b1d162e4466a8d11161e3a3c33592ed1de24b9476d91b319a6234455b80ed23ae3a647238c47218238d439d845b1d162e4466a92c51a222c3c74792e50cd64bb446891d701d23cec2608dd3188e3b6c0768e4723663bc455b8e9916ce3724819929116ea3d5c81a911117b22f546698f4d11561a748c99331232e447a860cc8511561a7498f9010a55f31f498552c5989a4b127fcc08118fe147c66984e305ba404c3e08b4d040e4a8c7fc8e83235a33ac65f892d20514d66968800b0f722d141ee8c771e8634cc71e935920254d766d38c2d9c86348a9b0d3611a414b167aa90331722334c9488b0f258a335c76d9293185a475c6238e35115631fc9ae92af05121a7496b8e6d269a38ec96480ed2182393c98f90111f1e374c2608d451ad6))))) (q (q (q (ReplayFast.packedGroup 6 0x3a2c747866b27364e642d6862315823cfc3e38ed31cbe2ebc637902710ce482c8918e15274a2c3a9d3d3a718622e440ba8d051ec2277c9cd91bf1a1a238471a8cfb239244345df899d22864b149d093991dd2224c7ab845b1d163a3c335807f0b5a0d8c7ae82dd1d3e188c79f87c71da6397c9059027224637a44338e151fda475a9d3cd21161e4b2489190331cea3a6472c8c871ca6050c76987c71f923cfc88a8dc11be215447af93a6a75f3abc7588bef20c94eb689193ab9c2a475a9d4ce79224a392469091d72246311c7338e98a74f3bfc7c053a596e2475a9d1cc31161e4b245ba9114a74334142588e9ea73f39248eb539da6a2448a5cacc871ca52ebe6409024972735546099144a58b38d45df81751a0a4e6c8df89df1e164e6468688e10b5a43240b88d7525523cdc77b8d6d1af24b148c09145173a30645c98b9721222ebc8344c1982ea46fc7ac89df222242929bfcdb11b5e33be6908e99224545ee5c681751eb246fc68688e121fa38d47b6911120914e566a28d3d21214dee9bd8b0ea4670a5c6de8db106c632d2817cd05193e3a7a9bdc1751a0a4e6c71a8b9118624dec0ba8d05237e16b49cb93991dd213147ab8f6108b63a2c817910d24663abc9ca926522f64b3c1b18e9f1582188c2588f3f19de1f1c7238e5f19ae495c9bf8c6f204d45ee0ba8d0527324dec9cb85ad1c1646fc5af8b5d1ad22f145d28d0d11c243f40b88d75228a3bdc4ce917b209235048488c1917294e6e5c88bdb1a3b3d8468e8e9ea4af219c6dd4cef95a633ba919c17526f64e5c2d68d052732382c8648eb124664162817cb5f16ba35a45e28175237e43f48178311051641229cac175237e2d7c5ae90fd272a30c40ba937b272e16b468293991c16495c74f9233259e12c48df8f5708b63a2c747866b1de239e489284c51a1a23841af8f6d2592392472391d7069215445698c471c3d4e565c69048a4672fcc5af8b5d1ad22e940ba91bf1729495e8649058a7334e647705397999a333c7748ee0a6f72e446b48bc51a1a23840ba91bf1a0a16b44ef8c01180e4dc47bd813b1ca213149bd93972392495c22d8eaf27323b847058f371ec244349198b9102ea16b468688e126e2301c6828c0127323b8479b89df237e35a472892571d5e382c74f84b123923d848868dbd26f6116c70184c51b620d8c7e38e6127294e666528e9ea46730c40ba8e8b1ba64d8476d8e470aa22b4c1879232a72f2d7c5ae8d0d11c205d48df90fd1e7a29dc8245395986232046608e8b1f062b4c4338e4719ae36ea9c9ce411cb94e46602923b1a0a3d5a9c7cbd317b216429c6cf1b271730146049200a713135c58b90d4a70f0d7c58753378ce24cda8fcccc1033a322c7c15311935a0bf49885377a6ee32949c291f917b633fc8d48f56a70b2e446528c9f1ce63d9c7088f60a7073cfc7e385271b2a4bd2887cc7d194a135c69c8cc1033a40926ddd1d706be2c3a5bdcb17069243825cacbbf1bba2e5290acb85242947ce71a8dad23e534966ee8dfd1a494cbe6018c05265d3dce63e82a51ee54d96358880b26c9472e75e8c052395399e1448c7f1ccd38265e18dfd1c1148361528daf241946ee8dd91b0a51735ec0ee928aa5372efc94d52839b5a3214941518b97fe462a8b1cd4922c546365bd918ca2f72ffc8bd518797fe461a8b6cbff22d946065bd9180a2ef31248bb4c45988a36ea6f5cbd717fa37aa680d3771a02443a74fd3771d3e443a83fcd010cf53d8674f867aa23344647b0520b9de2482a70fcc7f1c3d3b366eb8ecc9c5b37dc71652358aca48d2914c31d2451450640b9140a65b16fc99652cd88564b32913cdf7244d44a662391289e8332147a051d198fe474267acd8d19e94d9e6df93669a6336146984c51998a314483f530f96e64c3a80bcc47202d38f63208e3ca52b147c94a52d199124b42719c2cf1c6549ce5e192729a77037469d4e639bc6398a853cc89214d4bae63d92eaa47b2dcc91e521d932a48728f2cc7b23c938de6428e369def2efc77b52f789924bda927d24f0f4548866419220a5b7320c96d524d98fa4932921c817248546966ee91a4a33b320c8ce4cef98621ccc4498cd319de31bc65f82dd204e18fc4e2907d1d1a4e02677cc311b621ccc4498cd326fe33bc7978c8126594e063118f3e99df224c12481e5205233bc79f537f91262b0431190291cc23cfa9bed229204d314e8fb8c531ecd2de65c88ca1194a2de2889d1f70cf6444c7098e9ea6f716b48df8eca9933470c8ea820323d9402e8058c98a6f3116c7c053779e122e466188b90a6eb18449b45373968a3a347e353719ada06e47284f2d9c923134796509b98f6368484d5235930a48d47ee522d899248b29b7c2dd1a714db61968fbca6d735b48a2536995da34b2958cd47256139f678e8fe0a23b15347de4d1b835e3eb28ccd17d23eb355c725512d992a224c40b912ca67f2fd499f5229938a397c746865524523cfa8a0cdbd198245025cacd0d11c205c46ba8b9525c2451278dcc5117b63c6c88991f5233140866288f1b23323c048108d049eaf31448cc5233a4663d5a98acc512629324e6288c93161d3a56628873b1d2a346c8864f6798a23d9a757ceaf1ead46fe8df8f569e5b3cb488e4e4d9c9a39f266ccc5119b141066289040a08b3144822504398a2410a85acc512169) (ReplayFast.packedGroup 6 0x478e63d89f523c5387670e8ca8a7d3162472e53e794d23e5a9f2cc31206e116c7458e8f0cd635ac6b0939da73a34829f1cb911a0a3d849cd93991c0640c4758910d1d5e2b4c16e9026a7c342447e78aaf23014f7e68893cf18f636bc7298e6506b2341481284d71d3d3446682939b1a224e629eec8bd1d214f6e618903708b63a2c747866b1de2385466b91231c8e414474c53d9852e49029ebd1411945414638b8e90a103388c5e18e911a8e35fc5f9917d015a42046bb8e2308463eb47d1908d0b520d0c46a905116d245629eac0b1143e35ec7f853d386963a429e8cd0527364e64378868119454f3e6828a211d3d3c8663e82dd22623c848124e41a3ca390481253cd9cca40fa9e5d03708b634149cd93990b5a35ec6c18f3702c23e029e4c9b51d2145ce8669172a78f14dc74853c586be2c3a9e1cb67161d4bbe5f98d7f1ad234149cd93991d6214dc97753c19a0a06fc74f53bf85823a7a9dece9f2777188c65153b98e562c3a9dbc31119f54ed67d68bed1d214ece0a48e909a23205c68853b19bfa34149cd9399016631829d2c8891d55482e1a58b78a5c332946804c53a75e314a68ecd1d17214ebe5c88c051a393a465c88d05205e3d847394c0b9862302c5ed8ef118a63a426a8cab7161d40de68291bf1ead48e608488d70d62474633892589d233a443354fd5969a00548388eb71b6e3f5292ccc47061e38b47ee8d9b0caa1fac8bc8f4318de34a2770c7a327363b8282ccc311c0637e46678ccd0d4e265c2aa87911d3e455464a8e0f184216e44959059239a49646d590a721be002a92ccc311d3e3d9c22d8e8b1a0a25b45f890bd1a462f247368e6f206637a44d28ef509820c3c92c8c7723a149666188dbd199e49628e8cfdd2472474292cd0df22c947368e68b90a0b31a9c3c88e9f1ece116c7458d0512da265c6fc8e110d4e1e4474f8ccd199e455464a8e0f1a0a25b45f88df920b21e443538e9f0aaa37e46678de9035e1a6492c8c0f199a34144b68c051bf247dc7658e0f1dce314c41f86a717ea47249bb86a31c6a2f0c81b525988b6496282cce091c693d9e6028c191ecd45568aa8b90a4b33a7c6828ee7172230c48eb8e73221a474c95d8edb20663e044c2885124b143f6187885124b336f47ee85650fd63be48bc8c6f1e0d38466188bf1217a348c5e48e6f035e3d548eb4c058f4630146048e11199e334c9004c198f463b9c8fb8e11199e334c9c651c99d5e41fc70891f6a74f1ebc0d68c45203d4dee6038c111ddb341465193989b1b363465087c1040e42d46da8dc31dd945ae8b59050a2f738d46188b9102ea34149cd939922f6304465191bf1eae116c7458e8f0cd63bc49bd8f611a1a23842d689df26e23cdc9d391c91d6244347578b8d18323db49bf92591ba6140c187912aa4b32e4461881751a0a4dec2d6939b273245ec68688e126e23cdc8df8f5708b63a2c747866b1de22e3460c8f6d26fe39e49d38eb11d5e4e847b089df239244347018c11194636f4892807f24b22e440ba8d0527364e648bd8c1119464e9c7588eaf19823d844ef91bf2392443470185ad1a1a23849b88f371b7a17ac1879178a4b33f1c1b18e4927464bee8eb84c127514e8e6608d212746448c1878fed1d3249046f48c8725f5432673c91251c9234848eb9123191a219c74c9269a4d2394a9d3d3a718622e445df917b0276343447091471ba639446b58d5d02ea34149cd93991822328c2d693711e6e36f48df8f5708b63a2c747866b1de24dec7b080ad21920c445cf8503221a0a5c92c845920de37fc87e8df91f462fb482c52599d5e0c3c89553a7971a306287ecfc90f8e001c7698e81201a0d8c962cd85186a46ba806ce79224a392469091d7201a448a895cc31052e36f468291bf1eae116c7458e8f0cd63bc49d093a924860d8c895517b98622e440ba8d05273646fc7ab845b1d163a3c3358ef126f63d849cc8d0d11c2277c7748f0b22f638d4962937f21fa37cc60b8ef7274e05d4682939b237e277c78590fd183a305c71a8bbf2732343447081711aea49646188b911c6a343447081751a0a4e6c8df89df1e1643f460b8ef7183a306c9bd917b1eae116c7458e8f0cd63bc4962937f177e4e647748e79224a3d8405690c9133a33ec71c8dd30a0644346a88c31063a37cc747866b27360d8c9d78df91f5a3a7c82c8a2122e630b44a791151db535467248d2123ae448c6238e671d31496660c8b971732451c92c8d5125c14e9e757889327422e3460c8cfb1ba60c4428193a9221a0d8c9d7cb9323ae311c405924497273bc470a91231cea3a6472c81431e7e001c74089f5235d43f671a8bbf02ea34149cd91bf13be3c2c9cc8d0d11c243f45c68c19133a2e4c9d78c3117222e3460c81751a0a4e6c8df8f5708b63a2c747866b1de24dec8bd92c526fe4e647748f6111264e849d38dd30622140c88693a906c63d7416e8e9f0c463cfc3e38ed31cbe47948138e9910ce4eb29d3cb91186205d496293a11a0a4e6c9cc8ee91126343447091bf13be3c2c71a8bbf171a30644ce8b9326f645ec7ab845b1d163a3c3358ef126fe3d840b89089268a33ec8a191c91aa644349d38b9102ea34147b089df273646fc60c8d0d11c238d467d91c9221a2efc4ce9143258a4e64774917b1eae116c74593a306c63a7c61893a1112634148df8f5708b6)) (q (ReplayFast.packedGroup 6 0x2b433b90cb1ca239b485e90331a462c3c6de8db51b922d9c9e54f2996ce4ffc5ba8b5b0a9a164479488831f4e3ef49d2860b1f214f2e9e78db11a0a40dc22d8e911d3e463c6a68d8327963e046c3918514c614c40038fe51fd6149c62551859b1636746249184a7d72e442d68d0527364e649cb93eb1e6e375c22c93ff17e23d848cc90fd172216b4682939b27324e5c9f58f37174a11649ff8bf11ec246fc70182971f46443453c80ad0d324d3c7a982311d222c3c201918f16ea47d287ed0fd174a11649ff8bf11a0a4e6c8df869924e64d3c53c80ad1ea608c474893fd161d43f6886836321fa2e949ff8a79015a34347a982311d224ff458750fd9cde3e8c6f488331d6243f491c5199972216b4682939b27324e5c9f58f3708b24ffc5f88f61233239bc34c910d052e2e446828f6127fe2fc49cd939708b246647378699221a3e8c9cc8eb1106606bc6f485ad27d63cdc6188d05206e116c7458e8f0cd63bc473c91251aa237249b08e49205e3a7c76d8f3b23ae391c63e81cd269a11540e68c47244d4d362a883491faa4ca2a01cc31206e116c7458e8f0cd63bc473c912523ae2c3c55b8e48a47330c49ff903708b63a2c7368e112472391a9fecb7516ce392c6ab918ea3332e949ff8a79015a34347a982311d222c3c5ba8b6723314fae22c93ff17e21a8c7d18a791d2235ec8be8b67161d4ffe61893ff27d640dc22d8e8b222a335c6dd53ff972230c4682903708b63a2c88a8f6127fe44349fe81cd11564fac63e8c47280640444058d512591500e5c88c471a0a3d849ff910d27fa07349388c7d27364e645a682071c4e429c89e8d950b3e45d41878ca2a7ff4fac711903708b63a2c9ff8d0d28064fac81b845b1d1634149e38eaf222a4d32719ce4324eb39d475553ff9862341481b845b1d164ffc62393eb27fa2c3c93a93c720a23abc9d89115222e138c7198ab7259149d69f58e23206e116c7459403015a34149cd8e2327d62ef48df89df02e249d481b845b1d16445293ad34d1d5e49d48408f0b08b23e8c5f68e90a80735446c7911518624ffc9fe8edb259239ac074880b1b0a4b029a6cc3127fa4ffc81b845b1d16311c9f58b0f27624d342628b0ea69b445c2718e33156e4b229ffcc31206e116c74593ff222a335a9ffcdbb27d53e669608e58a4e334149cd927127314fae61893eb171e40dc22d8e8b222a3b6c7218e751d554fae618903708b63a2c9f591151db54fae9fe8b0f1c8630b473a8f1f27d62e0c7cc87c91da6245c00588d118624ff46d38d8b18fa323c682939b27324b247628d851f0a4c2c4fa9303194645dc66d907a9f3330c461693fd25ae4fac34e92bb18fa3b7c7cc92c8a7fb30c45c88b0f1c4640dc22d8e8b1a0a4e6c7b0939927fa3b6c7368bbf27fe4d348ff835f20624aa47588c2d221a4f3c6d791dd1d5e31ec7328359222e2b4c2a893e327ad4d365878b65172230c4682939b189a4ff466b91d7188e22ac63f93ff1db6390c73a8f1f2246388c736934d22f63d849cc9403185a37246f68c3127fa335c8eb8c7f11563b6c7218e7509824ccc81b845b1d1631346239011002a34cc7369403185a35a49ff91231c464d345df917b222e3d140848f811aa24b249fa8d85260642fc7358df91b1d37b6886903106224edc0b583712196425c88480c11aa24b249fa8d8506b637cc80880151a664c0c7358a291b1e4f1c6f68d0527364e642d68df1235e3e246d88dcf1e6e1c2c6874ded9f523eec1868de90fe142fe61882071d062d34682939b273216b46f9830f1946382c9f18d81228a158c8468bbb17de42fc75753339b12049489454039722341481b845b1d16311c4558c7f27fe3d84144940318624ff471d92c9206e116c99981311e8a3e046188d05189a4e6c9fe8edb1c8639d478f8e6d1c4638ec9648f6d11c243ac4c48d6b1b1636cc9cc85ad1bda3624a028c311a0a31349cd93fd1db6390c73a8f1f1cda388c71d92c91eda158c0b58d6b051240dc62388ab18fe35d45878d45273216b46ec8da1230238dc8488ed31c62357c3e380151f1e37a48a680b11e6e4f3c9ef514d98624ff47368d0527364e648188c4d1db6390c73a8f1f1c463db486580c10ac6422c0b58989171a453460d8fa8a80b39ac2ee8fc101623cdc6d791d91b8250043e4533398624ff47368d0527364e648188c4d1db6390c73a8f1f1c4638ec9648f6d2196030447090eb131235ac1448c47115631fc7e085dd174239ac7e18da11bd24ccc71b5403a21a13048089117002a4f047188ca8a80345dc83d53df9be22c6c7f5833b1ed54ffe5c88c311a0a4e6c9fe8edb1c4639b45df8b0f19ae3d849cc84c5185a4ffc61893fd1db62c3c2628c2d19ae4f7c62f8c592772475c94c80ed25914f7e61893fd1db62c3c7368e23177e13146168c7b0d3a34149cd8e431cea448c9cc93df01da2c3a9efd2c927ea49dc8ff8c7725523ac49ef8eaea7ff443481891ff23ae38ec07692c8a7fb40dc22d8e8b22294fee3538e9ea7f3341441f8e9e9e4b34149cd93991d6235b49e491451e4a3e8a9fbc9931f694fd670a91d711564fba8a6cd05273646fc8a691e91e154fce47090f91ada3fc46bd8e90a7e330c481b845b1d163a3c3358ef1098a3a629f7ce151a4234c48eb52779b0a4acc5599276a7db3fbc5008c4aa7d740dc22d8e8b2229) (q (ReplayFast.packedGroup 6 0x3a3c7b093991aaa35746b98d671d222fd48be918f1d3e14643008af30aae0b046e48e531da6399448b83592822380c9d892651a0e39b487e8f3b221a1c948198e7526c239ac24f90191ed63ca43ac8dd303423e22a08c2c1190e135c81250e997ea43a2630cd0527364e5c9ee8b0f098a4fcc81b845b1d163a3c3358ef11d32348c87e8c612822278472790ff175a5022a08cd05273640dc22d8e8b1d1e19ac778939727ba2c3c2628e991a464fcc87e8c611a0a4e6c9cb93dd281635ec7484c619a0a4e6c6458ccd1bfa4e646309123206e116c7458e8f0cd635cc6b38d211cb24ff47c28b451a66503e6e48d8526054fce7008d0527364e649b892a927e550364489024a8173fc460f8fb6a813341496f8eaf199a4e6c81b845b1d163a3c3358ef12732131474c8d232246390c87e8edb18c240cc6458e1527fe178c81b845b1b924ee407691d71a4237b41678f8500162d147a18d33265237a432c8d851f4a3bd4681827f15ce3daa727d3ff0fde43a474854079a863df28a6cd0525be3abc95a8d0527364e5c8a6903708b63a2c587940727fe4dc42b190e91d21501e87e84c51a454ad6682939b27323d84377910d24ca143c2448df119824e5c9ff903708b63a2c747866b1de239e48928c87256a34845878e4926c2448c76d8e7520663e044c294050fd618fca03885121fa4dc42b190e90e5639cc8eb83bf1c9d501e682939b27323d84377910d24ca37c47ee88670e56475a95acc871b5a27d455991af122e3b4c95a4c1b9b46116c7c08f6b280a361c02f81a515663f829f8cd21161e4fc4891514d9a0a4e6c9cc92df1d5e3d84377910d24ca143c2448cc1191637b4428903708b639ec3dc94051f0240cc76d8b0f098a30b2a02cdc5130a45e26f6d03708b63a2c747866b1de236a46908b0f2246131474c4cb1a06e116c7458e8f0cd636a46cf939ca5bf34149cd93970b5a4e646928f3727fe2fc422c86a31f4629e45878fef1d2143a66bd936d83ba45f2878d0331d863b6c66b8e6d1cd64ee40d892711b4e475c853828900164f46769919c9fdf35ec9e5c40322f94fae9ff8bf11a0a4e6c9cb84590b5a4e646928f370d463e8c53c8e911af645f42018b0e9a4b34149cd939727fe2fc469293eb08b240dc22d8e8b1d1e3d846de93cb24723fbc70193d1052e3e8c73690fd1e76443437490331cea348c9b08b0f01da391c9b690f09fdf4fac682939b272e4ffc5f88d2524724f2c7f793eb1a0a4e6c9cb93ff17e234949e593fb1b7a4ffc5f88d0527364e5c6678f6121d236bc92e8fc70aa24db488690330d3249cc76d8b0f19ae39b433b93611906432c98d88d10016475c9108e2f18624b7a874cdbd1a0a4e6c9cb903708b63a2c747866b1de23a6469191231c8643f46908edb20664db48744fefa1023c2c58750f1a79e3aac54886e124ba3e6c6ff8feaa0333f0c3708eaaa3eb3d648df812923e93c2e6de93cf1e163f1c7e488971be24064682939b272e4ffc5ba8bf1206e116c7458f592066391c7b588330bc638243748a79015a427484290f11f4a09fc7518678a03339b46418e530f923b4c83890751c42002c1e98c4b2442214462c8c55203249047f78cb11b713c2e58787c71da64f3c81b845b1d163a3c7298c83190a3cec7aa91d711a24d82840d03708b63a2c747866b1de23a646918b0f2246390c6908edb01da391a91cd03708b63a2c6d58daf223b43f469151f58156429292ec7c71da6341492e8e9ea6db4ffc5f8903708b634147b08df10aa2192c3b3910d1f023dac2dc869924e61534090910326d943a66d593fb1f8e001c77c903708b63a2c747866b1de23a648918e15161e23448eb8c8901d239ea9fdcd0527f54f2e682939b272e4ffc5f88d2527d640dc22d8e8b279643a49e78d2321fa4fec9a650e9a7d64f2c6d88dd11b7a34149cd939727fe2fc4692903708b63a2c7b090e91b6236f4682939b272e4ffc5f88d25206e116c7458e8f0cd63bc43998fc70f8e001c7698ef91d3e479474c8d23172243f2874d0e927fe2fc4682939b272e40dc22d8e8b1ec2390c87e8edb2066391c4198e0922060cb48fa8df106c601cc0b0910d1ed63e042dc8121223943a673a8d23224638546868e6d1c8e20cc70486e914f202b4881909d210a43a419693b923ae4a0c76987c724723f1a9a6d03708b63a2c747866b1de23a649fe8d231c863b6c8918e151b624ffc5f88e47106638243748a79015a440c84e908521d24ee419691d719123e145a28d33258a4ffc81b845b1d16391c4198dd117e234147b0923986c6058488685b91e51343664193fd1f0a002c7698e52a7fb37447624f29961e40dc22d90331e523e028facdb11b7a3f1c0038ef918fa1ca47c24d25827634925c8cdd118fa3b147c24ea19d422e4298fcc31263d4cc69988b90a69f30c48604f5598623d5287ecc3121793d8e6188f62a1db30c48764cd79862335a98bcc31262d4c6e618931aa64330c499052c998624b227a4cf49172133f66188cfca21b44345c84e8f98623a3a81ecc3120793cbe6188f2ea0fb30c483e50df9862437a655cc31195539ce7398b909e7330c479c519998622f645e98bb519f947fe61891fe9db730c476d4e6d986239b2624d3ff206e116c39981611ebd4f2e61893eb1a0a4e6c9cb845927fe2fc481b845b1d16380c9e88cdf1f46) (ReplayFast.packedGroup 6 0x116c7458e8f0cd63bc473c91251ec2499c7b6899d276e33ec281939d228a44346e98d6927ca0d8c9dd80071d024b129f2cd211c924f9489191d7075e3a6414488ab188e3d02933c5631a0a4e6c9cc91f31d5e3ac49ff903708b63a2c747866b1de239e45c69111177e3d648df8b0f1716411c6a28b7524ce29e468291f31d5e4ed481b845b1d164e6c5c68eab1cea390c76d8e471d1e19ac77893ff27323ac490290331dea158c77b8e59161e2dd46a28f59222246fc8238b8b177e1d649a4935f17124512933d1b71ad64d248a2541b9a0a4e6c9cc831d052e328a9ddcd0527763a7a8f9d04b1a224e845c6911127fe3d648df91f3174a506c4ce8b0f1716411c5ba9348a83747cc6b48dd72836158c5df8d0527363d849cc9143223645146e99031221a499c7b69055273a4f8c9f88e9f2776507400352679ba640dc22d8e8b1d1e19ac5878eab098a39d47218e591db636949f18e46a09734149cd8b8d2222158c5df8d7527323d648df85ad1e6e4aa488d8d6d26e23bdc4ce9397161e412c7058d45231a35e45b28d5aa7e340dc22d8e8b27e14e7681b845b1d163a3c3358db11b4a4e7282ad03708b63a2c1b1855127e34fc472392c8a14b34149cd939922823e0c9148ca2a7c734147b0939b273240c4886855115a632048a08ca324524f8a8f9d41b1a0a4e6c81b845b1d163a3c3358ef1171a44442b18bbf1aea3d849ff8f59237e47cc6b58f6d161e3aac5c5904b208e42946a28b751a7a39d474c918d01da390c72c8da1190e394c82a8edb1da6357c72387c72692499c88d819120a147ce682939b171a44445df8d7527324ffc7ac91bf0b5a47cc5b992fb027626749cb8b0f208e382c6a28bf7028a431297dd2fb23e634147b0940f268e44345868563177e40dc22d8e8b1d1e19ac7789143223635748958eab1d32321c7298ed326fa3a7a828cfc70aa244329a4cbbf1aea34149cd93ff237e04ec0a2934920bd4df63e393baa2570d8c9ff8b731a0a4e6c9cc8fed1bd244ac1b18c8105ba2acc9be512b994632048a052fba3e634147b0940f268e44345868563177e4e6c81b845b1d163a3c3358ef11cf24e648db8b0f1a424d844ce92ff0e56448c76d911b27ca391c74c93a30aa2497465181431e7d47ce6828f61281e4d1c886941b206e116c7458e8f0cd63bc473c8563177e44948f9899d2286446c6ae93d71c924bea5c9c4c123ad4f5e55983631a0a4e6c81b845b1d163a3c335939927ae475c5c98ca3061e44aa9ebc3631a0a4e6c9cc8c8d10ce505c9eb51f3a06e116c7458e8f0cd63bc473c8eb31d5646dc8eb8e9910ce1ac48f953479a0a4e6c5c691110ac62efc9cc93ff1eb246fc81893b72292451c5c58d5502764d1aa07d41b0ac634149cd903708b63a2c747866b1de239e47b09399281e41445c6941b281e341431e8563177e37dc7a8899d2236506474f5051a21a40c49db8eb31d5646dc8eb8e3b1d31446e682939b273216b479b92a926d5503e6e9903708b63a2c747866b1de239e42818eab236e39d474c8e591b5a321c7298ed3122e503aa0dc56322f634149cd903708b63a2c747866b1de239e47b093991dee4a6c9a28d6125524434a0d8c6f197e3a7c88d8d051d3e374c7b0910d1b1e37249e28d5120a20d8c6d8941ea0a341446828e9f206e116c7458e8f0cd63bc473c91251c924b249ed91d71c8e4ca445593330aa20d247ea511ba236508497f8eab236e2c5c74c93bb1dba4acaa0dcd051ec2158c94d910d27364e6477b92a9268a10d481b845b1d162e3431e88ff22f6506c6c78a2920a24f146a88f511736343c6ff8c1f1d3e3ba45608baf138a3a349dd8f3f1d0a4b22a0dcd051ec2158c94d910d27364e6477b92a91ac24d1481b845b1d163a3c3358ef11cf2446c9bf8e9f28324bfc75591b71d32506c9dd54219a0a40dc22d8e8b1d1e19ac778937f1ba63d8488693a906c6507e9dd8007283b3a04962541b990e3b7472954199a0a40dc22d8e8b1d1e19ac778937f1ba63d8488693a906c64eec0038e812589446e2b193451ba634147b0929b221a4e6c9cc8ef7255240dc22d8e8b1d1e19ac7788e791eda19d468a8eb31d32475c6d78c871ca60a24433911aa7b7375c56993db24ad4eee1b18d0527364e6491993bb1e7d505e1b193a11a0a32344339229204e2b0474f5415a8263f42867d25b2316433aa09ce81000d502674c93aca76b2efc682939b27324ffc41993b31d624ed287fc80b1156311c727c35b202148d66d791e49bdb36ac89852f5a0ea388497a514d9a0a4ffc2f185ad27364e648a693971c1635e45fb93dd1f423a428a6d3f31c694ad61df8c871f054fce9ee93ff1a0a4fcc7578bf1221629e48748e90a7e74dec66093f31d21306e79d9360a7e74dec9ee93ff1a0a4e6c81b845b1d163a3c3358ef11ec24e645fa8d7b03ba45f42b19371161e4fcc2628df10dde1224287802b221a499460d93dd2569306e60d8e991a4645348918e4321fa2f0470a8edb10a237b48eb903324f2219c7c08ef924693ca66f28c619cca0d64a08510b9786442a60dd03708b63a2c747866b1de235c46b38e991a46448c7218e591a423b6c60d9032a7e734149cd939727ba4fcc58784c518c23ca49ff93dd0fde43a47484f299e52502c6bd8e909e53321c9ff8b0f0bc633049ee8d0527364e5c81b845b1d16)))) (q (q (ReplayFast.packedGroup 6 0x40dc22d8e8b1d1e19ac7788e9909824eb297bd03708b63a2c747866b1de239e48928e4917254d0e0b5899d206e116c7458e8f0cd63bc44c48ab71d3230b469191231db6396470a90331c8e17748eb8ad32686311c70f525588b63a2c6f885510fb624347238ec31f023dac9648d3f12ae35ac7b6898924a9505e9d08d111a0a4e6c9cc8c8d10ce450474f8ca3158248a481350a5a6922eec8524f25a74234446d883632776001c740902e9e4f2c3c68293b51d5e34447ac9111209646fc847939b27324ffc2628f271e4a505c9d08d111a0a4e6c81b845b1d163a3c3358ef127324ffc2d690cb01da4dfc8648e0b17ee4bdc9f28f810fb63f1c3e380071da63a04817900ca82f03b481990c919ae4b2465191d71566505a792d3ff1eb2444482591bf211e3c9c58784c51a0a4ed475793a11a2240dc22d8e8b1d1e19ac7788ef71e4a3db49ce93d71ba64ea2817cab32589432681b845b1d163a3c3358ef126fe4e846888cc121924eec2f5830f24813c9e4ce8bbf16e60ac428193011e4e451a845d3a11a2234147e387c71cbe409c5608e9ea38f0c3c8b25029a7fe40a45fa8e90a053446c1b890cb0b5a34149cd93991e6e3d8488693b51d5e412c9ff91bf2052471c5bf88e121f205ac825908b18024f848179151161e35f44ce88e102d6425c8658d6d20962efc6ba8d0527364ffc6a28b751a86392c6ad9181155e0d0c118906f1742343a817cd051ec244349da902f27e64dec4ce8371221205ac84b8d6d1a0a3abc7b0910d209642148418bbf1aea4e6c9ff8f591d3e39cc6a38d7b161e2dd42018e4b22fa37e4771898911a24e548c08aaf0bba343c0298f9d100a3a8c80285909dc73304682939b2732499481b845b1d163a3c3358ef11dc634149cd939924ca40dc22d8e8b190e24849c98e472592318476f4ee39d3230b418791231db634847238ab311ae063c56983491fba3b8c7e951c7a72e3ba484991c725ca35e4587914d1be6334c6b6903708b63d7481b845b1d1640cc7238f8108aa2b4c9fc8d0527364e649328e9f1582409c1a489c51cbe3adc32a8fd3204630dc67890d49ebb3d74682939b1db6390c73a912319ae4e6493293f915a6320416e902706b239947128d2906be234461693691a4134a68eb84c1188e19c46944f5d9d863e046c48edb1c8639d48918db319ae35148258d75206e116c6408f5d06be23446168dc916ca34848488ab31b5a47b46a49319235d3d768eb93f5098222ac55b9333051230b2814d04b1eb246fc5c6908e98733e5c61c5027a04e31bc81453e3a7c63a2477553e3990e0b7481353e19ada412c6ba8d0527362e94748834b1af64f845b28b0ea727321c569858927263e0a5cbd08721123bfc2d88deb2059446e2d68d0527364e6479b8d6d20962efc9ff8f59237e446c9b89149133a424c8478bf71af22e5c84653b5a0962efc682939b27324ffc7ac91bf0b5a2fc49da86772206432c9f18b0f1eba4ed433b90cb1dee4ffc5f8904b177e35d481b845b1d163a3c3358ef116be35145ba91f31c963c946e98d41177e45ec6b493c7265645126a0ce991a4635048918e591eda38546908da50eb241548eb8d851fc22e2448b4d41a76a19dc8658b5f1eb2412c8df908f1a8235146ba8f5d0dd234149cd8ef72302507481b845b1d163a3c3358ef11ad23a6468a541d9ca242448498d7f1d214f8e79b911b26e226748498d7920ca1adc888908e97133d0c933cc7f21fd3c968258f59237e3c927aed3b50cee432c8258f59237e2c3c5af8f25276a19dc58791f316be432c8258f59237e374c7ae93cf1b5e506c7b6926706c64eec0038e812589499e81b845b1d163a3c3358ef11cf2449472491d7188e399a7aecb8d211d3c9667d8b8d211d47ce5df904b1a8a4ffc5f88d7516ea392c5af8f59237e06bc8f9847f0a06423a8f9d0cb218e2efc7cf862d228d4ed658793b527fe48145f88bbf1a0a4e6c81b845b1d163a3c3358ef1273216b48f9937b027611647928fa31f5e3cdc6fc93c71bd206bca0d8dbd1cd23a6469191231c86385476d91d71c8e19c4260855124b147ce5b3904b237e34149cd9093276a4ffc9028bbf23e616b4682939b27324f2479b941b278e37e48df90931dd24ffc5ba8f5921063a8c5f89085206e116c7458e8f0cd63bc47488e9f17ca188c84684c91eba4ffc5f881d30cf13d767d781af1eba499c6d791e51da61f1c7e48f3f1b8215448f552679d3230b48918edb1c2a40cc72391d71dea3e0433884c124cd4d2697793e5a06e116c682939b27324ffc2d68d5f1b8236f47c08e0b09924232734d03708b63a2c6d792ef1c8e3b0c66b8ef523ae0ccc14484c1190a39a480952ef9b5e506c2a8925d1f8d417ea0d903708b63a2c747866b1de23a6469191231c86385476d91d72066391c33884c11dea15440a389c11fa63b8c7f1526786664cca8f9d3ff17e2412c7488d7f22f9412e5df917b206e116c7458d0527363d849cc93ff0b5a29e482591f31d5e2fc475893b524ce4ffc53c8d0527364e648f98eaf1d6248145f88b8d2222158c5df8f59237e4edc34c9273161e2e2c7d6905f1d222dd43e8873917ce1cb47518590a4cf4434a0d92671bf24fec9e78fa31c8e116476d8b0f1d224e5c61684031c1635a47a98aa525dd499e2b18d0527364e648f98eaf1d623bdc8258bbf206e) (q (ReplayFast.packedGroup 6 0x40bc9b0508f800e3be44288c7d1cf53ba67018d051ec2446c886904b27364e649ff91bf0b5a3ba48498c170f1e3cdc8478e911e9a341474f86231d22421c844903708b63a2c6fc93c717ce41b4723855122063cfa836d239206e116c76d8b0f1cda390c6168e751906343472993611da634f43e391cb23d63cfa7a6cf4d08062c3a881c00726da3e6e77c8deca6db40dc22d8e8b21fa49746915215a06e116c7459214a3d715443ed91eaa11f34149cd91bf21264ffc9d98e9103ba3d3288dcd05273646fc88d85b90846424a88dd3ff17862fc4682939b273216b488d872d1c16423c9d992df1aaa4db4748508f97864ffc34c911b237e34149cd872d21263d648888ab9211e11645f892730dd23e6c3709103152241b419690a30b5a4e6470590852106431c0948fc301622c6c4d893eb1d2234ec5f385dd267a3a8c33c4d3b97f637fc49c50c797864ffc34c8f59222246fc88d8ab9211e2fc4682939b0e5a424c9398677218e3e6c69d91111eb246fc78790a09a7716b49cc8e0b1b6a15346f9904b206e116c7458d3b2066391c7c08dc5213d34ee5e193ff0d3246fc682939b0e5a424c7ac91111572423c5f892731f3619dc8638df320963b6c7368cd71c8639d489190cb23ae32249fa5001898a2c3a84fd03708b63a2c747866b1de239e4892909f23ae36247248f551b5227440c787291e2e49140d28c712582500284fd03708b63a2c8e290fd1cea448c63f93f4a38b32243388d8901d222ac89450cba74a42827cdd3ff16ea2c3a88dd3ff22362dd4587511ba22246fc7ac911b1d224ffc7cd8bf10b5a34149cd93992196382c5e192df1aaa45f45a481dd0d3246fc84992730dd244448e291f522060cb405690f5213e116484290831eb22a445cf86e120da2a5c80086611a763a8c147511b971a423a7cdd3ff0d322fc4748908517ce120a8e2d3ff0d322fc48df8d052736432c849927322060cb48888f591f4e1b845c6908ea1974ffc5f8908d1afe3a4290ad3fb279e391c6918edb1c852e7e7d48b9f1f7940c66448e7aa76b3f1c6738feaa09734149cd939927fe46fc5df904b276a40c490a83712196471482591111eb246fc7cd90cb223634149cd9399276a40c482593ff237e496c9da83110182446c682939b273240c43708fa71eb2412c84193b527fe1884751911b210a3a445fa8b0f16ea100c409525ba126496c6bf8e909f372e3484751c5a2063abc5f8869924e63eb48498e9117ca471290acd0527364e649da9031209644447ac91bf276e2e34847511ba23634449d08d0527364e649da90311bee412c6ee911127fe3d648df85ad1be61cb44838ab91c16424c8478cc11b7a3a74921813b0dc22e3c9db8311242a14a431f85eb02d637c47e38f3f1b2a36c46ff8f9b1bf640946368c8d1f8a458288dcd0527364e649da9031209644449ff8f59237e16b479b911b1ada05ac1b888e11e96441487c8b8d211e0c445878b5b16ea43ac929872d120e424c8a6930127c23e42929d3b51a0a4e6c9cc90310b5a3cdc888911b1ada0c4487593ff16b6432c06088e121f20dc4882816b2096494c9f993e10dc23b247c852539a0a4e6c9cc93ff237e494a875d0cb018223848758d0527364ffc69e80b11f8248545d089071f75494e9cb925321254ed65c693b4a55350142f553b59a0a3d84886904b22224e6c81b845b1d163a3c3358ef127323d648df908f276a380c9548eb11d5e3c9458793a1206e116c7458e8f0cd63bc41af88d126fe49541b193bb000e3a0481752559eb2444482591bf211e0d7c81b845b1d163a3c3358ef111a24dfc9d092c91a4240cc8918e99190e394c76987c7212e3f1c9dc92549e4b3c9458790c924aa1314076937f25ee4ea2864cb0f1a0a4e6c9cc92a91d623abc79293a11c0616b486493ff161e34149cd939925523ac47578f252742380c81b845b1d163a3c3358ef11cf244946078bf7182e328c9eb8ab71c92475c43384c124520b7481353d79e4a4e84825903708b63a2c747866b1de24f5c6d794171b5e4ffc5ba93a1210a40dc22d8e8b2066425c977908b1c8e37a49ab541799ae475c2609416a7af4f5c74c91231c2a34848eb8f6d282e36940769342a193382c6608dbd219240dc22d8e8b1d1e19ac7788e79224a375c55b8e4925ee4fc48eb8ad323a1432686490291eda03b49d08da51b5e4d0a814cfc70bd60c3c92053b59eb2444482591bf211e26746828f61221a2efc9cd903708b63a2c747866b1de24e649ff85ad276a40a47578d1127422c3c5ba8f27214a0d7c281914706e23d2c98088d11bd24dfc895925525924e8c8198ca31c16422c5fb93e4a14b3c9c5878d05276a3abc7ac9111209646fc84790371e4a495485292f7156e4f5c5c98daf190e4e8481b845b1d1634149cd939927fe16b48198e4715a64d248a08bf71c152e4e66b8b92a14b40dc7ac9111209646fc8478f271a0a4ed47578f2524aa2c3c9d08d11133a2efc22d8e8b1d1e19ac7788e79224a42946ca8d5d1b4a36bc8a2934325924fc4724903315a6475c6468c47244e30cc71690bf1f01429668293b51d5e3c949d08d11209640dc22d8e8b1d1e19ac7788e79224a505c8eb8e151c92335c8918ab72066391c74c8ad3190e429284bd087211240dc22d8d0527364e649ff85ad1b8236f47c08e0b22a300446a1932ea7af) (ReplayFast.packedGroup 6 0x3bd49fd8dc113823f1c3e390e521b63dfc4ee8fe310a231147088951018e34aa82fd2152472417c6f3903708b63a2c8198e471f0237049774de79e1639b289cc5ad1a0a4e6c9cc8e0b20d24ffc88d8a79240a16b4682939b2732382c6518bf120963d847ac9139278e16b4682939b27324f2479b9239206e116c6f385ad1a0a4e6c9cc93c91e6e506c9e38df9206e116c78590331f02370474280071df244c26f3ce6d24ba40cc7428dc11f0144e688686990e5a3a446bf8be720c6395c84e844d1d462ed284bcedb1cda335c9b091d71912429c70d8efc9dd340dc22d91eb223605c48258d051bf61f8474f86231dd21f1c00390db1efe3be484b904b206e116c74593fb242a391c6a88d8f1db639b44288cb11cd6283489c5097a12e3a2c8198e471dea270458989b3188a379a84bce6d1b563c2c7368cd7214e36ea774d04b206e116c7458f3f27f648547618e471aa2363c7c08e6d1962370465a51739e7e43363118e9ea0d335dc88d8a7917864ffc5f88fad1f463a446a38d7f210641a4833918f0f660d0c86650839a8e2fc45e18fad2106106c4a791729e173b6c785511b9a0a4e6c7b093990b5a446c8868ee9212e49c47258df9278e4ecc9e48f371b563de493890809ef3328c7bc85ad1a0a4e6c9cc93c91e6e36ac93893ff17e240cc9f28e85000e3be48984f799db63c2a725cd051ec2446c886909717864ffc5f8939b273216b47258f371ef2382c96f8d551aa6431c8498d51211e2c3c6828f61221a21442d6939b27323cdc6d5927121124ffc8df801122fa3ff49e28e731be6330c92081a50f72429ca0183632589423e81b845b23d636f46d592711a0a423c65a8e9ea127431c2d68d0527364e647bc91bf2126392c79b8f612236443484b927121093c2e6168c831ca63b4c0058851244142168519084a18f46fc682939b1ef2424c2d693991c16392c79b8f612236443484b92711bc6431c785900126993de67bc8d7f1d213de69ff8bf11d2245f42018b0e9c9734147b0911b221a425c9388ee917864ffc5f8904b206e116c9cd93990b5a392c6828f612236443484b8bc320964e6c81b845b1d163a3c3358ef1273246fc2d68f7927fe35e45f88e9122fa100c5874f799c16424c96f93f31aaa35746b98d711ace21447bc8ccf1be649c49ff8bf1206e116c6828f611906488400587b921e24fac8bc94051b863e04739830322f93de674c8d232246390c72c8d211db61d6472388d71ef1392e7258e0b199e4b7c6aa8d5d1aa6359c84688511906488400587b921e24faca028f81172e0044587508d9a0a4e6c81b845b1d163a3c3358ef1237e35546b98d711ace42344288e991a46424c8918e431cb24fcc6908edb0eb2391c46b8f789c9735e484653eb9a0a3d849ff8cc31ce645f42018b0ea1e34c6c87850979dd2446c5e193ff17e2412c81b845b1d1634149cd93990b5a43f45878d4516ea425c79b93c927d6392c2d68d0527364e6484b8f3727924ffc5878bc317e243d46ae92df1c1635e49e58e90a1eb412c736903708b63a2c9f58e470b5a34149cd9399212e3cdc9e493ff1d1e3cec7b0911b221a2f0c5f890f5278216246b98d6726c239ac3ac88d7036244cc769891720d943d696f8e0b161e34147b093ff1af243d464f93cb1ce543d66828e9e9c97348c6b892df1c1635dc6bc8e4b211a132484180ad21ea43e46a88fcf1fe21c447fd508397862fc41a18fa2a0db36147ef53eb8b5a34149cd9399212e3cdc9e493ff21d23a4284bd04b1cda40cc587903708b63a2c682939b21fa3d8488d910d2732506c84b93eb209639b481b845b1d1641b4841906d000e3a046928d051ec2446c886941b209640dc22d8e8b1cda3a3c79d8bc325be4a0c723855126da35bc8179360a7d7328c9f58d05209640dc22d8e8b1cda3a3c79d8f61223644340038d3b20961f1c7698b0f206e116c7458f5521fa4ee48eb84c52472348c9e790d29a77391c2a8936d1aa24d846d88e81205d4fae9f58d051ec2446c886941b0aa24fec79f86231d3d4fae72384c52472348c9e78fc90c463a7a92ece6d206e116c7459083a78e4ecc841506d9a4a34148258b0f1cda40cc84b8f6122364434a0d903708b63a2c74292831c8e15449fd8fc69d0b506c81b845b1d1637e49d98e851f8d34965e1904b1aba48e49e38d249dd334147b0911b221a412c81b845b1d164e6c9cc85ad1c063ba49bd86a31e6e36f48368df9278e4ecc91c908121fa39b46918e470aa249747e3506d8b5a34149cd93991dd21a8c79b937b1c063d8488d910d20da378c94190c71e1640049a6506d9dd24dec5e192df0b5a34149cd93990d463cdc7018f6122364434825903708b63a2c83690852146420c7365081a09648e46de903708b63a2c85193bb1f8e15447238edb161e335c9b08c2d11a2320c72991d71da6002c853534da69a4202785cde317864b7c6ae904b279e4eec7858b0ea18f4dec5e192df1aba423a941cde317864b7c6ae904b206e116c74590fd1eaa2c3c9dc84c523ae348c78593cf25063b749dd5083a6da391a842d21526f62f0c96f8d5d1b7a412c9dd8fc70aa242047858b0ea147001c77c8c7d10a23c1a836cd5d1c0640dc22d8e8b1a0a35bc7a68e471db639b49b0908f24663a7a7a6cdbd1c0640dc22d8e8b1d1e4ffc82c85511f8e001c740908f1e76))) (q (ReplayFast.packedGroup 6 0x3c3c50990cb25ce406273fc589190e33046678e7f0b12321c712931f188643b273fc69d1cba1f241f68e6506b243b47c18cdf186239fa9e3cd2527a637e4682939b272e4fcc88d8eaf209640dc22d8e8b278e4e4c81b845b1d163a3c3358ef11916369c6d48d231d32390c58791231db638546908e4715a647e46e488d106b2475c7128cb0a72743f47368e751a46391c8918dad272634829e3cd0527364e6488d8eaf24ca34949e98df9272e4fcc660903708b63a2c7948e4715a649a48fc83591df24f1a658c1cd265134969ff8d2517ea3a429e2c8671df94f5672f91649a4b34949ff8b0f1fde3a429c9cb0f27f23304682939b2732499455b8d230d3a4e4a692cd0527364e5c825903708b63a2c7478f6102e21fbc692910d27aa4f1465890fd1e764d846d18dad1cd6363c69153c59a0a4e6c9cb87ef1ec2349488693d5161a4fcc6da911b1d5e412c81b845b1d164e946b88e911d3e37249e28d7b281637c44c9940d24ae39d47218edb2066391c7c08dc50152427a92bcd0527364e648918ec51a4246bc78e9278a81b341488d8eaf209640dc22d8e8b21fa3d547368e751b7640cc7238d51188e4fe480b4cb1a06e116c7458e8f0cd63bc46588da71b52363c67750178692387a9d2cd0522363abc825903708b63a2c7478f292066391c9d293b119be43f479d8f551cea4d846a890cb202e475a9d2cd0522363abc9fc8cc1209640dc22d8e8b1d1e19ac7788e79224a4e9470a8f551c92448ca068e98a74b341488d8eaf27f23ca48198cc1209640dc22d8e8b27fe4e94682911b1d5e4fe4660903708b63a2c747866b1de2322c8428d2122463a647298c611d3d4e9687e92691cea4e92865d3ff20962c3c5ba903708b63a2c87e8e751782284c8658eaa9aa3341488d8eaf206e116c9d293fea10b341488d8eaf27f23ca48198cc1273640dc22d8e8b1d1e19ac778939927fe503474c93fd24f2002c72f91f9274b138c04491d71dea4e9491e540d99164da47698e6500160d64a06913e9a1b390c61693611cea34329eacd7327aa3a42794cd0522363abc660904b1db639b464593b11e513496682911b1d5e3304825939b273249946928edb1cda322c8428f291a4a4214682939b19ae4e6488d8eaf24ca412c6a89257278a425a794cc2d1d3e24841608f28a10b3b6c721904b1cda369c6d48d231aa24d82692c7ef02e234149cd939727e6412c81b845b1d163a3c8198e471a4a42146a88d8f19623cec81a93609a4b341488d8eaf27364e5c9f9903708b63a2c7238ad327f24e649328cc11a4a49a48fc83591df24f1a842cd0522363abc56993f927364e649328cc1209640dc22d8e8b210a3574682939b273249946609397206e116c7458e8f0cd63bc48fc8da71b5218fc74c940522463e04690831b1afa502a842d0fd1a461a749c953c79a0a4e6c9cc885124f149a6682911b1d5e412c81b845b1d1643f46918c8724d13496682911b1d5e4fe49cd939924ca1fbc6609397209640dc22d8e8b1ae235447488e9f1b924f146bd940b1be244e400593c921fa39d46409123061e4fd29e4cd0527364e644289278a2732b4c72f8ea7175e32ec7e9511b9a0a4e6c9cc93ff0b5a2fc488d8a7922724e5c9e48d05273644e49cb8459223629e45e193ff17e2412c81b845b1d163d846de8d25278e38247d186991066380c88690851c8e41642a88fc7214635447a650a3a096428c9b650859a0a3d849ff939b22724e5c5f8911b14f24f1c7048699221a11645e18fa31c0620cc0d78de91a4a412c73690971aa242129e4cf372792442a9e3d1391a4a36f4682939b272e412c7b08df9278e4ecc70185b9221a497474293bb1db62c3c7368cd726c230b46418e531da6002c85388d123ad4ece9d993c71bf244e46928dbd1a0a4e6c9cb8459223629e45e193ff17e23d849028faf266a37a40d7910d24ba3a1476d8e691859497682590a324b944e688d8a7917864ffc5f88d0527363d849cc8f590b5a382c89c84c91b0242643c793c920d1426679b90992096506c8b891cb22e2506c682939b2732328c88d8a7917864ffc5f8904b206e116c74590331c8e15449fd92151bd22c4c77a87e11cde43340038f9b24b9485681b845b1d1645c472393fb0aa240cca0d8d0527364e64651911b14f22f0c9ff8bf12096485481b845b1d1645c472393fb0aa2506c682939b2732328c6098d0527364e6465189c10aa2506c87289dd1fc631648114c139e7e188c74f52159dea26943f08e6f219a001c92e8ef91bd9472e76d8e6d1b56472c5a28d33242a3544428936106c64b1290acdab2836485478551cb9db6390c66b90a723ae214491093c51a45426688686991e8e108c3f0906920c6395c748909d089a2f9c7518bb4a19b506c68290cd1e7d45c62d68d0527364e6470591391b024ffc2648bf12766292474891711f42426436991cb1a862c3a89cc5ad1a0a4e6c9cc8e0b1946446c53c8bc327fe2fc47b08f592272380c2118c13182e1e3c8868f371dd2380c81b845b1a0a37e49d991eb22e6412c9e39239000e497477c91309dd33ba44198e6f0fc23a440ee918f15e6155c7518bb49dd3446c53c8bc327fe2fc48258ee91cde37a40d789a520be4ffc5e1911b14f22fc47748e6f134a06bc6f4903708b647ac0b8904b1d16375c6a88d8f273a425c8198e471f02) (q (ReplayFast.packedGroup 6 0x40cc8b68d0522363abc825903708b63a2c747866b1de24f2474c8d2318362c3c9ff80110b5a34149cd93991e6e4fcc70584c92792446c75792651af22fdc651904b206e116c7458e8f0cd63bc47b08e991a46448c87e8e151a42322c4288f850016397c8658d0515823a7a865d0cb193e39cc9dc90271bf24fe48c48e4714ba501a865cd051d3d306e89190fd1f02385469082532772049477953d3a21a1cb458f906522024f4c6f48b6709054f4e8b68d0527364e642d68f3727e6328c88d8eaf209640dc22d8e8b1d1e19ac77893d3224639d474c90fd190e4ba460d93b11ca63b4c732800b06b244fc67b9026a7a74a045868d0522363abc70a93d3191a322c86591d6a7a7348470a916d25022c34682911b1d5e412c888903708b63a2c747866b1de239e489293d3276243f48658d23200e475c9748d2d1c6200541ad9328a7a7348470a85ad1a0a4e6c9cc8f3727fe4fcc705872d17ee35e458f906522da4a045868ca322363abc8259111206e116c7458e8f0cd63bc473c912527a61ca46d48b0f1a0a3d847c2800b1cbe3e847398cbf1e454f4e87e90cb1a46401c8eb92e9183634b49348e3118ee00541ad8c329f434ffc68284031d3e3e845608df9204d45b694081710b5a34149cd93991e6e45b474853b99a0a446c757903708b63a2c9dc53c99a0a4e6c9cc911b1d5e16b479b93f31946412c60d93c915823a7a9e4cd0522363abc9748c8727364e64932904b206e116c7458e531da6399400583592792409c7aa93b8983740dc22d8e8b1d1e36b46d38c1aa7732b4c4338e472772475a974cd05277d4a069ff85ad1a0a4e6c9cc8f3727e6382c651911b1d5e412c81b845b1d163a3c3358ef11ec24a04886926525d24f4c8a893d327fe16b4682939b27323cdc9f98e0b161e421c88d8eaf1ec24a048869265194640dc22d8e8b01da3fbc9ff85ad1a0a4e6c9cc8f3727e6382c587908722363abc7b09281221a4994651903708b63a2c84490331f02391c9fc8ad308aa4f8c74f5089a7a634149cd939922363abc7b093ff0b5a3cdc9f98e0b25024434932904b1cda369c9df8f0a9fdf348c7218edb2066391c7c08ad308aa4fe46828e9f15820d2481389c51b923fba8a8cd2126c2448c79d8e991a0a3a7c1608e189fdf3adc7e953d38b5a34149cd93991e6e4ffc9f98e0b17ee2c3c9e98fef1d21421e843908922a14ba658793ff0b5a34149cd93991e6e4fcc7058bf725d24f4c7f78e90a5d334147b093ff0b5a4e6c9cc8f3727e6382c940910d161e446c757904b206e116c74592e91a86398c8198f8104a649fc6828f6127fe16b49cd93991e6e4fcc7059281221a2c3c9748d43206e116c73190331f02094c88d8eaf190e27d46d68d2527ba43a473983bf1a5a1f2476990751c42245c0928eb8a4ff348c87e87291b524f245a28d332589398e6e88d0527364e6488d8eaf24ca412c76d8e6d185a36a49df8d0ca5d334147b093ff0b5a4e6c9cc8f3727e6382c940910d210e4224587911b1d5e40dc22d8dc916ce4cbc69293dd21d21cac73992e91b524f244288b451a66398c955927ea5d3341488d8eaf197e4e6c9cc9265209640dc22d8e8b21fa3d5469191d71b5a0efc43392689cc734149cd939924ca3b6c78583bf18593496682939b2732446c7578f6127fe16b479b93f31c164a048869265161e2fdc651904b206e116c74591ed1a4a40dc22d91ed1ba234149cd939922363abc932904b1cc63b6c7368da9185a0efc6864d259d3e39cc7f78df91a4a34149cd939924ca40dc22d8e8b1b524f244288f0b168a40cc7238d3325d1349687e8e6d1a46391c56993e29cc73a2c8198e471f022b4c731528197ee4a0282bcde9090545b69e98d71174a16b4682939b27324fcc7058d7927fe2fdc6bb91111b1e2c3c5b28b671f4245b482b4e199b4e44c470c91e4a7e734149cd903708b63a2c9cb93f31a4a4f4c9ae8e471a0a3a7c69293d326ba40cc9e38b0d1bf2446c7578cc1209640dc22d8e8b27363d849cc8d51206e116c69293d31a0a3d8474f93c7161a37e488d8eaf19824e6c7458e8f0cd63bc49cc93b125ce341488d8eaf2762322c6928df91b4e31846e48c9ca5cf3a6458791231c2a372497391d711a234846d493fd210a49e4886800b11ae44e26a8d0fd1eaa39d46918c870b12248472e8e6518c20d64932910d1aa2135c7c952e79916138c8fc83591c4a03a49944c61998231829aed04b1db639b49ae8f289cff02c47da53c79a4a4f4c6fc8d0527364e5c9f9911b1d5e333c825903708b63a2c7b093ff21124f1c8868a1f1cfe3ca48198e4725ce341488d8eaf2762322c81b845b1a4a4f4c73f8f2920663d849e3910d211237e466093ff161e48447c08dc51d3e135c812863f015245e2973d0fd1eaa2c3c73a8d232422448c6438e53263616247c08e65122e3a7c1a490ed23ae4b9c6f8878b01623dac9788d209c83135c7204e7f9a0a3d849e3910d211234949e98df922363abc660903708b64ffc6cb8e7f19164ec46d38d231c862c3c76d921120663e0474f84d7204a18fc05491789cff34149cd93971ec24f1c8868a1f211234949e98df927e6446c757904b206e116c74593ff21fa3d547368b0f1cea348c8198e472422448c6d68f811a4202c497391d709c639fa973d04b206e116c74590fd1cea44449ff8f59237e) (ReplayFast.packedGroup 6 0x120c9b19338a72f4e5c93451f99a0a446c75792691cbe3cdc68893a127364e6481391f905ba328a934cd0522363abc79b8d1127364e6400587c724d236ac93c93b11bda328a934d23927a63cdc825903708b63a2c7478f3b1cda2c3c9b08db1277a1ccc2628e46a4734f4c682911b1d5e3cdc9d0904b273640dc22d8e8b1d1e19ac7788e79224a4e6491c9269274a38547aa8e492246322c74c8f4b00161ca493c53a59e6e412c91c8d0522363abc688903708b63a2c9d28b951a0a446c757939b27324e5c0058f28972b43f45ca8d2318c23a7a9d2cf37209648e4682939b2732328c9d293ff0b5a34149cd93991c162fdc9408de927a63cdc825903708b63a2c7478f611be23604682939b273230f46514d819e7639b458793612066391c5ba85e306c605848868f810e5a36046a18f1514ba1b4c72b910126b54e969de87c71da630f45ca52699a0a446c7578f3727424e6c9cc92691da6397c5ca91f9187a328a934cf371a0a446c7578d1127424e6c9cc800b24d2328c9d28d0527364e64005926919463cdc825923927a6446c7578d11274240dc22d8e8b1d1e19ac7788c8b227e49e467b8ec5204e3a641ac8e651ca54e965ca8e6506b24e927a5ced31ca54e9616e9026a4d33cdc82592391a0a446c7578d1127424e6c9cc8cc124d23ca69d89278a72f341488d8eaf19163cdc6608d112742397c81284d71d3d46fe65c8fc8972b3cdc82592391a0a446c75793a1206e116c74590fd172a348a61ecd0522363abc6458f37209648e468893a105ba37b4790859f00162d1463490d71d3e45b49c48b17187a19f2940cde91e6e412c91c93d31a0a446c7578d11273640dc22d8e8b1d1e19ac7788f612732138c56991d7221a32049408d0522363abc6408de31e6e412c91c93d31a224e84888903708b63a2c747939b1eb246fc9cb8cc11b7a3ca49d29033161a3d2c787832d1a1a3cec9bd93f31f8e397c00390251df2465a686cf37209648e49e98d0522363abc68893a126c23434399936d1f8d4a066518cd32502341488d8eaf1e6e34448259102a5034ef43998d2126c2448c79d8e991bda4c6c005537ba06e116c9ff8df10c963b442a68f80a7a7341488d8eaf1e6e34449d0904b206e116c7458e8f27a63cec9bd92811a7e2adc5874d3fa47230b47298c611d3d4dee82593d3161e341481b845b1d163d5488d8eaf191a23448eb52818b5a34149cd93991c16328c82593d3161e34f49ff8b75206e116c7458e8f1e764a04819911b1d5e3cdc68893a11ec24dec8b68d3f1d4a2adc5874ea5985a394c76987c71e7e3f246f88d5f1b8236fc7c08e9f1ce613245a48eff15821b4c81391011bd24a1a69fd04b161e3cdc55b9238a6f7412c5878f3726f62adc91c537b86b2399482593d3161e341481b845b1d163a3c79d911b1d5e3cdc9d08e53156e30b29e9cd0522363abc79b8d1127364e646d593d31e6e36ac682911b1d5e322c68893a100162d1472f8e8d26f633046de90251f9232e474f537b9e6e36ac5a28e8d277a37c40058e5f07ba341488d8eaf250240cc68893a11c02412c888903708b63d849cd939927fe16b4651937b1c162fdc8b68fc91abe37046df8f811d3e39cc2648d3f15822d248138eff1bd213bc52e8ea52186395c452859f1f963e348fa8df51f7d4f4e93c93b11bda328a9d8cf371b56341488d8eaf1a224e846668dbd1d3e4ec46828e9f1e6e446c7578cc1191634449d08cb9204a18fc62c9242a7633f243e385eb1cbe443a8b6cd051e6e188c74f53bd9a0a446c7578f371a224e849cd93bd27314a06682939b1db63cdc8258e6d1b56446c7578c8b161e335c9d09399156e234461691d71ca63b4c00580e924f14ef67e38f3f1b7a4ef29f9cf371b56341488d8eaf191634449d0939b2732002c3e3913f1f8e3cfc6de8cf319453cde682911b1d5e412c9cd8f6127324ffc2d68f3727e6328c7058bf71af22c3c940851922da4ec4940883b0fde2c3c6a285ad1a0a4e6c9cc8f3727e6382c6bc93ff17ee35dc88893d31ae634f460d872d163e02c483390631f6a433c6ad91f50dca3f0260dcb0f27a603b49408d0522363abc2d6939b27323cdc9f98e0b161e14649e98c1b1ec244349fc8d3d1d12234461c916d0ad64ffc5ba8d7917ee328c81b845b1d16391c802864f219649942648eff0da6440440953b19db639b464593b1185a4ba46d38e531a1a3c2c732910d06b21cb458f93c920ca37a47d08e90a19740dc22d8e8b1d1e19ac77885890ce25022744cd0522363abc2d6939b27323cdc9f98e0b161e4a0428c93d31836328c18d84891b92499261ccd0522363abc2d6939b27323cdc9f98e0b161e4a0428c93d318364fe46518c39063612246e49264987334149cd939922363abc2d68f3727e6382c58792810a324f4c60d8ca327fe03b46e49265099216b4682939b27323cdc58793d31a7a4fcc70593ff16ea35e45fb8eff0da6440424153f9a0662c3c81b845b1d1634147b093ff1bbe178c00884031c8e3e0473993f908aa32fc6e38c38a4cb40dc22d8e8b1c8e4fe4682939b273249948198f8108aa3a7c5608349204e3a247e94c1ba06e116c7458d051ec237a49e4910d15a603b472353c99af24ffc5fb91110e5a2c7c058906323ea3ea29e9d3ff161e2dd42d68d0527364e6479b93f31c1635e45fb8f6127a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f8416291651b2236f46df904122aa050c04787771eed45963e393bd260a49348198be117b6314c22d8e9105e62ff45fc8fc71f924ffc6f888af2082455466191651be602a47dc8f80a60b2c3c6a290ff249a2f6c629845b1d164c149d293631c8e448c6908c3d146244729decdb31b564ef493c8d8b260a320c94087c91da6002c3e39221227e315481d800b277a2f846de8ded208140ee7e4903b0b06500293ccc0b24f22c3c87f93e721fe2f6c629845b1d163a3c3358cf521fe302c73c91251a4e2adc5874d279c9237246dd8c4701d2491a67accf51cb14f9e73a9123156e348293cce991e3e43fc6058e992246348470a8d23161e2f6c629845b1d163a3c335927917b63a443a48bff17f617746b28f5b115238d293cce591b9223448eb8b95988e03a4923503181d240c267acb0f181639e455b91b71ac638d2940cdab260a320c729531398fa4c4a61ecbdb1d2235d46b592a0a50b2f6c74882f317fa2fe494250ffa49a40cc5ed8c5308b63a2c74882f317fa2fe487f8df10e6605847238f811e060f8c58750ffa1fe2f6c629845b1d164454926531d9b0a202c1ad8fd0a1ff2c3c6268db1249a302c5ed8c5308b63a2c6e490ff260a47749268b0f1b9236146d8903317b6314c22d8ed3263a245c7c08fd1272e30f287fd0ff25022c3c6e48b751b0a36c45ed8e910fe633d49269281161e37245ba8db117b6314c22d8e8b1d2213ac5ca9279274a47e47238bf110661cac2f191d7188e0d6c9228df3090533d67e88dd315660d6c99891d714263fb471a50ff9e3e3a649b184c50e52391c8d793a5172b06949268b0f1b9236146d98db120662f6c629845b172a0e9487281a5156643fa5cad331272e3e045ca8cf5193e0e9487281a51c4241d448b90d91b824f9c7f58db90a4e349a67ad17719ea4552940cb0f1c2a448c73a8c0b1cf23acc6d88bdb18a6116c7458e8f0cd63a4456c8d452502374c3948f5526c635d498292a11ac239646c08e15224639d45ed8c5308b63a2c747866b25021ca47aa8d451d2235d49508d611cb24d8c9828ab32662374c6058e791d6636146d98db1249a40cc56c8bff1b924e5c7c08dc11c6a461467d80071c0631226c0ce23213633ec7698e651c06360261ecab3194d36063e38c48a50338548918d851b62302c9408e15224636c46eb93bb26c54a0674c93051b923f4448b8ed323b93ca63ac91fca77738548918e75181639e47598bdb18a6116c7458e8f0cd638d46b18f711cb14d8e6058bdb18a6116c7458e751d324d8c87e50ff9b622f8487f93ba972b37041d290e5034a2f847e38feb276a0cec69c8f4b99be4bd29f3cdc1074a43940d28be1274a3f1c7f593b51a72337466f93e725ea149c8aa53a58f221a9c8aa53b1859e40c29b1cba517b63a446ba8d692541358e6b18bdb1d221d245ff8bfb145222a47224c4997c23f1c79f8dbd0286410a98eced30f8e1f249828d8b1b622f846e08d871f8e3fac9da8d391b6a337ca00833b25e92dce5b98889263943fe6d88be11dc2301c6018d9b1b7a36fc7e88e0b22aa0e9470790e51ebf188c18e8f3ea7773f1c9da82971a714c165108b2522a94e5e5ed8e9105e62ff45fc80110a9a40b2926ce351db64aec9268e6d161e35145ed8e911aea4a846b593611ac239ac6b48c2d13ea4e5c7218e7518f64adc7698e31122e00549828df106c61ccc0b0933127762f6c629845b1d220bcc3f98bfd17f22dd47af8f031d563e0487f83111d86475c24f8feca7774aec5ed8c5308b63a2c87f91d70e56445a982c7591b0a3f7a926d24d277a2c3c6a293972609493676d8e431cea448c95d8b0f1a42493476d8e431cea448c6908b0f25ae2adc616524d91a2475a7b8c759054a3dc492653bd97c23b846038c030de21a0490051fb8eb227d40d891fb23394c1676d8e431cea4ff49848edb25762c3c8eb930519060d7c61653059db64aec7218e751b0a4ff473d800b168a3b4c6998dc91b764c12984c80b1c9f36146238c891cf6002c5a28f431a664c24727539797b63a446ae8dab254235d473652798b7e12c48aa51f997b6340483f8c9f1ce548e66828ad91ed9412e77391f6a7a702cc0ce9200a7ff36940a18fc8a6cf4d9c39981611921328e2cf8c7d227945b64968f82a4d33ce479d4d11994a4e866298f6798323a7a81bd03718a62f6c94593771ece3b9c9cc91a923ed4eae89184c12755468674c8cfd23413cde35387911ece3a7a88dcef11a0a05d473a8e991b1e39629a2cd0515b24d12767cd6104523b3a8c1cda918fa36146278db31b161a744fa92b325821f241f68ed32306002c83d8e7b2616336c6284d059a0a4e6c9cc911b1d5e3cdc9d08d1124d2397c8b68ca319824ffc9e98d0522363abc825903708b63a2c7aa9239191a36ea9ffd02509ae3a7a8b6cd0522363abc8b693ff15823a7a9ffd04b27a62c3c73692692472341488d8eaf1e6e4e8481b845b1d163a7c5bd84c51c8d4f4e91c93d31a0a446c7578f371a224e849cd903708b63d849cc93ff0b5a36ac8fc8de924f2341488d8eaf206e116c745939b27324e5c651916d1d3e2b049de92691a0a446c7578f3727422dea9dece472472131458752799db62c3c721936116ea39d49fe9279168a3a349de9397277637c4624873302c2328c705910d22da2fdc3968fc91b7e39cc2628ec31f02) (ReplayFast.packedGroup 6 0x4c5c6c28f350e5236a46478be11dc243fc7868bdb1d220bcc5fe8bf91e06264c8168df1194e37cc8d79245034a0e946368c711c4e4b048b28f33280216546285317a62e2c3c1af872b1b923cd45ed8c5308b63a2c7c0934b1db6391c63e91b8a6972c3c1af8d851e6a1ca46d48be11dc243fc7868bdb1d221d245ff8bfb1c8630b473a91fb1d5639ac8fe8d671c6a373c9a55317a0663b0c76d8c2d190647ec98b931b1cd6376c48b8d671eb6373c68151b99b0a3cd43948da9191e2f846058f17122e06941d292c123724c6c7138d391d322e4466d80a9280231c48ba4f35961e2d945f08ee117b6314c22d8e8b1d1e3cd479d90ff1e1a49346b38e6b1ae64d8487e8d711a4635747aa8e75161e39b481993631d221fcc75589f50eb206c49598d851da6245c6818dd306b62acc8eb933116e24a145ed8c5308b63a2c7478f351e762f8477090ff1e1a49346b9936121fa35746c28d671cd61d646b88d2313ea06c49b192b31da6245c6818ab326623d541ad91d71fbe2c3c73690331d220bcc9088f8113a21cac72352859c463fb43958a991c8e4d7c77a524d97b6314c22d8e8b1e6a43f45878e8f1e7639b492692851ba22f8477090ff1e1a2fec5ed8e9107de2fe49268df91f6e3f3c4858ca718a6116c7458f3521fa39d48918b0f1cda40cc9b18b671daa2f8477090ff1e1a2fec5ed8e9107de2fe47db8df11e6a314c22d8e8b21fa2c3c262872b17113b567238ed517b6314c22d8e9105e637cc0928ebd1f013b569fa835f1da94a169b080ed1c8e4f9c55b8d229dab348c9f3c1bf00724552926cbdb18a6116c7458f3521fa3d545878e8f1e7639b49b1924d26c24f9c7238ed51e6a39b45ed8c5308b63a2c9f38e471d1e3cec926936117c23b8487e8e75161e3a44755903321fe3c341f786cf17f62ff45fc8df11f6e4a147c0825303424cc47b584ff006e37ba76acdc9098a1cac69191d71b5a34b476a931ca7cf2f6c629845b1d163a3c79a8f3b249a4d849f391f9161e351474892a11cda40cc1798bfd17f22ec46f889d11f022d9c7814bb197b6314c22d8e8b1e6a3d545d890fd1cea3aac81d8f35031e2f6c629845b1d1643f46c28f5526c64c340c78be11b5a4da498d8e65122e4c846208fdea61b348c6dd835b265200546998eb7261a46ba81dcbdb1d221fcc6f484e315a6475c9988e3511123fb2926cbdb18a6116c7458f3521fa2c3c73680ed1c8e49346eb93e723f22f6c629845b1d16301c6018be11dc23cd487e8e751eaa2c3c7488eab1d1e3cec9b190ff1e1a0fbc1378bfb17f2378c81d8fb71f6a33d470188d121ee475c50184e31ffe49e409483591f8239942ee93271cd533d66fc81bca49b2adc69153e797b6314c22d8e8b17c23b8479a90fd161e3a447478f3b1cda43fc78683ef17f62fe49f38bdb18a6116c7458be11dc23cd487e8b0f1cda43fc7868e9107de2fec5fc924d1f6e37c467a8bdb18a6116c7458be11dc23cd487e90ff1e1a2fec74883ef17f249347db8fcf1216329c5598df11eaa3a3c79d936302ea38d4948818f1b5a4e5c9b452919a46363c6dd8e6b1b464a4267ace47098a1cac5c453e7a6c23d2c7238ab71a4640ec7db83bd1f6940ee5f08ee121fe3c340588ca717b6314c22d8e8b1e6a43f473a8f55161e162446891d72756311c9a74f4b97c23b8487f8f0d17b63a441f78bfb17f212245538fb69713348c6d68b88a72f3b548d7524d9b0a3cd4736903317b6314c22d8e8b17c23b8487e936321fe3c3474883ef17f62fe406a83bd154e348c7da8e4713ea36b46f8931b122e46bc7ef8ab315ce4cc43c58f6aa4f33e0c8138cbf24f13cd679a8b0ea4f3135c8aa4f359aea2f8477090ff1e1a35b45ed8e911a8a2d949504c3d85820efc8aa5363a6c62c3c5f08ee121fe3c346b68d7517b63a446a28b6525414d8e5ed8c5308b63a2c87e8f5526c631fc6dd536398f6348a8b2c7291cf54e964fa892122652e765ce9148a60b36c40b08fc6a1ff2c3c5b290fea77b135c8124b9d973a45125c4cbdb18a6116c7458f5523ae4c745c48916a1ff313458790ff277a4c146d793a4a60b4ef49828b0f1a8a2f6c629845b1d1645949b18c3d1eaa3cd493c5363a2ca4ef498290ff1a42448c8ee93629e6b2c3c7298c85250323448eb5165a2ca380c9de90ff181639e45ed8c5308b63a2c7478e9115b23b4c94093311e6a2f6c629845b249a40cc9de91651da64a0499893971f0236246e087c70f924c146d98b0f1d162f8407692791c8e362c3259401276a3fac820833b1e953cd69b091b71e764edc71a5279a77a43fc9d28b0ea72f2c3c9cb8bdb18a6116c7459114a01b4edc8db528197c20c7414b9040a2cb4ef49828db3161e43fc926903317b6314c22d8e9105e62ff45fc9165274a362c94090ff161e4ef49d29305249a40cc5ed8c5308b63a2c5f08ee1180e300c6e08dbd1b7e3e0470591551c1e24848068623161e49345ed8c5308b63a2c7698e650f8e3cfc6f892851c8e0d2493c500da01a3cd47235281a3ba1f2476994010f8e36247e38f8123be37c4781527983aa40fa9d2cd4517b6314c22d8e8b26c6448c6908c3d21fa2adc691500da77a4c1458790ff201945969de930522ca3b4c58790ff17b6314c22d8e8b1c6a426c9b191231e3e348491c90fd156e348a806cc0b098a03b4395900ca2cb)) (q (ReplayFast.packedGroup 6 0x33346698e129e0b34144b68f04a2ff391c76d5155a2aa48e46b58d7522fe45ac79e8d5b045246329e9d3d327314e2e9c59398a71b4e349cc4f09a2aa3c2488984eb271d3c2639d8f090b5a4704765512da2aa44b2967d2cf2731473e8aa91cea5ab4e646ae92d4a4934e64059819d24914c1e9839398a4c349849cc4e55a732455472a4efba732455477d519fa2aa467a8f7d1ef27312dfe8aa8b7f229d48de8aa9236a40f481c9cc524ba2aa492a911d1552445486690c9398995f32bc9cc521ba4364e6290bd217273148c68aa92309c2745547094eef9dde4e62705ce0b273143ee8aa90fa97bb45545ee4c0da2aa303282ed15520b932568aa8c94980f45548c65181a2aa460282dd15520b5469e8d3939899ff455467f4f359cb2348a93cc68118fa44fa605cd9f26254fde6be93f6a62f35b45e59148a3d31b848f489071f8547c66bc91f0a20f259c21380e122b2441c8a953d5a7aa40929dacded1b562d1474693b499ab383473c8eb2a6ef455401781b9181946a69cc91a926ee3b9c8fb5281961e448c70a92811a4140e66c58c8320713b8674a8ffd26f1427671a8d0509d62dd46a28b5d209e120c40982310c9e3d4c7518417213a05cc802539ba2aa2fd468e8b791c252f6e8aa911298db31ec9935399a2aa1e8c9cc4eed9dda45568aa8c6d1cea2f6c629845b1d163a3c335939b1cb23b840058b0f168a34cc72f8e431db633548aa9317181639e48928dc9156e1314723927923ae39246c2930298db448c6368b0f156e34825f0c18f26054e6e71a8b0f19aa45549cd8be11e6a301c8fc924f262e37745ed8c5308b63a2c6058e791ac62adc7598e4f18623aac8db8e751b5242f2727d1b71b92393c8eb4ee199aa39d45ed8c5308b63a2c747866b17c23b8479a92c91b3e396487f8f0d22aa35c49cd8c0723f2493c6458e910e922ffc5fd913d1bb639145148e3499ab2c3c8aa8ab719a94b268aa939b17c23cd460391f9249e322c73d8cd5156e2c3a8aad39b17c23cd460391f9249e322c98b8ee121fe3c345ed8c5308b63a2c747866b181639e4748826f22aa39d474c8da72592301c8fc8c3d1e6a369c6458ed31ca54b2600590311cf6475c6e9885119aa3acc58793311ae634f40588fc10bba4b2472c5155989a4e6c5f08f35180e47e49278c8b262e2f6c629845b1d163a3c3358e910e922ffc5fd91231e3e38548eb80e922aa31b46908e7f161e448c6368d2101da4c5c70a91d71e6a2f6c629845b1d16397c93c8e471db64b5c6164e7f801640c4910913d1b3e348c6ed8e590bba3d6a636cf35262e448c70a91d701d24e6c5f08c0723f2493c6d49308a2ab3cd498b91231c2a475c074939b17c2301c8fc924f1dc243fc7868d5d1ae64c246905279a7362f8479a8c0723f2493c64584e324f220fc4969154980f37246038c6d188e3cd46448e7f194e4f9c6014c0798da311c73f8ca7180e3cd464493e717c22d341038e271cf636548ba830f194634e2601c8ab2021301e79a8be11dc2301c601848b240131b673f8ca727ce31b498b8f3517c23b8487f8f0d181639e48928bdb1d220fbc5fd8bf923ae385458791231d3235c455b80d51c923edc6d48df127754f9e4288f3498db2f8477093171e6a468c73a8e431db6320c6d38e7f194e43fc7868bdb18a6116c7458c6d00164f9c73f8ca726d23cd464192b6a7cf4f9c6b98f4b2636391a636cf351906369c5f08ee1180e300c9108f3324031654900536987da3b4c0058f351906369c5f092211e66165485a4e7f97c23b8487f8c0b240e39fc9b48c6d21fe2f84770920726d22ff479a8f0d17b6314c22d8e8b1d2225b41798f03191249146918e43161e202c76d90331c6a44545e18bf124223eb47c08aa72372391a636cd2122463a649f3d317181639e48928e4923ae4b5c79a52459e6a4c5c9228f0312063cd487f8be11dc2481c73f8cd51e1a2f6c629845b1d163a3c3358e9107de2fec5fc8e431db64f9c7da8d6723363962922ce7523472e0c8d14f03a1fe2f84770920726d239fc66a93171e6a3c345ed8c5308b63a2c747866b18163a441f78bfb17f2475c70a92bb22463b6c73a8e9927ce3ed46838d67154e39647238aed23354f9e79a8c83206636a45f08ee121fe3c345ed8c5308b63a2c37789931c8e4f9c7c0536997c23b8487f8f0d17b63a441f78bfb17f235c406a8fce97fb4c5c5ed8c5308b63a2c34c8bfd1e6a43fc5f08ee1240e39fc34c85a926d236a463e870d1bd233546fb8dfd17b6314c22d8e8b1e8a445c77a838d018e404c1038e2721ce3ccc73d8fab19be34c25fed1d72576445476d536997b6314c22d8e8b26c2445476d4cd5a62e3cd46058e79224a335472480e923ad39fe5f08ee121fe3c345ed8e9107de2fec5fc8d731cfd33563948f34a7cf4f9c5768cd526d14b2679a939b17c2493c989531797b62c3c98b92c918a6116c7459115161e302c5fe8f3511a24c5c5ed8e79236e21449988dd316e23a443f98a131fda38d25fecb0f262e4b245b88f35180e300c5f08ee1181639e45ed8c5308b63a2c74887f311a21cac1af8d21236e391c8918e991b4e320c98d93e70016394c9108f330f924f4c69c91f90b2a4cc444487811fda38d2964c8d125914c5e5878f3517c23b8487f8f0d17b63a443a48bff17f636a43948d851b922d945b3872b06be) (q (ReplayFast.packedGroup 6 0x26d46bd91d51f463eb47f8910b0686383c7058d77245e413c5cc8b69220d338e6678cd31dda2de44da8d7b2512100c587525f999e334c7768ad9253e3bda7d2cd1108b63a2c6678cd31dda2b646418c8721fa4b849678ef69c7f31ec88c8d1108b63a2c7218edb1c8e4c9e6d681b1264e38fc7fb53f79ace212c9fb4edd95da36b46638cc50e66265c7f58edd19392ee6740933b8e5246ba7f4c53716f134de6678cd31a6e368c5de91191a22116c7458e431db6391c6638cc50e663fa46d1800721723fda7f4cd0b1fd6380c6fc8bff21fa4cec7f44d37a3de2de469b8fe89bc34a7c9b54d37999e334c776933f161d4cee6638cc51fd6342c05c92e117e24cea7f4cd1108b63a2c72191151db52ffe5de8ccf19a63bb456c81751ad245140688f52a677333c6698eed12da331c6628e011a163fac7018763242e37e4750933b25c1446688c8bff1a22116c74591151db62c3c2628c2ca2331a746e491191fd2323c63d8dad1b16332c66291350f92361483d5119999e334c7768ad922322ffc7118ef71a22116c7458d371bc20acc6d68ff69a6f39ac88a8eda9e5336147944de1858a3b4c95c4fe997fe344422d8e8b222a39b27fbcccb198e1d647fb511999a6333c6638cc51c064464970921b25e63a848f783631b62342c3e38ed32572446497092cf198a333c66992f323de36c47018cc724363a841b18d0b000e3be47f48c7d1bc14b3e6698ccf12564b3a88ccbff1a22116c7459115223137865ff8e231bc6344422d8e8b1cf64c4c8bf93fc9fd3344422d8e8b21fa2c3c2628d22a233380c6698ccf198e331476d8b0f098a30b46d692b91da644645ff8fe91a22116c7a28f811bc2344422d8fe917fe3d147c08cd3199e0d8c8f78d371b0a2ee26f0cde11bf23e926f0ce031f4a3b6c5878cd3199e331c6628d37098a47bc6168db11a163b748ee51198f8e3a8485e91ef04423f227d2cd851db62c3c7018cd3199e331c6628bb923de36c468587c71da64ae42628c2c97732c3c6a183e3199e334c77683ef05e635f48fd850f28163bfc7078c171c153fa65ff8d1108b63a2c6698ccf1fd247bc69b8bb9217a3a8412991151f492ee66678cd31fd247bc5dc8df10dde3a847d28bff1a22116c7459114a5e7334c66786a30f1e47e269bc8bd16f13e9676d8b0f1b0e2fec6d684c518592ee66678cd31fd247bc6c38bff1a22116c7458eed07de3b647f8911523f5400e5f9916e9db335ec5bc51fb9db6390c73a8d5d1ada359c6b88e6d1cd630b49fe91faa17b334c66790bca357344422d8e8b1d1e19ac6658cc71cb2396c8d54fe9998a36c40b08cc71bc6361c7f48d0b199e334c9c58feb1bf22ffc71180b925c239545fd8ea09fd333146648ca10f8e17ac86c8e211b723fa25ffcccf19a62ffc7508ed923de36c48018d1108b63a2c6638cc5161e3a3c3358ef117723e946678cd31db247bc5dc8b0f2006378c688845b1bf213146918e431db634dc8194fa5898a3e946918e991c0632bc90d8e4321fa4b8476d8c8b27fa39ec8198b451f023a340b08d0a9f4b333c6698ed923de2ee45878fa5098a348c7218edb206637246f88ccf19a62ffc7508ed923de36c48018de31a22116c6628cc919423e049798d87122e44640d24fa5999e334c5ff8ea11db247bc5dc8b0f0bc636c4801849f1dda29640878d1108b63e946e484c51bc2348c7218edb20663e046c3816124be331c6648ae71fb6338c7ef525f9ed62de45fa916f1afe382c70781211f863ef46e98df324bd34de7c08d871b62331c6628cc9194205847f587c70bd6446686c8e211b723fa276ccccf19a63bb49458b7897732ffc7508bb91bf2333c669822125c24e2c72a8e34a4bf361c92f8ed897732ffc7508bb913ea36b4801849f1ba2333c6698eed14b2344422d8cc7198a327476987c71fd63f246f8807302c2380c88c8f8120663b6c7218e751a6e3a44970839d1cda3aac27f83111f8534de5878d1108b63e048198edb1c8639d48918cd70bc6127c6678cd31dda29640878fa50e5609fc5bc91d71a6e2fd48b783331afe382c70781211f7a37cc9f74bb9893e333c6698eed12da2ee464392e117e2486c7488faca0072ffc7508b790c16333c6698eed05e64ce45874c6b9da631aa86eced31c0631ae3e38fc897ff2c3c6c28bfea457331c662922a97ff333c6698eed0e5637242628bff1a22116c7458e8f0cd62b646358ab31b922ffc6f18ccb198e33146528ca11b623f4448b81a5074a43748728feb1a1602e48018d8b1b6641ea635cc6b1b52368c6d68d2321fa396494f8ef71c6931ae7788ab3199633147e88917034a3d0c6358db320f531ae6c58c6b18e23a6460193ac97f7049476c85311d0240ba5ffcccf19a63bb41b191ef25162de2915cf070ec648ac5a24e9182922de2901cccf19a63bb44b68bf1179a480c7d68c21259f08748fc529f999e334c8f7929f259d3c360a390ff8d7e4e9a964d1231c2a348446891d6a17b287c58f91f8a2ff3a3c3358ef11cea446c74c8e43081245fa727ccc3061e45e28e3cca10016358c6cb88511946410466191c6a63731f46d3931b1ac7002c4289224a3f3383c705514f88b63a2c87e4f759eea4ca28c6d18d090547065f889a50905444e6828ad9192a33fc9b88e0ea31b193c40953d99d2a46a49ec8bda9ab732346e693f49e7b) (ReplayFast.packedGroup 6 0x334c7768ad902ea38d45de8b791ea64cfc06891151bc239b27b9cc2d1e762ee46714ed99c024a7c6678cd31dda2b6476c4ce39c024a7c6678cd31dda2b6471a8ed9977e2e747554fdb9b524cea74dcbb927fa4eb49708c8b1f6e37c46678cd31dda0fbc6888cc719920e945038e271d363e147018fcf0e223dac57388bb1fb53ede5dc8d1108b63a2c747866b199e334c77683ef198e3edc75090bd1db2338c7f88d5d1ace35c47b990e3161e4464688845b1d16333c6698eed05e63fdc8198e4713a23e0490891149fef27d476d8e6d1cd63fdc0d893d105893dce6168d231e7639649fe8759075e3dca871d0e317724464688845b1d1647ec87193ad25c2344422d8e8b1d1e063c8018c87264e39ac99d8f3aa0072ee4688845b1d163a3c3358c2d1a463cec72c93fd0eb23e228fdce471db639b47358c2d27fa1d644fa8f88a1c72ee49d692e12232344422d8e8b1d1e19ac48b83a51da6438c7138ff71db63cec7238c8b27fa381c9ba8e5b1a453fde7358c2d03623fda8f6ced3257d3ede5bc8d7b19c63edc8f693ad25c22ee45878d1108b63a2c6678cd31dda063c6c291fb2066400c9d692e11f6e2b4c6bd91ed161e344422d8e8b1d1e333c6698eed07de0bcc56c8d4323a6080c7118eff22de32046f98c1d1de6382c707937128163cec6b38d7117e5400e7c09003223a4cfc88a511d9a22116c745911d1b5a2fea8fdd1ed1f6e36146bd8e01199e334c77683ef02ea3b6c8fd8e7d1c863fc43ac8c3f253e39ac7368e351dae3fe469150039b52322c9fe8afb1f0a3c749554ce39c02333c6698eed07de35b494f8ff097e739ac9938c2c9f6f35ec8f68e0117724464688845b1d16333c6698eed07de3b0c7238edb1f6e4464688845b1d16391c6bd91ed15ce361473e4fb79ed63edc5878d7b199e334c77687251c1e382c5f98b6722dd3ede6838fb7253e35746b38e6d1cd64ff47b84e7d9c024eb49708bb9199e334c77683ef23f63fc4701929f1cda36a464593fd1cfa3e128f6cb0f2232344422d8e8b199e334c77688d723da1a3c1cf8ec31c8e35f47b58ce30e4a2de470782032006382a671cedb1c024eb49708ccf19a63bb41f78d071f6e380c94f8d5d1ace35c48fd8e6d1cd630b428a8c8b1f0a06c40058ed322694eb65878ccf19a63bb4688845b275a47bc6718c99199e334c9d691ef1c8a2ee48918e15161e37449c58eed1e6a388c77d91d718fe41ac6678cd31dda25b48858bed16f141ae7078e0b245e37cc9fa4c999d4232645bc4ce3999e334c9d691ef25e62ee48918e15161e3744688845b1d163a3c7768ad9189a3c7c6c28ce323ae202c1ad906b1c6a2ee462691231c2a338c8eb835b10163c7c6678cd3275a47bc9798dfd2232344422d8e8b1dda2b646528ca1178638ec63f88ab24ce4ccc5a6801520e234cc75b90d11b6e4c747c490091aba36a46208b9d1fb247fa835cea11e6a388c63f926727ea4edc00a8df31a6648bc98e93031c1636a47078f3b0dc211648358e6a9e6b333c6698eed16f2100c8ea51ff9c8e39b2671cccf19a64eb48f792f31c8a2c3c688845b1d163a3c3358eed12da4e2c5e7835f1a36388c77d8ce31d422acc8ff8da923063dc479a51ff9a22116c745911523fd4ec66d493b09a372f3c5f88d1aa75b4eb45ff8db11c8a2ee48918e15199e334c9c5921b275a2ffc6e48bb9156636c46c291231c2a3f4448b8f4324ce36ea90dcea1243634dc7118efb1a6a475a9d6cbff1b62332c66293ad1d4230f46c58db31b0a2acc83d89f5034a46ba61ecd1108b630b476d903317fe4eb47508c3d1b6239146678cd31dda36145fd8f8123a62de261ecd1108b63a2c61e91191a22116c7458c7b1dba445a61ecc2d222a3b6a9d6ce451772448c70a91191a22116c7458ccf19a64e2c9d68ccf19a6486c7228eed12da2fc434c8fad178638d29d6ce231df6475c63f93ad1dba445a9d6cd1108b63a2c61691151db534d698e8d3524cd2ffe72291191a22116c7458ccf19a63bb44b6873306c6391c7508edb24362ffc61693ad179e30f43c09156a75b4464688845b1d161ccc1b18ea1222e2ee48918e1523ae3214722869924064eb25ffcccf19a6486c5dc8edb1c8a3bb40ba8cc71a6e388c6c78bff1cd639b41d7875927fa3dca722cb0f2232333c6698eed05e6344422d8b79136a47bc7228df10e6605841b18ec31d423e0499c8c3c9c8b333c6698b79136a47bc7228db11fd237e45dc91231c2a2c3c688845b1d163bb456c87f31996331c6628feb000e17ac7408c4d1e3e36cc6c292c5205e4c7483d8dd327fa3a848eb8d8b0f022dc46918f9f21fa2e8c71c4c3da232344422d8e8b0e66445a722cbc31c694eb65dc91191a22116c7458edd1c8e468c7364bb9977238d29f7c9b516f134de5e48bf1199e334c776896d0d323fa47d64e3f86962de25dcd1191a22116c7458e751c863b6c7238e8f0cd6334c6678cc51772362c6d68aed1c7e39647d28edd23de497c87e8c8f19c64b843088c9d0f923614a004bb9a232344422d8e8b1cea390c76d8e471d1e19ac7788cd3199e331c6628e991b922ee41d78d369773446c6fc920b23de36c43998feb000e3a04688845b1d163a3c3358e59199e334c7768ad9177243f494d902f1d41338e6b38ce327de2fb45bc53efa5e62f0c6678cd31dda0fbc4b68b791a8e)))) (q (q (ReplayFast.packedGroup 6 0x49d488a91ab195e3d5471a93071f6e344422d8e8b1d1e19ac7788e79224a4a7c58791ab1d4231ec7aa8e351156497c718801526a23b645b18d45177e35d46e48ccf19a63bb44b68ad9259e2fc48278343028a3ebc8a38de91ba6404a76cc86725c14d4600a88ab18f637248098c571f1d497e688845b1d163a3c3358cd3199e476471b91ef24be35746d093511db14a7e8eb8e4924723aca657ccaf1a42448c74c93071f6e344422d8e8b1d1e19ac7788e79224a39248eb8ea1199e334c7768b0f222a131472381091ad231fc71a8bbf1b922b648db8c4709822e744558f8f1c064a7c8bd8f430aa237cc612517b978a35d46b4917b16ce42745fb939a995f344422d8e8b1d1e19ac7789239161e2adc74c8eaaa4eb3edc76d927526c146ae7aa8e351f6e344422d8e8b1d1e19ac7788e79199e334c7768ad9235632bc8064f559c6a37249838fb71a22116c7458e8f199e334c776896d1e7643f47aa8e6d161e4d8473a91d7206644540768b67156e22ac63f8e471a463aac5c78c471cb61f241f68e3120e638ac8568015188a3e3c271846302124b8489b8ea123264e6272dcccf19a63bb48ec91ef1952184497091d516f13596688845b1d16359472d93ef1c8d4c567338c55262946ae6678cd31dda2b646579358a4eb3b6c7368e43247249d272dcda718fa344422d8e8b1d1e19ac6678cd3271635cc6b291ef1cb639648d5920d1e324b841ee8e911e5639547504b83a60e344422d8e8b1d1e19ac8918b831c2a348c8eb8e590ce22e529f7cda71a22116c7458e8f0cd639648d582b3058a4b6e76992daa60f4c1c7db93ef1a42448c688845b1d163a3c3358ef1161e31b46e4835f1d3236246c58c7b22be36cc8f653079f6e4fbc9b08d1108b63a2c747866b1de239e45878ccf19a63bb456c93071f6e4fbc69091231a22116c7458e8f0cd63bc45878da706be3a62983cf3b17960d7c9bf93070a0646da9f7c8d1161d31b67db8c6d20663b6c9b088d1161d31b66368b0ea5e7333c6698eed07de4bcc9f78d1898db344422d8f8118da38d2767cbcb1d9d31b6636835f1a22116c7458e8f0cd63bc47db88d11a42448c74c8dc91f6e34848918e751a22116c7458e8f0cd639647d28ccf19a63bb46648ef11cf22b648db8ca11e76369c688845b1d163a3c6648ccf19a63bb456c8ca11e76362c76d915f18b64452650cd6125fd316e6628db319961f2483d8c5b18aa3b4c0058ccf19a63bb41798ca11c0e39ec2d79079201e485c57d92111d41381e6d98cd3199e3b4c98a800b18aa381a636c35f1a22116c7458e8f0cd63bc47db88d11a42448c74c8e7519923b6c3958e471cf246dc0d88da11bb2344422d8e8b1d1e333c6698eed15b2332c6638cc518da0fb47698f190f8e3ddc8d58ddb1e762f2c2819307228e265c7018fc899933edc46893609f6f37246c28ccf19a63edc8f78cc91c8636c45dc91231c2a4eb49708db3257e31346d98ccf19a63edc8f792f906c63a8488c8d1108b63a2c3998e47199236c49d692e11dda2b646658cc5191a0d6c93387c1169a00541038c9b215241ec6998e2718ca340c9818e6b1b3a39b489d929b18754afe6dd8d231b16321c11092bf1da6476a6ced2171f094be66648ccf19a63edc8f78db11772448c70a8ccb198a4be40038e811b664c746ce8d8b1b7630b297ccccf19a63edc8f78db1275a4b846638cc51fd602e46854cc9999e334c7db91ef1b624eb497091191a22116c7458cc7198a33246508edb1c8e1ccc0c784291fd61f1c00385eb21b23a9c7408e211b0a3f7c7e88c411fb2316497c8db69f6f2ee488c8d1108b63a2c747866b199e334c77683ef1f6e38fc7b98d8517e636146d98fb71bf24eb49708d8b1b5a321c4fa91ed19392fce6168d231db640cc7238bf311ae274457f88cd27fa3a847c08f6b217a4fdc7cc4bf397723aac7b98fb71c7e4eb49708b0f2232344422d8e8b1d1e333c6698eed07de0bcc56c90331c8e235c4e88aff1d423e047b590bd24224fdc7118c81276e3cec5f94f739ee63edc5dc91231c2a4eb497091191a22116c7458ccf19a63bb43f98e351902482c6168edb19c6391c88a93fd031e3f6c71e8917074a3c7c7a18e2724ce3e148eb8afb029e2f045b98ea09ee73edc6fc93ad25c2362c6d68c8713ea32746698ccf1b66361498a4fb797724eb497091191a22116c6658cc51f6e37c47b98d8b1b5a321c4fa90e3191e4ff47ed8917034a0e94769907b1c4e4dd46c38f851d863e0457d89931d41438e8718f7313ea4eb49708c871b5a362c7db91191a22116c7458ccb198a40cc72393750f9241c434e8ecd1b0e36cc83d4ecd8c2237c4688845b19423e046db89931d9a2b4c75050e39f6e37c48718bb91c6a3b647364ce3a1c62ee4688845b1d163a3c6718f3a9ee73edc6f890e31c024464688845b1d16333c6698eed15b205d47b98e471db630b474d8bb92232344422d8e8b1f6e37c48718f731c8e3b6c6168b0f199e334c77681751b524ff47b88e6b1b1e388c99f8b789d3739b494f8bc51ea64dac0688e349bc34cfc5bc50e39aba35b46b38d7121c53dce7b9818f1f6e37c45878ccf19a63bb47ed8de11ae22de46bd933f1d363d126f0cfb71be2063c7ed8da91bba438c6168d671db640cc74d8d7b16f13dce688845b1d163a3c7b98e01161e344422d8e8b199e) (ReplayFast.packedGroup 6 0x399a9bbd1ef235224841608c870cd63bc473c8eb323ae0a2472e8e6506b22c3c5ae8b5f208e3d5c7558e751c862e0c79d8ac11c6a4ddc6b68ef7177e40948a48e5918ee374c6d08e66970733147558e751c863cec8898e34a72f27d46d6939722bd412e682904b23aa4e127d8d1ef0b164c5a796c5371d3146ee4da8c529a6f3c6c6294e97992a455679e8e0ea71f46ac9c74f45998a34747b087c71e8a34747b08df10fb60d8c8aa8e971db64d845878ab718593d167af8f451b5e33bc8204f459e8a2c3a7bbc8af1eed39de6828bed0f7a39da677cdbd052e3f1a7a2ccc50f8e3d7c7a2829720813d167a287c71ebe33bc69b845b1d16391c6628e8f0cd61f1c8208dbd1f8e03b4778937e9a6f46ac8fb8bd317b246cc74c8ef10cd633f45fa916996ea100c4094cef8f8e3d7c2628f391c8e19ac745845b23ee4e347788b85246639e455b91b69e8b3b6c6168cc50f8e3d7c55b904124664d8274bce97161e100c7a293151a423a3c72391230cd613147788e989d2f2c3c74b9315222947ae0768e489e8b100c07693151c8d45566d791e51cca0d6463d87db1a3a3d840058b0f1c6a45547a287bd04063a5c8f591b119dd3d166828b0f1b5e479471880151cca0d641b187db1be24c5488a91b11db63d5c7f4845b051222ac7a291171f0239c475788671d6936d66628daf1b163f2431188af1a7236d4a004cb9998a1f1c1b78cb91a7236f47e44cb9998a22bc65c826d227619f463491691a71455668291ab18d60d8c48687db147237c468e8f6116ea100c98a8e8f22aa40cc69b8e471d5e03b426b9361204e37a44338a0f0fda46ec7838f571e76116c7b58d75177e3bd4958872b068622dc8eb8f2d014a3ec28aacb7517ea2d741b18a391a8e46c476d8f5726c23fa422d80ed1a7a429c8f58e6d1b062efc8aa8e32a62b3aa46a193149fd34aec9b088d123ad34de68291ab2066391c7388d091f0233be7ab845aa62b485c7458ea908b6360c8fb8bd31dfd35961f78d04a43325b468252e194b2341290bc2f31a0931ae4368d04a35713ac68251ef95b23412750c7491a0948ae0ba8d04999709bc6824f558fe63412983ce491b7534166828e349f6f448c9d58e151866475a776cef91b5245929f4c69d27d134466d586811cf5334e34e8cd3198a369c6c587c91da6002c66392791a71334e6e4919c999f4e3462952799da6002c6d9868124f231549124cc78de244c293cced300161f246de9279054a5002662ccc5198e333c6698d111dda116c1378a591d163a3c3358ef11cf244947db93071eaa332c7008dab24563a848f78b0f23ae2d9470a8cd71c92448c81991ab18d603b473a8e99242e391c64192e1132e476c76987c71fd637c43b38f6b1d6604a490c89571c4635947e051efa3de332c6239314a3df3d546658e0123de485c9708e0324563a846e48fb71a22116c7458e8f0cd6311c0748cef235634dc7f48d211c46448c923911a99df31345878cef16ce2d8c7aa8ccb1c0247bc90b92e124563a847db8d1108b63a2c747866b1de2333c6698eed09d63a6461691231e3e3b6c69090331c8e2e0c0988f81238a37cc88a86991e612e0e9158ea11f6e448c6908129161e2d947aa8ccf19a63bb41378e87170547be8f78caf161e03b47aa8c89199636ac688845b1d16331c6628e7b00162d147698e8d1f92342c2aa8e471db6476493a51ef81d23d52657cf551912332c6d58fb71a22116c7458cc7198a2c3c9b08caf1db639ec0058b451da63a347e48d0b0aaa391c8ec8ceea4573d546658dab260e3edc688845b1d163a3c3358ef11cf244943b1922b1eaa332c3b18dab1b9231ac64481cd214e002c7a18c47180548ae5878e4926c232bc8eb8edb1912429c915800b0aa23b4c72391d919dd31ae8d58f55199636ac9838d1108b63a2c747866b1de2331c6628b0f23ae03b470a8cd72246391c74c8997190631ac8ed4ccb9996448c70a930723ae22ac6268d1108b63a2c747866b199e334c8f78de12356316c6918f5516f2367c72c8d9519962c3c8918e1524ea3b6c819930723ae32245b28b671b923bb41378ca51d3e3c7c07491290bba37cc6b98ea126663e0418d92a49ae735cc05881291f812de66678cd323de37846658b0f01da344422d8e8b2246385462d92751db6391c98391d716ca35cc8d58f551dda09bc5bc8ccb2246385498391d71156333c66991ef1bc22c3c0768d1108b63a2c62d92751db6391c8198f55191237240e681092652081c713929f25c24ccc9798f8096f33a840588b7925c2138c7178f1f170604a49a04e2f9eaa4c1c8918e1523ae32246e481571c5e386c9944b79961e2d9c6678cd323de3bb48ea8b78a53f2bec8534c5b9eaa4c1c8d18ccb999e334c8f78e751c863b6c8198f551bc246ac688845b1d163a3c3358ef11d32320c6d38d8b191e37246658cc5161e457c3e4907b1c6a44546c48c5b1f0137867db93611db64c1c688845b1d163a3c3358ef11cf2449472491d71a42448c5878f55222a378496b8e989bc3333c6698de11dd932be9838fb71a22116c7458e8f0cd63bc473c91251c92475c0748f549c3b321470e9336a3572adc58753159b5e362c6d98cd3199e4c548ec52759f6e4d8455b8c2c99df3edc688845b1d163a3c3358ef1098a03b46774f559f6e344422d8e8b1d1e19ac7788e351eaa)) (q (ReplayFast.packedGroup 6 0x319e73592a7156e4d82603d1ef245634146628f311cda2c3c76d8ff5115635146ba8c7f2362301c6338c69174e4d4c71a8bbf25364d1477b87891ba6380c94c8c2d1b1e4abc55b8dc916c637e49b09011209e00541038c151d1a3a0c8128eaf20fe384c79e910d222636c41b18ceea5334d146e9929926c248e468a8e431ce947866828d75179a47829a9ce351db63cc47368ff51c664d4a603ce6d180e38d49a28dd31e623b6c71a8e6d1b2e202c8f7922b1d4233146038e6d1e622c3c76d8d9d21ce443471a8ef71c0610d45df9013236237546e78e3b24ce30b400a8a291ea64abc7468d0f1bf23abc6ff852526c937569158cc51baa3cc47368b0f1db6367460390e7221a404c4558c7f236230dc64f8e7321ae4ae48f183ed19764b1a86bcc2d255e3fe47578cff06c63e2448b90d716c232ec33e4c379b3a439c8868f31161e39b476d8c07202630dc71d8c2c9b2f4d8491c8d151c8639d29b2ccff06c63cfa61bce6d23623404957d1ef1dee087449592ae9bab48ac8f78f311cda2c3c76d8d9d180e439c88691b123ee116c7458d751baa2c5c34e8c3f186e30b45e28ab71ea62d9c26293611bf22acc71a8ef724ce443463f93650f822d3400a8d331f12094c6cb8cc5245641c44558c7f1b9a3cbc88b8c911f2e2eec84e8df31a61365e6cb8c62a02748ac45588672026375434e8c37185a2f1455b8f5326c237e45598e3523de31fc77b89911c0649f2809d1ef198a48ac43388ab18fe38d49a28ef71ba6380c80987c1040e326c741867d09ae3cbc65f8f83256a37e46c78c2ca0273bf4809936105122adc61650e79c6a439c58b8ee6a1cf47bc9158c071cda3bdc70193451ba63cc476d90e720fe22ac9468cc51e6222ac7368c7f26de47bc7988dd31cda4dc49098daf188e399a9b7ce97181e00bc90991d90f920fb464d936f0cf94a366168d8f1bf2372494684d71dcd4a3663f867d19361f04124928d20213a5e6628e96a1cf47bc6628e351dee08744958e979d2e3d82957d22b1b1e14dc5ee905a980f38d476d8e6d1c664d4e8f78e6d177e450c6e98edb1cd63cc47218e751d563db49b092a79016499c6c292a700292fa6682922b17d22f949a9505da45634146a2905b20ba301c82992af1ea62f741188be9209d4abe5f28bdc9b3b3b6c7368f311c6a2efc7fa8e3325393fd66b58d6926c238ec616529da3de4a72736ccc524563cc463f8b0f1db639b44558e351fea311c96b80e9185a37248089247040e39ac7138ab71b1e4d846d493091b3a493c1a58d1c9feb3fd473652d190164b427facff51e622c3c4558edb18fe311c07492af00163d0c6e49010a55f4b5c61680e9188e22ac63f8ab71b924d848088da91a624c249578b4d002a081c24b8cdf20ee34cc8738c971f56058499d4ff59e622c3c4558edb18fe311c96b80e9202a30b45a68015040e41dc6998e2721ce2adc6e493611b5234c498492af26762a4c66f8c9702c23eaa798ce351e623b6c7fa8cd7185a36b495c89f5195e3b4c48b91771fea3b6c66b8c2d25723b4c48b8caf13ea36b499d51779cda4d1473587591b0a3f7a66bccd71b7532be6578f311db63fd434791771cd64d148c18e6c995f32bc8cd91ef1eaa485c6828cc51fea32bc0b087331c022c3c95c87c91be2335c8eb8bc11e622dc476d8dd123624d1473591771c66450c8a38d551aa6390c73a8eab1fda31645998b671d863b846629217233e0b1c7ab8eff26f13b868868ee11ec22dfc60b81af1c26490c83f519b99a639b2657ccd723ae2f047988edb195e33147fa92b91da6002c3e48e3113ea31ec6d68d8b191e1ca46c2916523364c2c66d9400995f39b47438e33933a38ca743d1ef2286451c6b69213221a0eec30691a6a2ef3fd495c8ed3122e27d46c293029e63331466b8edb1fea374c7988e6d191e31f46d4917719ae36ea8bbcc2d1b164ae44fa87c91da638c48cd800b22ee3614985916520f6336e66d90449e63475c2818eab1c8639d27facb0f1db63fa266ad21322194cb62a88c8115a64cb282bcdb11b5e39348db526b98d63a2c68b845b23ee2f545ec926aa427331467f8f609fe72e147595377998a46ac7ab8c87161e4e1416093771fe64ddc7ab8e0124264ddc5c191d7198a46ac9bb82c1270a3d5c6438b0f20ae4ddc67e8cc51c020b044908f57190e4e446e48bdb1e7a3974630924f19aa444c71a5057a35244b48ed8ed31cca415a909ce9519fa0b044908c9f190e40dc79c8dc91cba39941ac84d723893fce8d4912d23b63fcc7698e6520ae3a528e2ccc524622b4c8134ff3998a3d5c91882c1190e476c7698e650f8e0d6467e8c612082135c7af90250aa2324c79c505786b233f45ba8bf5080631848208bdb15821cb482b90269707485c66291a91d1e0b044908c9f190e2c3c1448e5d1cca33f490890371d523ce41a490eca6ef33148f782c112423d5c6438eab1cea390c3358ef11cf23acc8eb82891cba0fb47328f1926ee380c896924f17063cec6748ced19ce38d477b903f1cb231046d08ff2a6ef24841608c870cd63bc473c8eb323ae0a2472e8e6506b23b4c3e3800b07da3c647ab8eab1cea390c9bb8da720614dde79d93771c6a36bc8e28cc523de2efc7788e791d5639d46e984c1268a3a5472c919f115e451c9098f3f1f92376c8db803b1b223fd28e2c4d7251a) (q (ReplayFast.packedGroup 6 0x3b9c68b8bdf1c0a2c5c7a24ecb9de2456674c915918a531a67988cc519fa19ac7788e79224a44547118dfd18ea31dc6378c690d3a3b2c6f485a90f021c347b78ce11a2e162498f8d3712a20ab40a38f8f274e475c73290b71c2a4aec959919d1a26392479d92391d593b2e79892190d3a445467e8e23178637f463a8bbb1d96403c5ef8c52a01f48645878b710d3a33f43358ef11cf2388c5e18dfd1a8a31d46378bbb199e403c3e492b31e262f6c81083431e8d3b2e67091f71a6e2f6c2118f471f5a37ec3f08df918a63b9c68b8bdf1c0a3d16069900f2352188c460814a99c319ac7788e791c4646cc7f98e7523ae390c71d91bd18e64b5c79d4c73a3de3b6c9ac4f139e2646f263accc51e6231dc63a8c73177633346078cc119ba338471a8c5323923d9c7a28e95161e2c5c7658cc524323cc45878cc31e8a3a547b38e351982314c8e48bc318ee31bc5dd845924e616e46f486990b521e043868fa319fa44547b78d171bf226d433583490bb20ab48d48ef1274e39947129235266e5022765ce0f1d2e3b2c8d99169234239d467e91151c8619ac7788e791fe63aec7988de90b521e0470e8f6e9d773aec8f7866b162e31bc455828925aa4b845e98bd518ee31bc7698e310f8e00548088dd3241e3e9c6f892071b5e32d296ad15f233a4b5479d4ebba3ae49ac06982ad1e2646f46d692b923c61f243ac8d85280138768eb81bf1c39377e90c91ab1c6a1a649398e0f1d962f4c5ec8bb49e8b48646628d051e62314c6078ccd1982472471a8f45235226d45dd910b1c1e3b2c8ea8ddf1ece31bc58791692342470c10191151ede3aa422a81bf069216249f48ebb1fb13d166628f671982314c8e48f45180a2c3c65c8c1f1e86330c5bb900b06c61f6c8d88c931e7219ac7788e992591402e6628b0f1986307c7b38cb91c6a33048e48ccd1e8a32547078ce119ba33948058ef11d323d0c9648db12466504c81752c998ee31bc94084c11b92300a5bbccc5161e330c7b38cb9199a3d1464a8e0f1982472471a8ce119ba339463b8f370aa2445c8058ef11d32448c5bb8dd125912dde2a8937f1a4232d40038e81205d402e8f7900b18ea31cc6378bbb000e17ac8728ef913ba2ddc68f8dab262639ec62a9400a01732d46ae8dab1a3e24ac7284cc3998a341471a8cc118a647245e18d471776363c8ac8b6722de2dd45f44c1f998a3cc46828f670f8e48cc65c8f45180a330462991c919c2337463b8c6f183e330c5a6900b1b2a32d43ed91b118aa324c79c8e471b9219ac7548c031de2474c7969280a01733147988cc3169a307c3e38655135a0bf47b38cb9199a3d1464a8e0f1c6a33048e48bc319c233746728c7718de2eec80587db27063f9465a8b771bf2312c6d28dab1a3e308488d8de920463edc2248cac9987307c4d68ce119ca330c8389295198a3cc468291ef1ece1f1c9198cb91e8a30146608c53239238d46708cdd1b2a32d46b185510fb646c46498f391c8e19ac7548ef123a614dc6168e991e76448c7558f6d1a414a566dc900b0fb63f9a60fccc51ece1f1c9198655197233347a28c951c1e330462991c91c6a338466e8ce518ee2eec79b8551196a2ddc9718dab1c1a347c88b92811e5a446a88bc109202d402e6628f311a0a3d9c3e3923319722c3c7a28c051982314c8e48ce518ee46c46498f391c8e19ac7548ef123a614dc74c91231a4223449d5915c9973338466e8ce51982333463b8c6f142a36bc5108f4f0f920fb47698e651c62326c85686550f8e0fe465a8db50aa231547338c4d19a632e4156900a96ef48648f78459178604ec4958faf228e37a46e98fdca1df47bc65a92e31b5634bc68f892b1ded3d166628f671982314c8e48ce119ba31bc5dd8f571e8a2c3c8d0d1b322d248fc8d05169a3562f645e99168a3633cc4682911523623dba7a2ca151b5e28847a78ed30f8e3d142a88cb49ecf3d9c6294f65944248d46d787db1ec9456691f8b0e9b37245c3e38fd11b3632d25b5cb6b21de45625b5cb6b15d22dda8d8ce711d51363e29b8c529bb347bc71a8bbf26d605145878d051c6a2efc6ba8b752562314a6d0ccc5197e41f2822ccc505ba41127face8b1a2e116c3108e94a12b3414798910d1d2a4cc4909845b251642526edc289265148fe6828bed1c462f0c6a2853716ce45bc5b18be99aaa355c5f44c21a4323eb46108e6ea05b485c8d58d4316ea2d746c18b4917ea153499c8813205a463450c8ea3247e37aa603d2171aaa354c77f52999e7630b2633ccc50d4e1e446554b739eaa2dca819d0331e613b6e662919f11323aba736cdad13ea06943e48d03187e4672798ce351e6239b476d8c67185a4a648f78edb18ce30b46038ddb1e6239b47fa8bbf2286374c6d08c471ccd4a667358c472531319e8f78c071bb63cc47368b0f1db63fd45df91431ba6319c8f7922b23563a846eb8f311cda2c3c76d8ff5180e376c5df91451c06450c6e9929d112222ac63f8dd91452363c6fc8dc916c62d9c26291b124fa37a443384e3221a3a5422d8e8b222e4d6c74b8c1f22fe343c5cd8c4d1e3d46c68f7922b161e3b6c55b93611b92363c6fc91b11cda4abc6ec8c071bb63cc47fa8bbf2286374c94e9145115631fc757907f221a311c6628e0320221f0400a90a91d1a4a5479e8cf3005e4d9294accc51bba44ec88983632529) (ReplayFast.packedGroup 6 0x39dc58b8cc70c4607540058b7b21c249ac72353739d2a46d421185b91d2e47dc587878111a237f476d93611c06504c74a878126e637c49078dd318fa39ec0058ed323b62c3c6298bed23414cee5f8938f0806314a935c0d324d54dce63e8fc7276a17ac0f290b518ea344462c9240a36b314c5878b711d2a1e0493d8bc128262fb47d68be71f5e49cc7558e751c8635142da83431f3e413c2c58d771d2e47dc8da8cfd2342334c79d53b58de24ed2688c68126e63442796cf331a2242d2a09cb0f2352504c58791a906be3a546e68f2d1bd2247c5098a9919024cec5098513143e2c7c74b91f7170a33f496a533b9f6233f47b791150cd6402c68b8ef1028e0ab487f8e6527d230b474c8f3b25924a02796cb0f23523a545b8927b1e5a144c50f8b1f25aa3a5c8fb8b6723313cb65878b711d2a49ec8d48fb125aa3cb45878b711d2a49ec75591a906be3ec499d8e0d1d324b5446893611cf246dc7b389212812321c6968ed3122e0fb43e489f506924bd2796c72b1e71504e9978c5316ce4752964cb771dd93f966a18d7d1f714bd69c28e211d1e33f481684d724762fd420191691d5242cc6378bdb1b0e27446f98dc525ea3f7c2db8fe4a6772c3c4688fb126c22dc493d92d506be322c65c8e4d16ee2c3c46891b71d1e33f4908872b1d523ce44e8818f22ca3c7499d500b907e3d9a5bbd24f033a02cc9c58f56983f100c9444cb999163d9c49082c124561f247698e651d42002c1ac9131221d4d865b8927b1b9a4d846d38da9236e0d7c72653619d56383473c8eb3236e38766d68dbb1d314b5658788d10cd63bc496a8e1d1e764d846d6835f18594b563358ef11cf22c3c4688eab236e39d47218f3b19163c4c69693871d31387673c91251b9a369c6d48d211c92448c6dd8e989a5b27d46964ebb9b9236ec74c8d2d9a5a50261608f669e27322c3e48ed300164594750c19d016634e293dc889201d467634e8c7b1cba467489a92b91aba4d8493d8e8b08b64e8479c866b1e763bc497f8ea0a4f74d846ae8e8f0cd63cec97f91b71de239e2750ce79236d4e860df93a0a3d33fa48f48f3a9ecb37047b250c1a35240ce889802f1e7948ae1608de4a43308744958e96a3d347a490c91d6a3d3449472492391d65486646891b70a0633ea8f7d1bd1fe623448eb4ccb9d66475a990ce0d1dee34ba5b4cbed1c462f0c6a291d5136a2da47d18343209d3fb651781cd25014f0e1a593c322dd4c8e6bd89b50f1e3592798d3231e613d567aa8cc50b122c3c76989171cca36b471d8d85235e475c7ef8dd316e231047f68de9264135ce6658d729d9f47bc7674d1ba432346a98dccc5263546368d5918ca38346ac8e05113998a444a970d2e123d12e7e9708b9ea62f47bc98b4b9da3de2e72841d21921054c067aa9300a6d747bc9b5509da45642728f8d1f11a09442e90c910a9def47bc77b53dfa7be40ca7b5cf6b20654cbe66291c8a45f48bc6825371a3de4dc29dbd1ef276d4ac69588d04a25b33148964c27984e341290bd217265d4ce690b9338a423485c9085289a512341299fd33f1a09474e8e98d04a387470c682528ba51634128ead1d51a094cd690c93349ce339c4682531f998a4c7a7fcd22b1ff14d668f793589863331461890c09f9b3a847e6522da42e48b28e7ccc5239d4d3e662934ea2434484682524f998a493a7b1ccc51ec5481690c9204a53747bc94d50ed998a43b297fd1ef25fd4c3e7aa930ea47b3d5491e4ebfa3de3afa8cfccc5233d31ae635927aa4db49b46825287a3564a1a937d1ab24dd49ce90c9272a46f331491b524b998a492a911ccc52445487690e8d049ffb485c7fe5251a3de49428f3d1ef23cd33ee8f78cfaa01f3d547f6523ba4763412918ccc52461483e970920e9a273314709516fa2de34127bed2171ef93b0676090329f033e048194e51a3de39427bdd1ef1ef5445688a8f309edf3dbc7984cd9998a3362820ccc52081410e6629042a16b331485a4d39998a34e28d6ccc5235940f6662903c9e5f3314797507d998a41f286fccc521bd32ae6628caaa09b41346824ef59dea40ca723ce471e6132566628c94a36b46ac8da5199a3564662829d0531a0941868308d04a09f413c6824ff1998a33fa8efd1df1e612f468f78bd09e8f48647a34e05a4323812704d2191c113d4e9158f529a1346ac6844f15a42e3c52687cea11a1d3b469708ed0a29347bc8a45147a3de451a6b2cd651fe145168f79144a28747bc8a152bba3560a3a5dad1ab176942de8d5859099c346ac4094f5b9d423d6a683cd651a0d3f3e6b28fce9dff485c77f4fc3a5c23f0a7e0cccb1f813efe9708fbe9f7b4b847de4fb9a42e3ee26acd2171ab13ed66b28fb49f5f48647d74fada4323eb27d4d2e11f513e9e9708fa698df46ac2414fa3a4323e8a737d2191cdd3e7e7aa8f9e9f0f485c7478f391d523e1c6a183e317b6305c78a5159a47e314a765d21923de34147118bbf1aea351c7d181b7068645148278d5516d245ba7a2cf3115a6219c7b7872b23ad4f3631193cd1e9d31a667e866b18d23d1476591b29e8b33f43358c691e8a3bc470a915922453d1663a8d371e8a1e048eb8f311156445463b8c6f1bd216a43868f6f1a2e4cdc4a881471c4a4e9a7a2cf31243231d45ed84231a6e47dc88a8e23178637f45dd8f471f5a37ec3f08df918a6))))) (q (q (q (ReplayFast.packedGroup 6 0x373489193f51be63894455835b10163a3c7be90ab17ee116c6208e8f1c6a4894405835b18fe22ac6e88dcd22464fd47be90ab17ee116c5878b7524ce37cc7128f8925162fd42018e47231a138c7868ef49f132c3c998921124763e040548d131a3931069098ff1221a34745878b7517ea100c637918d1bd2127c77a8f0d1c8d32e68fb932f19723a525fbcb0f23523a548ee8f3b185a4cfc62950aba4ce1f048558c45040e3a0c00a8d331c56374463f8dcd22464fd46f98e2511560d6c40591b3024a0c3c4338bf70d7e43fc7b48c41008e3e225fbcbf708b63d5c69b923105ba409c815900b1926391a5fbcb0f16ea477c77a918d17ea2fdc6898d1c9efb2c3c5ba8df323663df495d8bc319aa4704782845b024a477a95dcb0f16ea37cc8d9907f1d5e47dc22d9153024a0c3c8ef8d1317ee46327becb0f16ea37cc6e691b31efa46cc66a845b17e22c3c5ba8df316ba4aec909922f198e3a5a95dd2bb1d460da42ab90f321f646cc66a845b17e22c3c092830f1f02477c6a192171dde331c60650fba21a1a64637840321f54aee5f88b752576338434c91df266644327bed07f1d5e47dc7f8845b22a637dc092830f1f02477c6898d431efa421c2b59005250d454e7578ff120fe44348a9921101523e02663d37122163cec06a8c2c99ab2f0c6f991f7235248bc5ed8e97061e1a8c22c93351d293c164d28f05240a0ef49038cd49cdf39cc64f8d00a67743f469153839db646c6886921920fd454e83f8eaf221a3fc491d8d12a44b3c7c8918d21244a348c87e92391c6948965879123156e348294ccd711ada4a628d5d1ab1c0a50245bb8f6717ab48d470c87c9232339941ac910e9c0b38145874f218df6307a702d1e31c0a3a64778866b19fa3c846d591a92516314a790cc531e42478c7028e991de233f43354f21a3562f7c81b904317ea2dd47b387bd16ee322c8b484d71926409479083590c7e27146678ef91d1a36f49208e7b1f8e37cc062919118dd4ce674a93391d51464624f8e949c0b131458751aba65e46ac7028dab2322314a702d1ab23ee3d5c9978e051c4632e474a922317aa21449124bd59c0a2c3c26291e317aa002c76987b923564cbc63e91532322314a5eace991de233f43354e05a65e46ac5878dcb16ea20cc8fb85e31c1146465f68bdf23ee372c8d490371c462f0c65c910b23223a5c1d68e04a7171654245938aa35746ac5ea8ff31cf23bc467e866a97ab2f548eb872b161d454e7b192fca3574cbc6848b0e97ab32246e6932f1bc62f548d58b0e97ab388c5ea8f5723ee454c6d5924b19723a540e68f07168a3a346298c19236241d66e087db1969394e74c866b1de132e66e585a9234a2fb462951a5978649cc7d690a788463a5a8a9ce231786372c8d48c5317da46442d492071f5946467ab8c9523ee388c5e18dcb1a8e470c5f68e7122163a5c707878f245e3e8c1a1902117324644206915297ab2f548d48b0f2386314a5ead1e317aa002c7698cfd0cd63bc458791d9098a3a625ead12f1b562f4c5ea8c891b9a39ec8538dd3234a3a5453e85a91f7d44be378868127153b168e98ea8a3574cbc6e5883316ea178c68491f71c132fc471a8bc31c123eb49adce9723564d6a75dc2cf1b5246a49259308a0973d5c927904b265d478e58791b31eae448c8f191a91d7634846d48ec5249e4cbc8e18c529d7703b45874ec5961e03b48918e15161e348476293090e56475a8f1d1b31eae492c6d591231c2a2c3c39580ed23ae348416793089b97052462950579a86415a7cfcdbb098a2adc7248f39224a19ac7788e78a0af132478a504389623d9a677ced30f8e399467790431ebe3d9a964cb0f1b5636bc6d892c911a20d7c82b52c99c1a4b2489188d11a41415e6ae92ff1b4a415c9bf93451a5d415e33a90569e27205c4498ccea5930d7c74c4e1d970a38728eed1b31d5638767ab919f276d504e9b091b5265e504c74a8b0f222a33f43358ef11c3a37a448f8a991ede345c79b8147055a43fc73291dd25920d7c74c91b31eae467c9db8eaaa593504c9b08e951c3a247c7b78f37222a2a6468b82ad236a4cbc6f4814721fe39948ee8cfd0cd63bc46408b0f06be234474c8c2d22463cec9648d209c3b4d8467e866b1de239e48da932f19023a545878b711b9a49ec4688eab1d6646dc73a8e1d1c863c4c73a8ef1222a2c3c5b88bc12536162c72c8f9f06be0ebc3ac872b1b96231474c91e31ede051c68b4f139e763c4c75d53619d2a2c3c5b88bc114264d842c58b671f3e28748a3919f1eae2f4c5ec8bb4a6c32c3c74a8a1311a22dc493d91b5265e504c9b0912f1972394c5bb8c81161e3bb41ac8c531ece2fd4201916909ae12c463790250e5a31d45ed4e53a36e0d7c726512f961e3a5450988d126c22dc493d8eab1cea46d49978c812826383487e8e79236e44bc58794091ca61f2476990751c421f1c6298bf5080640b48b48f6718de3aa47ab8df31b8205848969382a25f0d7c74c5367800e08dc6df85bf197e4d9c89753739b82058465a8f66a36b2c3c74a8dfd236a3b6c21185b91d2e4dcc3c08b7124f63aac73a8e431e7647dc99d8cfca6e73a545878bc10f022dc46a293731bf2314c5f68e6f0686413c5b38d5722dd4dce74a91b5084616e474b91f7161e1e044688dfd1db64d84a0993731abe36f46298f672716) (ReplayFast.packedGroup 6 0x4894745845b1ece314c8d991f7188e3aac9a78dd30982316474a8e1f1c4642bc6f4846309c6345c83f87e117da2f0c9398f46a15f4894745845b18a63d9c8578c471d564d3c6e98c5909823a5470f8e23178e2c5c63f8b0f224634843389337263e2adc6168cfd1e753d1e7a38e969c3f448c8578d210ce20d248d98e8b08b647dc5878b7508064b8490986a72672387c70190ff1fa603ec75390e51e7e188c66c8c7516d9387e58791b31d16116c8fb9123215e3484970921326721a9c5fa840320c23c046ef901709c641fa87fcde909c647f483f506197ea35fc3969060a5c34e440588e97143e4b829a7ceab22464894745845b18a63d9c8578d210ce20d248d991f71eae2c3c9a7840321fe4d3c62392251d16116c7b3834918a646cc8fb8b0f0d4e4ce470f8b0f244a3a2c22d8c53269e4ce47b386a70806311c8d991f7161e2dd488b90171d2a37a48fe4e1fa0fe138c70f50ffa426475483f84e3191a4cdc4558b170f8243fc6e790b0a6733a2c22d8df10aa2192c99c534f988e19c49128e8b08b64d3c7558b0f2246314c7b390af1a4246cc8fb8f571c4622ac63f8bc720221f0410392a31d06373c87f92131e2241fc91f8c2d19fa3cea788c6a709c644b426b9026a1ff311c63f9011040e3a0c69e8e8b08b635cc74a93331d52080c8ea907f2016135c8e250af8ce237348d98e8b08b647dc8918dd106b642bc1ad8dd10ce237341a491b31d16116c8fb8b0f22462dd42018bf5115631fc93393f5002a38946f98d331fa2484c8ea907f09c643fc8c68d16a15f388c4558c7f24ce4fd495387c1002a081c6f990af254634cc7418ae71fa2484c78884e327113c4683f8bed245e26d478853898692402c26b9389204e339c8ad500f961e2dc46f48e35201e3aaa7e8cd851b621ccc7e85337988e4cda788d10b1d2d42ee8d992251d16116c8fb8c9f1dcd48968918e15244a42ec63d91151e22391c2c48f551a424acc8eb88ab18d64b6401c8ca91da63cbc8918e1523ae46cc8fb845b1ba64eac8868eab188e316462a8f8f1bd2118c77a830d1b8e3e040988fbe9e5f311c80852d9a44a42ec88a8f111c8e448c70a8e351eaa348495991d718d622ac5878d3d0b122dd463d91b323ee116c7478e7308062fd496c8dd3275644348168eab1f0248e46238c5918aa3cec7c78de908c631bc77a872d061a03747978df9053a06fc9448d5f21be4c42797cca907da3b4c3e38f2f2546373c6b9904d152223c44548145234e39ac9368daf1b824f7c7e052d9988e40427dfc54d1f7d371e6e38a69262131ae2c4869d18f64c7a994cd7b183d3d5671a91231c2a3d5488691d91c76475a788d1231c2a2c3c0768d211e2238ec8eb4f118e562c3a85dd0bb244a448c70a8b0f18f61a7478891d727560a2499491231c2a3c4471d91d6a65334847988109263e4ca2788cb0f22464acc6908f550e56391a7aad2b91da6245c4fa8dad11ae3d542be8f109eab4ae471a91231c2a3d5478f52b391a22c3a85dd2252246385485d8e35222a31ec34e92b30b1247648eb8c6b188e37a498f933698d7448c70a90bb1c6a44548ec91d7244a4acc2c48b0f16ea1a7463d8c47263e4cdc271907f16ce47f65f88e3524e631bc3968e96a3b32c3c5ba8a1323b14ace587911516ea38d48918e151c8e3cc424f8d211c76475c8ecd27b1d553c168229024a177489474790bb1e76313478291d91c8e2c3c8918e1523ae2dc478f8e9508b638d488a8c7b0d3a2f0494092b31b0a3d5457f87331ed6484c9ad8f2923fa39ac6e788a91ace212c7ad8d0f1a9608c4611d2b126614d6e6e9803b247a4d7c77a51d9a246385478291d70e562c3a782cf1f161e448c71d8d211e6222ac34e8c47190a0a2474a845b161e4c7c7c790111c6a44546f4846309c6374c77a907f01ba2f0c9028f0523b20fb49ad8c2325b231aa611cc231a094d6e9988b7508064d6a8afcbc31e0942ee9128c4d2246385478f90bb22be2c3c89192ff16e62c3c84a933b1c454bfe4688d20a2bf475c71d8bc71c6942ee8918e15217638ec8eb8c7b1b5a27d48af91231c2a3c7c587872b1c8e3d5471a50bb9c6a2f1e8918d21189a48e478f533b977e2674395933b1d0d2dce2818eaaa12b37c45878e9508b642547c0801120ae448c70a8eab1c76475c5e5872b1c8e3a5c399851d1d0d42564e88161212940ce8199212a40f1a649038bf11f594cee3998e46a44b31349124d139b8236f47c091df250e344a83bce591a454896747866b224638545878f1f244a41dc8eb933b1c6a44540a7872b16e6391c5e3818f224638548eb814f16e62c3c3958b711ba219ac8d98ab311ae42ec79d850325fe3b3c1af930119f648f46aa8d5d1aa64a646918b671bd2380c8d78e59122e3a043ac83af258615947ee8df3024a3ff476050bba24638546dd8c2c978f504c886845b178e063c71a8b0f16e2140c767835f260248f46918de9035e3bd472c907f055a051c35f8759075e42ec9d34bc79e7636ec616533b97962f1c99d4c2f8a064c5c7bd8c9b805e3a5a854c7590e663f7a83bd115244a499c00a8e8d1a662d3483b87c12152326c6178f4306b64a9c8b18dd118fe373489193f51156202c6c28db31efa36c4681931d187e05841b18c97199a36f466f913b1b1a41ec8d68c650cfa32cc8df4f7d9c6a48949338dd118fe)) (q (ReplayFast.packedGroup 6 0x122c6514dcd915648946448dcd224637446d49309188e499c9fa92d1169a337c6768d38a50348948d98f5722464a046908beb1d7632246e693fd1b524c249fa8df319be48bc5ed4beba44a31f48918e1523ae2fac9129123250234845878dc927fa2d9c8d991f71eae488c7c28b451a663f6c1b1934f24252faea098e34a5032c3c8d991f71eae4894940924b17d6484a940d1231c2a38d4940941323ae3a548d991f7161e31a45ba869916ce47f2634cc47244a03a44558c7d1c6a478c6478f6f18d219c48088b4d040e389c89e90310b5e33425f5cb67269d4a066e8928117d6489471a8fed23663d5c9118c7d192a3c1c8fb4beba44a3fb46238dc927893c1e1038e2719463c1c6298e0f242647545f58be7221542ee0c792252446235c7c28f1d1fb52f1e6f48df318dd4d3e8ea8c52a44b489471a50a78b72429a912cb0f16ce4894745845b1ece2c3c8d992251d16116c8fb934f178e42ec7108f391e7636e46168fe9190a372476392131b5e4ccc74a91231a4223449d58a21124239743e48e3119de00546f887db1bb6300c754870718ee3dbc82b93d89b73448c9a78d21156e2c3a763d1b3244a3a2c22d91f7269e2f1c85d8e211e723cec9998e95224634847ab8b0f16ce234455b8fe9275630b46428c531ece475483f923110ce0b046ed8ec71e2938869a78b0f224603b46905333a666448c587934f1a4242ec0768f6ea6674d3c5e391231a4242ec58780ed1e723cec99991b3244a3a2c22d91f722464d3c6908eab02524b849098e15217637dca0991d71eae37246298c851d16116c60c8921144239743e48ed320e238845ef8daf188e2c3c8168db91cce3aa462c8c551b823f9c4d682fd1b824fb2999cab718594d3e85d91b3244a3a2c22d91f71eae2c3c9a793331e724e9474a8ee718a648dc405835b23ba2c3c2018b7523663a2c22d91f71bf24ca490984b120fe1a6470451dd9c6a477499f92131b62361c5fa86990a6e46926c3d07f225a40b47548d871b820584a0a9304a3bb477479d8e3b185948de9128e8b08b64e948918e1523ae504c71a53c5915631fc808527397e21a6493953a5a69e46cc9128e8b08b647dc58793a5278a36c4909932918a54f169d292251d16116c8d98f5723ee4d3c8918e15278a475c91b8b0f1dce314c201928923a635ec6bf8ea924262f6c83a8c7525514e968d992251d16116c8fb93a52426448c70a93c523ae42ec9998f39270e366c6ae8dad1795366e71a91231c2a4f148eb91b3244a3a2c22d91f7274a484c7738c9f1b3641fc7ab934f246e42ec9998f3919023aac6178db31b0a2acc6c592b91e524e5c3e48c6104a63ecca004bcb985a3cec5e58b73262e3dec64d53a5a24638549e28dbb244a3a2c22d83631bf246cc8fb934f224638549e291d71b363b9c91983a518a62fd46d88cef274a380485d93331e7219ac5878b751a8a2d7474990f7185a348c79d8d7517962dcc8b593451cb2361455987591fc1366e6fc92251d16116c8d991f71b1e46ec9098ee71b620d8c9128e8b08b633bc8918e15278a475c9a781af179e46cc8fb90bb26663ce46cd93a5185a486479d4d9b9d16116c5f88b0f16ea46cc7ab8c951a8a3ebc71a84591c1e0d0c81052379c0648dc918921320fe46ec68d53c5a69e46cc9128e8b08b647dc9e2907f18a62fc4260880b1b9a2c3c5ba8dd1236647dc7ab91231832100c8ea92131b620d8c91b8d9b1e863bf46f48c6f1be631fc9fa4efd98fe3bf29e2d34f23664894745845b23ee3d5c5878c8d2462219c9e282071d064dcc60c8f211e294dce9128e8b18a6116a790c4031bf212c49448d7b24253c5626b9026a6674d3c9128e8b08b6448c70a933323ae314c58785e316ea46cc745845b23ee3c54745845b17be40dc8d98f571832324c58785e31ba2448c8968f21208632346d893730f8e397c9de4f219d52350c6c18f211dfe37cc6ad4f15a0fe20cc6e58e08a6671cac587534fa176448c70a8b0f1ede4d3c39591d6a69f42ec7b79225269e37349d58c7f1156202c6e891b31d16116c8fb8b0f2246499c9fa9333002a37cc1878ea91a662f6c6a183e31e2a37c4287931d1b62484a9a7d22521763dbc9a78cfd1c463a2c22d8b0f1d2a313478f8e1d1e761314616534fa24638549a78e3b23ad4d3e3958b0e985f2f048d992251d16116c8fb9387253230bc61650bba44a3a2c22d91231c2a42ec9a791d7201e388ca099281031e235c5598b61244a42ec9a791231c2a475c8079281122e3b4c95c8cfd25912d868d78dad19fa4b268918e15269e475c9128e8b08b642ec8d991f7201e388c94092c924264e1c6168f6706922c5ca09818f11ae2d8478f8bc1253230be6178f3a96c315f44e3849916c2498a964ce8b08b6403c7119413259215447b386a70692063c857500f9d16116c8079123161e3a2c22d8c5311a234848d991f71ece3d1c90987331b621a9c0c78349215d403ea098e34a15f48cc1d2843f01f642bc7ec900f259636da919d0e51ebe48cc66c4f479e8e448c58788d11a423a2c22d90ff1d1a3adc0c78349236647dc58788d71c3e484c35392331ebe3c6a87fd4131c693d1e4e28b0f080646cc745845b23ee3d5c6bd91d5183e41fc6fc8f4709ae47127a3ce8b08b6504c71a50af8d4e1ccc7e94e1f880635ec8ea8c1f20fe37e45698fd2a69f) (q (ReplayFast.packedGroup 6 0x2f8e89184c51d3236bc6f18be319fa39d48d58e430cd63cec778926697cb3aa430591349d971f6c6775267a246314c2628f671cf2499c74c91251d96372c5f2932f190e39dc7898c530f7a3d9c3e48ed31cca490c3e38359199e188c5608fc91e7e409c6e08df11d524c546a18eff1e0248b446a8e9506c647ac7a24e779b9232da765d12318a6131474c8f6724ce1ef47659123098a3a647b3926723ca314c73b8d5f1da639943e38d7f18ea47648b34ecba65e3c4c6438ecb0f92490c667862315823222765cdc9196d35fe6298e771afe357c5f68f67199e2f6c3118d091f92380c7654be39cea3d9c6298e8f1c8e19ac8d58ef121fa2f8c8918ef11ece31d46de91d922f21f248998a211d32131458751339de244ca5f1cccf0c46499c5878be321ba448c5f18e8f0cd63bc46298f67199e2c3c2628e990f7a499c3118f131582321c6449132a1bb4cbc5f68e771abe35fc5ed8d09226643747654c899da639943e383591f9240946af8bbb22dd2f8e8918e8f0cd63bc46298f67199e2c3c2628e9924ce372c5f1932f1e262b0464391331cca0d6481291151d5745a46495267a246288474c84c5161d44ce8918b0f098a3a644908dc9226547666298e031e260a5c9978e95179a2fb46e585a91f59373675491359a86080c6c18efe996f327465b9134a44b15447af52dd98fa369c50a92dc9c2b46ac81b4e759cea448e8918e15244a475c6e68df71c6a504c8ec845b1d164452912d22524ce3aaa912ceab244a32249fe87c1169a081c71393b126163614623917519be42d26e6ceab1b9a48948d98ce9221a41fc82582072502389c9d8504ba366499c7554ce99d5648949fe8da919d24c228d9d2251d564ff46d48dcd161e46cc825845b1eae47dc8f18e95265e488c6458f8521762d147238d33205e37c41298ea9221e3c0482b8f6ea21f48948f191b31eae3aac9fe8dcd265e322c85d8e4724463e146d48b451a6640bc1298ea91dda0d643dc8f6f18a63d9c8e98df9221d412e74591151d16448c70a91d7161e412c9128eab1b5231f47368bc1074a30cc7138ce922c92f0673691231c2a475c71a8bc1244a3aac6268d85031e4ff49608c7d1d163a3c3358f1f161e2dc46d48dcd191e3f6c78b8d031fa237c457f88d71f02477c6e79413221a350c6dd8f6b20fe484c6be8eff1be645d4638940118a2002c76992b91a4639646b388a91096343c7ad82311a96308a628d2251d564ff46d4916526160674628504b8e56391a82bc01120ad39b69128eab224638546c2818f27fa4b0463e8e8b1d1e19ac6d48dcd161e46cc0d287b91cda3f6c78b91651be22bfc46b8f8123be380c8e7904b20ae3dac8868dbb1afa41fc69193d31cb21c946b38fb4986748946e6910d20fe322c7558da9074a389c7509164a5032d34750922499d3373471292249d57448c6908dcd244a38548d98eab19d22c3c89188d11a4133a68eb80e9188e38d4674928118663734912907f249e3d82619d1f708b63a2c747866b18662c3c69e8ab71b92448c70a91d7244a35cc2ee91a3248e41da619ce2522194a065878eab19d203b48d992811866138c4338e471ede3a2c22d91f725c23a52619cc47244a03a46448c33169a081c7138e83227a328c44892931a714a065878eab01da311c91280e9191234f46e691b320fe47dc22d8e8b1d1e19ac9408d951b3e369c7238671156e348c72c85dd1ae644346018b4d040e4fd48ba52819b9a41fc623922501d240c4940800b0ce23d0c9e24e2595f6488c75752e182524b82674cc47244a03a46e691cf19d2373491291cf188e03a46448b0f1b2a36ac8d48ff108b63abc7458e25188e48940748b4d19ca45d2712cc3309c63cc2674d03100163d0c6745281a36647dc22d8e8b1e622c3a674cdc9278937368918e15161e37348eb8ce9244a31f4940845b1d162c3c8918e151b9a475c3958e471c4a063c6c98ceb18022f3c7018c171f0a2d146998fdb1fa2235c9684bcf97de2c3c5b88d45179e35dc8278e8b1c6a44541a18c1099d7364c940845b1d16448c70a8dcd23ae33ac6c9928108b63a2c58791231c2a37348eb872b1c8e063c9128c7d1c4a380c7c28b451a663f6c7e888d7221a484c3518e9699d733ac940845b1d162c3c8918e151b9a475c3958e47031e489446b8e35222a3f6c9028d1b122e3bd46fc8ea71626051c7e94ceba21a33ac74b4ce991a23482675cbcf1c6a445422c8bf1182306bc7d74d939d56448c70a8dcd23ae2c3c5b8878124f638d2712d1231c2a37348eb8b0f244a4ff44688d209b9b48940748dcca2bb16542458d389b9b37247558c4722463734690922519124a0422d8b0f278a1f045a682071e86389c8ae8c47278a389462393c5040e389c5a688ab244a322464793f51b2637a46f987c11c56081c940845b1d16489466f8cd9182233ac67486f125a21c3477a901b0b52051c7234e259be638941038eab2246373469088ab2502116c745922527ea33947018cdf19b2304467486f125a204a45cf8fa714fa0c347238ef5028e118c9d3515da2ba36546cc8d8920623ccc7c08e031a723cb466e85951c52388c00893310252153409886991f514cc6886921323aa4cc2672c2071c4e2d3462392251912323c6c9ce7b227a328c71a8d930b5e34e46728c78a5a34434909922f1d2d4fd6713830f19b2) (ReplayFast.packedGroup 6 0x498499791bb1f26390c5f78f3b1e723834930932f170e448c8fb938b24c24cbc5e18f57192a46ec7018fad1f46442c6298ee71bf61f841a18e971c1e351c6bd91d51a2e35dc9178ce720424f0c4d98b6917323a6488393a118f62854991903f1aba302290ed261265e2f0c8dd8e031f263eb48858c530f023a5c917921d11aa03846a79322970f2fb46294c099cca37929c5d261265e46ec7018bf12216314c74b8d7b1aee420c9174befa2263ddc5f78f3c9afb39d4930932f2352380c7218d7d1d2a4e2c5878c0919fa3cec6ba8b6918a53026930932f23764ca46294d7d9c6a46a46be8e0324c24cbc8dd8bc318123bc43358b6b19f930268918df718122e1c930932f235246ec7018e79161e3fcc7e7941323ae3a646428c531af635946f880b124da46f25b5cbf10d323eb2936c35b272d35f66298e0324c24cbc8dd8d7d17023e4c5f68e351786353c3c08fac9a9f2fb48ea8d4f17863eb47d1869906862da45b5926c9afb2f4c5eb8d7d13263ee46a98d64a4c33c4c8d492611de219ac5bb8cfd18a62fd48b48b0e9fcb264c7f2540986963d4a930ce3522462ddc73c8ff3161e30245c392611d2a380ca0991d71f9e3a646e48b7728122c3c4558ca91cca38c41ac801518a63e4c7b38eb51bd2138c7b78b7517ea49ba7e7cd451ae2314c6bd8b6706963fe46b28fcf22de1e2c5b28bb32296414c8c5861e96ef39d49308e9516ee380c7218f57225a4e447118bd119fa3cea5e8d1a91eae35d46b69113276e4a6c5e88f3d161e35e48888f591a8a411c8c38b6520a54e4673a8f57225a46a48fb92611d2a2ddc721939117b63a5c6ec93771c6a4dc47068f3b1cf23e4c79c8e35281232048d48e95161e4fa42c4869d16ea1f241f68ed3122e3d9c9709361069236b497a53779eae44b48d492611d2a4e448fb8e9716ee38d45c1d12326e23fd47068e98a6c3449474a8e4926c22e0c8eb52e1a3ee3a549708b8d26c24dda7facc53267e2c3a6eccc75225a46a49308e9516ee380c6f486211bb23fd48d44dd99bb22ea473a91231f26390c6fc940920163ce43358f3b25323bc48f38e990b8a2f146838c292539376673a91a91a2e376487e4ff59cea18fc8398de91f26390c71a8c4526e243f479d8ff51e721afc0a3901f849238ac156901ea4c349849188f569f273e4c6e5932f1c12127c74a91c324c2449a8e1cdcb265e470c8218c20a387470c778866b1d1e3e4c704822d1a2e37a46e5932f271e372c9978e5f1c0a33047b490409c0b397c31f8e051f26382424f8e95280a3da4820538fa04e03f47b34f69a3863bc43358e8f1f2638241168d17093e3a544e08dcb265e21741248e2b0c7e41cc6f48c45055a3da2702cf931c12470c778866b1d1e3aa4629832723a538268e18e091c0a3834778866b1d1e3e4c9c791f71bc63e1c74b8c6f180e4e3c6108f8717b636f463791f71d2e378c6e5932f2086449c7c98c93238638247028e0d1ca217ac05491789ca34c147288e34980f3aa4524860b0a9a301c6ac8ed11f7a2e7c5be828b185604848a28deb175a2eac2f490b716de2e2a728d3b726b239446b48e4d236d3e1e6f18f931f0e470c778866b1d1e378c7c98c271d524e3c6078d371b964cbc6109043224e324c3ed8f6715823d7c7308bae9f0f3a548308c529bc74e3c7ab91c31c123814706919f18de303c69b8f57238638247028e0d233e3a546e5932f1842410c8938f93192647dc778866b1bc63b9c5608baf138a3a347af8df11f0d31be6e5932f271e30848218e01224e3e4c64991f718a63b9c5fa81dd09ae2ebc31f93d91be631bc5ba8b0e98433e4c8d4928b18a5449e7ab8dcb265e3e4c89691a92516314a9c7cf93161e2dd42f1938f17ea314a6e5d123238638247028e0d1f26372c5f88833224e30847d6821d1d2e47dc6848b0e9c13470c778866b1d1e3e4c7048c531ece38545fa8e0d1ce23e4c70490371b5e3d9c5108c5303ba470c778866b1e264dfc7048f93206e321c6d78f671cca372465b537f86b24dfc6308ccf1582390464990271bd24662738d32f1b9620cc7388bcd1d523eb46fe8e031db604cc74a8f6523514dfe51092349c132f7c62951c3961e3e4c5ba85e323864cbc6e58d09106638248fb4c9d99de32728e1d123238603b4262937f1d324e147b34f978f923b4c3e3907d1b4236fc7cb93551e0a025c7e353859f264e147208bf51d55390664394091ece3c4c72051c39f2646a49458c529f27314c7c9932f23863b2c5f18b0ea38746a48e18b0e9d973bc467e866a9eef2f0c6b68133228a06dc7d14d91a53634ba7c9cf931de233f43354f878fb63e1c58753ff8f064ffc6d287771b223dda7c9cf9323522f8c5874f9398a635ec45e8f93177645bc3de8b0e9f273d9c7c982c119fa3b2a7c9cf9319fa3b2e891866b1de23a642628b0e9f2732047b38a151f2638c46e48e5c9f2739d46298f67117a35ec26b8c811c8627148128f931c062ddc1f38e950dde35946b68cfd1e75476e6d78bd717a635648ed8df119dd2f964958e509e0b32043e48e651c62490c1ac8f0497c7448c73c84c51d322f8c88a8df31ece288491a8daf18a62f946778ecb1be237325f2cdf318a63a545f28e751d2a3d9c51092351da61f1c6d78e232356390c6e08cfd0cd63cec94d8e59115e3f247f58e031e2605849ac91bd1971)))) (q (q (ReplayFast.packedGroup 6 0x38348388851194541c68918c531af63a64778866b1ece135c5d792611f263ce45699027138a3adc31f9071271a31d4a028db71b920d247ca4dc59d2a48ec587902d16ea100c8b48ea917b6371463a90250c7e41cc8bc8c451be62f1c8c68d171366407a860d1a91c6a35d45df90c1209e05149b54d7ba08646a46298d7b1a8e38d45de8d7128123fe406891251aea4a748a1936b21823d5c5c08b85161e2adc1af8b651ea2414c8c08244a24b410c8d48c53224a39e4778866b19fa4cfc58751259cea410c8d48dc918a60d2c7628baf1af632049308e431f2644947fa8f6f19fa2c3c79d8ab706be2d9c724916f23ae2eec0748f7589c63dd2762d123175e3d9c26b8c53208646a49308ec51d2a2e0c67e866b1de2368c73a8b8319fa19ac7788e79250e2ebc7628e951ece135c82191a91902498471a8e4326ea39941ac9025204e33042718ccf1c323cec70e85131f62332a6d1ce99161e39d43358d7b190238d47218bbd1ae250247fc834b16ce034472c916f253a368c5dd8f3b262640925c1cbaf1d8a3a547b384d718a6410c8d48c8124c238d491d8bf51706314c5fa8baf1d8a3a5482191a924764a1c7b38c8124c24dd46308bdb22d22c3a5c1cb0f22d247dc5ed8e9718ea2e0c8128eed06b14a1e8918baf1d8a3a546298f67208646a49308f931e723dbc335923b17ea3bc47fa8e99250e31845ed8fdda2d22c3a5d7cc531ece410c8d48f931bf220fc7b79329161d3b167628f6709ae49845d78ad3204e397c32a8ab304a604947ee4bafa2463b147b3904323523e4c79c8f6f0cd63bc47fa8e99250e3b4c48b8dad156637249554ec5a246314c7b39043235249847c98ec5175e235c7238f391ede3aa433591d31de20d2c74c92871cca31841ac8f09199d2ebe7c98f6718a63b1426b9261175e3d9c7c98dfd1e112ebe9c68c751bfa2eba762cdf9107e391c7628f6e9bfb0d6431f89c51cca41c475b8db7250e37f4778866b1e722b4c6e48fd69bfb448c82191a91f263a647fa8dc91ede2b4c7eb52879b5a4792784cf6709ae314c64092611f2640948138bbb1bd22b4c7238f6f1d522d247848b75161d3c2666692871e113e0e2718f82a7ab2fd471a8b0f22d24f547ab531386b23be49894e179c2e3f22821ce752246410c64092611c6a390c7c98dfd1d2a3d9c6298d891f3e314c8058ef10cd63a3c67e938126722c3a805d12320163d9c26b8dfd1d2a410c9308e79161e2f547b392610c96370472089c51d1a4b8c65a8dab2465390673a91231c6a3e7c7b3900b161e4984821864b1c823a649c08dc11cf2135c6fe8e951902390c81290271986138c66791ef276a2f6c79d860d23d12f565ea91231cf244947b384d718a6410c6409261226a37c40988e411c923a646dd8c4709c6405a5eacea91d1e2f5473a91251902498471a8e43156e46dc7248e1d1b763cec45580e924f92f5674c923517aa0fb47698c6124663c643e393ff199d36267238f391ede19ac5fa8ef119f239e4587902d16ea100c8b48ea91eae362480a8e751b82314c8218c8124c2390c6d8930502c2001c7308eed1e7a3cec3069060a02b4f5479d8dab17aa3a6455b8e491b76311c45580e92062002c3dc8f4322ea2f1c80a53d59c3a467c9ac91b6a4fb138c338927ca26b44d482192611be62f4c46a8bdb18ea36f49ea52339cea48cc73a8f9f18a637f474a8e351f264a6c72c866b161e3a3c79c8cfd26724e02919cf9f18a6390c79d90fd19fa4e0499c8b0e9f3f2f7c6294dfd9902498471a8f93161e37f47cf92331ca636fc65f8e790cd63ce45698551265a45b46d58da51c9d394e7788e7924662c3a6fecdfd17be314a6fed123208649846fe93811c82394a727c63f1c9e3cdc7068d2f1b224d1474a8dd315a648a2727ce4f1a7148ce9199043224a498481784d71ecd3e7e6fe9233208649847b384d7270219ac67c902f9902372455b8e491b76219c260902ea7033e4c79c938119f937f68918f6709ae48cc8218c8124c23e4c2a88f390cd63bc46fe8daf1d322c3c6e48f9f10ce13048174dfda2463e4c2a88f390cd63bc47b78c531c8e1f6c75491d316923d9c8218e01190249846fe8e931f2615447b78c531c8e1f6c7548b4917ea37c47b384d7246632049308b0f22d244d482b8f9f1be62f6c433929320863c4c7b38c530c7e27149218e8d199e188c7e48f3f1b8237c4754931520ae3c02749ce991d2647948ed8b2318c22f6c8438b0ea05f22ac93e523386c636c48218f6724660e94817500ba0161ccc6d88e610e66402c93082dd1ece188c79f8b7b0f8d398664092611ece333c26b8c751b7a40947308fc6a7033cdc6be8f6709ae4e047b384d719023cdc6be8c75204a18fc4e2907124863adc7468f3f197a3f640548db69fb337247ec5381999e188c79f8b7b0f8d39067b38daf1c8247946608ed3199e1f1c9c04d919b2238325eccbd317b233826becc531afa3a54930932f1c062fc434c8be71f5a2f0c71a4d7d9afa0a5c18e8ccea25f35f4925912f1ead2f9e930932f17ce2f0c71a4be79c062f9c8308e0324c24cbc34c8bf11f5e2ed48fb8e9708b238d25dad261265e1a645e98bd917692d7e5af8b0e9afb498499791a923762c3c6be932918a535f688a8e351afa47dc7ab9261265e46a45f792231d2a48745f68c5297df39d48d48d7d1eae) (q (ReplayFast.packedGroup 6 0x391c7c9872b25ae3a3c3358cf923ae39243949182a15b31348568e2b055a176495e8f771a561e347c54d3d9d1e19ac69e80b1025235cc60592491a09302e2ee8c0b1cb13b5e3948d851dae4ab482d910c99073fc48e78c82a2bb3fc474f531ba5d61f248ae931a9eeb3a3c3358ef11d31471e3e48ed322ba471a737d07f1cdd32fe01781b922a932366468cbf125a3dd25face032516391c5fa89b523aa2f0c88592071f463eb48e6894f23e247e2903ce01136a481a641cc831d5d3896712910d1ec2493c83f51cda39a3d8450a81bf25ba325470783eca2ab455464a522ba39a4434641907e9c33493c68e4c839b4e320c1608e1924564644969522b942a48aa969cda719061f243dc92d29817302c15992db0015416e9088f80a3f3165424591f89eeb19c47ba53af898a391c3998db1122e06941d290e5177a37e47e34bdd97ba4ebc82d4f8397ca3e0a64fcc9f1dcd3e0e10e91a69e2331fc7888da11f0548266d88733132e4822903cbc3240d454e9179152a247448c745917e9f273a2c798511ba236448a7b5cf931ed543f674590fd1ce94a5e94b91229f0348bc7c051159d164452747ce8b1d1d3a6674c91229deb48bc77a4e479d16391a72cce591ce9477e91791de9eb33d645af904899cf23445874e0fa45e11643f08e0f1dea339c7bb4f619ec244326a2d1cf0a6e35126e0cdc126093f1e7e38f3f1b7a36fc69c862321bd35167b7924b1a392ef65de8b751a8a2fa460f4f6f9fe23472745ce8b245f116c7c9cf93245e3dbc8d491231c863d4c7c9922f1e7219ac7788e991b4e362c8978c7d1ece28545108de51c321f2493c8d38a35346a49948c52a45f390c897922f23523cdc6d58bf11b163d9c96e8e190f9249e469c4bf198a6448c5f88f57192a3d4c74c8ef10cd633f4721922f235236ac79b912f18fa35ec9978e3517be306470b912317e247dc7a98e991de219ac67e8e8f245e46a479b8e43225e35ec9978dbd1b8234dc5ed8ea91bda309c5a290a71d1a489474a4e179c2e34dc7078c0f18ea49cc74a855121de34443e385eb21b23a9c9ec94051b9236dc4168fd69c2f36ac6f686231c2d2fc68918d7b265e3d4c74c8ef10cd633f45f88fdd18a548be8918f53245e4e847218da723ca390c6d3912f18fa323c71a8ed31c62002c89f8e7b226216bc8208c7518ae40e28f2d1e51ecd48be74c8ef10cd648bc67e4e439af64cbc7218bed18a5390e73a91231ea635ec9978e351c863e4c79d8d551a3e46ec8d48c531aaa347c6bd932f1afa48647ee91f69afb3e4c6aa866b1e723cdc7b38e8f1afa35ec9978e35240a345c7a785d913664c8445787831b4a42cc81f90e103ca3f2485c8dbd27fe410279dcf6f222a33f43358f3b1de246ec73c8e99235231ec9d08daf1fe6448c73a91bb23523d4c7788e991b5e4e8473c8d7b265e38d490c8ef71cb2426c6778e95276e4d647758733236d3bae71a8d7b265e46ec8d493a121360fb4159921917863bac7738de9115e3ebc7bb911e9dd74e8484d8e6509a63bac7734ff3a3ee3fcc9f48cef1d2a46d463991d7237a0d6c39993969eef17644d990b299df154467751bb9af64cbc71a91bb1eed3d3e8918f531d324e8463d8d7d1ece28544d985d9265246a47a793cd0f923b4c66787c718ea36f49208c5d1b694ca66bd932f23764ca45874d55a24639d47a98ef11d3231ec71a8d7b265e2f0c7218f931b9235548278343161e2d9c5ec8f5723ee35e499a91a91d2a32747238f391e76486477b8fa3240a39646fc8d1705663be46298c19115e1764069903ea66b429c99a504fa24635547788f531d322c3c73a8dc918f638d46bd932f1786390c7c98d4516ce413c8f08bd91aee3cec8fb90211e7235e46ef91a9193a3a526bccd7b265e38d48dd910b1af23a5a64ed3a11b5e154464e4d5596ea2c3a7a9cd7b265e3d4c5f68c529ea7314c7a98d551af64cbc6c7916f16ce2c3a7a9cd7b265e363c71a8bc31ea62c3c1188c5322b22d8c60f8d5725613be66be8ef91cca38d463d92351b4e4b4a91ace750cd6426c72c8d7b265e38d47218f3b1dee04cc7b39235235148be6bd932f23762c3c9948c529af335ec99791bb1c6a35dc6bc922f0f1e420c6294d7b9af62f7c6294d7b961e3d9c6bd8baf09ae32049308f931d8a3a547068e751d8a3a547b38d7b142a2ebc6298d4709ae410c64092611c863e4c5fa8b7522d23d5c8608dc91cba39946308359199e471470c92689c1b3dbc569902706b239949f44ec59af6314c6a38f67208646a49308f931d8a39e4778866b1e7233f45fa8b75247645a45ed8f5718c23832762cd7b1d8a2ebc7b39043235232047c98ccd1cea37dc6bd8ec5175e314c7b39043235232049308e351c862fd49ea923b22d24b845ed936118c24bf479d4ccd9ede44546668bd717a646f47f98fe511a20d249f48ea923ae39948764ccd9cea33f46bd8baf1ece410c8d492611c6a390c7ab8ccd199e2f6c70c8b1f17a23cea706d0c125ba3832666ce7519fa3e4c7b78d7b175e3d9c26b90431902498471a8e43199a31d488990251e760d6473292dc9af7448c6bd8baf1ece135c6299043235232049308f931d323bc43358e8f1e7233f45fa8dc5161e448c7b384d7175e49847c98d7b1d323bc43358f3915a6409c1ac8ef918a633f45fa8d4720862dd48b48f572182) (ReplayFast.packedGroup 6 0x36ee6d98bc51ad243f45878e8f0cd63bc473c8dc9260e36ec7598b9d21fa375c6d98d691b0a37447018e35161e3a3c3358b8506be3afc4ce8dd30f9a2e6c7b08c7719024c0c88d91231cb210242d28ad311ae3f345b28b671a1e4a3c9138d4d0a4a37cc7fe528f95664a3a627d383189e2e3465f8dd31fe243949834c4f989a313c6b48d75178a36cc87e8e8f0cd63bc473c8ba5222a2dd471a8eaf06be2d945f2821d232a4abc82e50e5961e36146d8836321ca30d48d750e59b66245c0d283a521ca3f1c6338e8a974b2f146b490fd1b662e747598dba971b36cc87e8d69171a2f145d28d75180a494475f914322aa3d640a28bb69fa3375c6c293031fa2448a640cd691aea36cc5e28e031902445448b81a51a66397c8ba8df3061e049482291df205613145dd909c98ef375c6c28c811c6a2c3c747866b18ee4bb463b8c81122e397c8158d33074a245c62f8c7709ae411486f8dc31d394bb698191af2236448c9768df915a64c944e28eb725994bb66eb8e8f0cd6446c8918df925d940ae6d9902b15a63a2e2628e46a35f375c6c29303235e235c8914bc59b662f1487e4d699b6635a487e4ba5974a36ca6ebcdd71b6736cc747866b1d163a3c3358db31c763bc474c4e8b9d163bc474c4e8ba1fa3a2c5878e8f0cd63bc473c82890d3a22ac63f8c471c6a2efc6b590fd177e0a2434e8e8f0cd622ac623899d1aba38dc7a087c91ba631642608e87268a451c7b18e591c064e0c7828ed31b4135ae8db8d6b1f264c7c6188f8f1ba6130427193832291357687e8d5d1b5e3f7c5ce4e8ba1fa2c3c747866b1de239e4144869d115631fc6238e351d1643f45df8e8f0cd63bc44ce8e4921fa37745df828918fe311c2608c031cce2d3400a8d951aba36bc8ba8e31173a0c3c6548f83277e39d46628eaf1c2633fc8e4802f229d39267b08e4925360c4494e93b71cb23a1c94b8e031da63a7a745d1b71f264c7c7458f8f0982138c6398f609d173a2c5878f310ce24f12769ced30f8e0fb478c822118c24ffc85a4db39c6a36cc87e9115161e48e472385e319f23614747866b1de239e474c8dc91b1631ec34e92b91b5a1f247698e65122e2f848eb8eb323622acc95591af26063e046f883631cb250046a190571ac23bdc6af8e031dfe37cc93b8c771f06504479e9112a8230d6475794111dde4a2c68e4eef9dde370c81e51b1a1fa267476987c7122e39943e48b0f1b922efc8d8910d21fa26745df93b70622183470183bb1d0e3a5c7b193671b8239cc8168f80a21b3d8488690331ec2443476987c70f9236b47238b751b0a3d8c8968c9f1b823e5c7a48f811b6a360c8908327245e344a819cff120664daa7c1d0fd02663e0a5f0c72b161d48e667c818f222a3a3c3358ef11cf23a6495c8dad1da6245c3e3923921fa4ae476989171b5a063c747866b17c243f4747866b2536162c72c923d0eb24d7c77a4be197c2396477b93451ba63f448d788d71fbe3d8291cd1d71d6648e4559921ea47343f45df8dad133a48e47b090fd133a063c5df8e8f0cd64a6c9db83111cb2380c7438759241148e687e818f1b0a3a3c33592389fbf32fc7f84be1a5723b4c48b8dad031e36143ac8be11fbe48bc9ad5383a70643f267dd0fd177e3614747866b22923bdc6e98be11cb146c687e899d177e3614747866b2362358472c93031ba64e0c67d51b1a1fa2e7494e91b0a47348e46b68d611fe242a472c5239a1fa2e748a18cbf1ba63f447f84e49a1fa3d847578899276d33e671a8b0f1d1e19ac67c91151b92392487e8e8f0cd648e467391d71d663bc473c4e499c92475c3958ef121fa391c5878b75177e39e474c91b70d3a46744ce93010a06053c98787c907da37a477a90731c564af41568147188a373c80e8df520993ff67fe8f809aeb35d487e4ddd9bba43f687e8b0f1eea445463e84c51c8d31f65878c7d1d1e19ac6eb8e35206238048e792470e5236146d4818f261245949608b451a663c5c8d78d031f0237c457f8dcf1b76415c7b58ef12236396473c85a51d6622a46878a2b1096469a923ce01206238d45878c7d1d1e19ac6eb8dc9260e311c07493c5248e386c5a68207223636548ba8e271d0637e49fa913d22a622442719026a39f473c99f8e191cdd38068188c7d161e38046d591cf1c363c7498350319c6a3a3c3358dd7206231f46d58bc91e3a36ac5e48e1b260e2c3a818d0310e5236140c792c12236035429b8f6ea0632c3c747866b1bae37249838c4701d2491c88d80d50a6e3dba78ec729031e3f4478e91649c37311c0748671278a386c8184bc99c022f24701924b0ec635145b58f60a60f3a3c3358cf9156e4c1a7bad0fd1c6a3dd4587911523063a3c3358ef0a30739e48c192eb0f9241cc6228ed300160fb42c48b0f16ea1a7496b8cd31d1e19ac67c8da7037e4c6c8568ef522be320c9108e25242218847c0927b23ae4ab4310830d247602c40948d3d1f863abc50f9154a55b392439492ac9c4b389491552219d66475c91e8dd319ce48848db8ea120fe3b5a6d3d2eb1da61f242c48b0f16ea1a7496b8cd31b4e3a3c3358cf91dce457476b8f771a02481c7698da7238e358c5fa8e72a40f443491d920724e62f72680cd011b423b9477a8d2b0c4234f493d939e9a5738946b1910c9eef2c3c34e8ee719a6457476b92d71d66475c46891b6a307))) (q (ReplayFast.packedGroup 3 0x391c55b8ba518fe3a3c3358ef11cf2138c99b80151a663afc7018b9d19f646da75fd0fd1b662e9463f8b0f1c6a131472384e3266e081c7418ab71d1e19ac7788e791d7e36cc6eb8ba518fe2c3c2628e4709c64cdc1038e83002a34cc5a68dc91c6a3a3c3358d8506b64c0c646911b20fa37e478a4ebfa36e3afc6e98c8d1956138c41f8f149d5f3abc68e853717792e9687e8db3161e44545ba8e351d1e19ac7788e79174a380c62790fd1b6638d488a8b0f16ea36ec5c68dd3233e32fc7f893071b9238d45878fd11b6636c46c28e031c6a2c3c5598c77235e0d7c6404fd19fa236cc70191151c6a3a049b393af1e91) (q (ReplayFast.packedGroup 2 0x391e2628e46a7073fc49c18dc91b66311c58793c5002a081c7a18e8d0caa13147238c670aa2042479f92591fc633c466c4bc5978a35a487e8c4d1b6638d488a8b0f16ea3abc5c68dd3174a3a3c3358ef11cf23bdc5ce8e591d5a2adc9538d209d5f36cc58791151c6a3abc6d98bc521fa35a45878e35098a) (ReplayFast.packedGroup 1 0x43f45878e35222a2dd45d28eaf171a374c5e28e03197e4e0c6e48db3188e2c3c9e28e4721fa081c7418b4d197e3fc47018c671e21)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40000001000040080042000008000000440000000040400000400000200 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40000001000040080042000008000000440000000040400000400000200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have b67 : plus l z d 67 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 67 = true ↔ _s 2 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j12.mpr trivial)
  have b78 : plus l z d 78 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 78 = true ↔ _s 13 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j11.mpr trivial)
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
  have b102 : plus l z d 102 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 102 = true ↔ _s 37 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j9.mp) (eq.mp a))
  have b117 : plus l z d 117 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 117 = true ↔ _s 52 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 52 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j10.mp) (eq.mp a))
  exact peel_all [9,34,58,66,102,106,135,157,162,175,186,204,234] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b29,b33,b51,b53,b67,b78,b81,b87,b93,b102,b117]) rfl
