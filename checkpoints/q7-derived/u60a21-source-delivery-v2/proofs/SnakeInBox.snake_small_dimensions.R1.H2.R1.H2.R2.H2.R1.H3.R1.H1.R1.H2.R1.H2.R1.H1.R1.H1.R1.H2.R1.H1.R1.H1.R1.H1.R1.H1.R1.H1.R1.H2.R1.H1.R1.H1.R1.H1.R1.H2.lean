import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 141303956119745)) (.fork (leaf 85214097530891) (leaf 732911281978543932467369508872))) (.fork (.fork (leaf 4538779) (leaf 441898509007)) (leaf 66527500640329))) (.fork (.fork (.fork (leaf 123709085524113) (leaf 4440499)) (leaf 58186665)) (.fork (.fork (leaf 96214716899367) (leaf 673482905652448238364382052364)) (leaf 121510062301261)))) (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 734096635537178628)) (leaf 52883652708)) (.fork (.fork (leaf 4424177) (leaf 1257824460501553204927940493436)) (leaf 85218258313243))) (.fork (.fork (.fork (leaf 4227393) (leaf 455858856691)) (leaf 87420906365063)) (.fork (.fork (leaf 136905775308983) (leaf 443777786579)) (leaf 5021748))))) (.fork (.fork (.fork (.fork (.fork (leaf 52232641372183) (leaf 4587993)) (.fork (leaf 95111849844781) (leaf 140204577906811))) (.fork (.fork (leaf 66526426882073) (leaf 4588003)) (leaf 52231030431771))) (.fork (.fork (.fork (leaf 673) (leaf 4538781)) (leaf 137997233119347)) (.fork (.fork (leaf 44) (leaf 55040553)) (leaf 4555191)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 950815326183454880137596502112)) (leaf 4210967)) (.fork (.fork (leaf 623) (leaf 72019286745091)) (leaf 89620063739907))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 42280214599)) (leaf 120407194820635)) (.fork (.fork (leaf 4588027) (leaf 137997098901595)) (leaf 66524279119913))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [47, 35, 11] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 478410187567)) (.fork (leaf 83022322917507) (leaf 53975463))) (.fork (.fork (leaf 47832447049751) (leaf 881482221023039860632889884708)) (leaf 70927023743073))) (.fork (.fork (.fork (leaf 52828443) (leaf 4243797)) (leaf 29140078370853)) (.fork (.fork (leaf 1168683104938148213610415063128) (leaf 70925010313249)) (leaf 4211007)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 24740957921293)) (leaf 1129071441495703231432567619656)) (.fork (.fork (leaf 54663675) (leaf 4489713)) (leaf 118211393167559))) (.fork (.fork (.fork (leaf 1178595087991454503742496931932) (leaf 29139004497941)) (leaf 53332690018385)) (.fork (.fork (leaf 53332555767837) (leaf 53762445)) (leaf 681))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 58384765)) (leaf 4432411)) (.fork (.fork (leaf 846815668756404478286534066198) (leaf 70926621089889)) (leaf 4596271))) (.fork (.fork (.fork (leaf 455724622579) (leaf 96216999387271)) (leaf 35736342749201)) (.fork (.fork (leaf 911196409186092210184164016208) (leaf 35736342732825)) (leaf 1109271653573446052925511303232)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 96210421866511)) (leaf 66526426767385)) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 130306155323469)) (leaf 72018749874179))) (.fork (.fork (.fork (leaf 118211661586583) (leaf 931005867666333557035696324664)) (leaf 87421443301511)) (.fork (.fork (leaf 18143888236565) (leaf 4309255)) (leaf 132505178579089))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 64, 16] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 126, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 75] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 140200551833775)) (.fork (leaf 112711552868493) (leaf 1262776220732490710621275799678))) (.fork (.fork (leaf 4424185) (leaf 78624276406403)) (leaf 114912858317001))) (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 4407707)) (leaf 4407703)) (.fork (.fork (leaf 55528894341157) (leaf 53332287348821)) (leaf 4243739)))) (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 95119232573485)) (leaf 1228113899115955198964373258352)) (.fork (.fork (leaf 130307497500845) (leaf 1084509830141125496230477217846)) (leaf 53331750412365))) (.fork (.fork (.fork (leaf 4489723) (leaf 132504104607917)) (leaf 4440573)) (.fork (.fork (leaf 25840603750407) (leaf 118211393151111)) (leaf 26941189365777))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342111) (leaf 1193447346517305449837751713954)) (leaf 4325725)) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 35736342749209)) (leaf 55056939))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 70926084087873)) (leaf 98416693764227)) (.fork (.fork (leaf 99516339658901) (leaf 125908377215173)) (leaf 4522419)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 787387293610801321311109300254)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 105014032031895) (leaf 42334217674757)) (leaf 4522465))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 648721082183211673325238550535)) (leaf 4407719)) (.fork (.fork (leaf 437334549187) (leaf 633)) (leaf 18144022454295))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27, 15, 63, 95] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 4 8 2 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 112711552966797)) (.fork (leaf 55073325) (leaf 62129722695761))) (.fork (.fork (leaf 40132468775) (leaf 26)) (leaf 4456927))) (.fork (.fork (.fork (leaf 4276485) (leaf 116008879808643)) (leaf 52229017165851)) (.fork (.fork (leaf 99515801968661) (leaf 4563499)) (leaf 476799378221)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 130306960662733)) (leaf 54532587)) (.fork (.fork (leaf 4276503) (leaf 87421577420827)) (leaf 53582199))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 72019286777859)) (leaf 106114751766673)) (.fork (.fork (leaf 29138736029701) (leaf 4506057)) (leaf 4522493))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 136904298930389)) (leaf 458812007165)) (.fork (.fork (leaf 55614063) (leaf 727958917284696616160911966214)) (leaf 911196409186092209084383756336))) (.fork (.fork (.fork (leaf 470893077275) (leaf 4465183)) (leaf 123710025179351)) (.fork (.fork (leaf 4407767) (leaf 128107668906183)) (leaf 172)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 1183547452611514839356069363806)) (leaf 139100905971885)) (.fork (.fork (leaf 70926621024345) (leaf 62126769446957)) (leaf 55433817))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 891386950410734484999266664520)) (leaf 67627683438675)) (.fork (.fork (leaf 62127843385361) (leaf 132507057823917)) (leaf 100615582834823))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 118] (by decide)) (by decide +kernel))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩,(incC true 18 37 8 (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [64, 52, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 4276553)) (.fork (leaf 119307280507029) (leaf 7129))) (.fork (.fork (leaf 48453926946) (leaf 99517816152117)) (leaf 2431034422976244434814670925645829369170640906))) (.fork (.fork (.fork (leaf 53332555800661) (leaf 4505987)) (leaf 127008023044231)) (.fork (.fork (leaf 4473239) (leaf 4538831)) (leaf 141304224751809)))) (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 132506252353743)) (leaf 35737953558581)) (.fork (.fork (leaf 107211712913411) (leaf 66528037642341)) (leaf 871577492225609516479488393296))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 66524816023605)) (leaf 53331750412361)) (.fork (.fork (leaf 96214716899371) (leaf 4211031)) (leaf 18143888220177))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 466194883345)) (leaf 55530505150469)) (.fork (.fork (leaf 57729796874309) (leaf 40266702889)) (leaf 30238650343447))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 48933972287513)) (leaf 98)) (.fork (.fork (leaf 70926889607261) (leaf 58384737)) (leaf 440690401997)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 4456937)) (leaf 24740152582149)) (.fork (.fork (leaf 53205321) (leaf 4342039)) (leaf 14844816416771))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 713101823203226734181090525200)) (leaf 4588001)) (.fork (.fork (leaf 118208171548823) (leaf 141304224768237)) (leaf 4555265))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 108] (by decide)) (by decide +kernel)),(limitC h true)⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩,(carry (leavePort h 12 (sub (by decide)) [14, 15, 9, 5, 29, 45, 78, 79, 73, 69, 93, 109] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 52] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8, 32, 48, 80] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276585) (leaf 55990941)) (.fork (leaf 30238247673863) (leaf 585))) (.fork (.fork (leaf 55531042021381) (leaf 51133264076869)) (leaf 136905372803301))) (.fork (.fork (.fork (leaf 59929625468997) (leaf 124808731320451)) (leaf 4407731)) (.fork (.fork (leaf 70926084202605) (leaf 827006209981051255601953849414)) (leaf 4506063)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 1178595087880760525202285363292)) (leaf 4309265)) (.fork (.fork (leaf 58384665) (leaf 107212249784323)) (leaf 1084509830362490931463398277174))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 4309289)) (leaf 114912455172233)) (.fork (.fork (leaf 4456905) (leaf 4588033)) (leaf 62128917192783))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 4391245)) (leaf 4506055)) (.fork (.fork (leaf 53017886822) (leaf 45099130993)) (leaf 599))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 136905775440055)) (leaf 4309253)) (.fork (.fork (leaf 131403384741935) (leaf 62125695688749)) (leaf 990414902064898750246649135120)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 132506789404873)) (leaf 950815326183454880137596502080)) (.fork (.fork (leaf 124802288099427) (leaf 105014032031887)) (leaf 4268551))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 48934106603545)) (leaf 4210999)) (.fork (.fork (leaf 105015642808479) (leaf 89619258433539)) (leaf 141304224768245))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 32, 128] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 54483429)) (.fork (leaf 861672762837928402911926845516) (leaf 106115288703129))) (.fork (.fork (leaf 4571561) (leaf 140203773255855)) (leaf 4399639))) (.fork (.fork (.fork (leaf 99516876496949) (leaf 132506252353681)) (leaf 645)) (.fork (.fork (leaf 57662313) (leaf 15971647750865510403)) (leaf 56351433)))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 51272843340)) (leaf 106114751783085)) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 970595771292620742025836265480)) (leaf 846815668756404478836625424406))) (.fork (.fork (.fork (leaf 55450203) (leaf 4424137)) (leaf 127008023060679)) (.fork (.fork (leaf 128106594902153) (leaf 643)) (leaf 1208304440598833875863278518376))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 139105066262651)) (leaf 1223161534459014884902752075886)) (.fork (.fork (leaf 44535523156041) (leaf 4243717)) (leaf 841863303177095435342177665044))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 1208304440340565946931072008296)) (leaf 40669405231)) (.fork (.fork (leaf 139103322218653) (leaf 5021876)) (leaf 4538755)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 1242968575345848894931856703606)) (leaf 35736342732817)) (.fork (.fork (leaf 4227457) (leaf 1178586625400023222798062420060)) (leaf 4301323))) (.fork (.fork (.fork (leaf 131404458746027) (leaf 673482904471784551806394269704)) (leaf 1158785629363639204299945443412)) (.fork (.fork (leaf 4506031) (leaf 66528305913909)) (leaf 56711925))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(monoC true 27 10 (by decide)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(monoC true 22 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 134702322573365)) (.fork (leaf 130) (leaf 4489665))) (.fork (.fork (leaf 4407791) (leaf 119311441764563)) (leaf 103915996995637))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 4407687)) (leaf 464718308107)) (.fork (.fork (leaf 137997233119323) (leaf 56875785)) (leaf 1124119076506712518494186946630)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 57252663)) (leaf 72019286728707)) (.fork (.fork (leaf 4473317) (leaf 4227369)) (leaf 470758843163))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 48930482233367)) (leaf 4325661)) (.fork (.fork (leaf 123709085556881) (leaf 47380054034)) (leaf 4211015))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 817101480593356630685620125706)) (leaf 35738356211759)) (.fork (.fork (leaf 140202833862871) (leaf 57990033)) (leaf 53332287332425))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 118210990497927)) (leaf 1208304440598833875861399470184)) (.fork (.fork (leaf 443643552467) (leaf 106115557138605)) (leaf 125907840344261)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 4538829)) (leaf 4407759)) (.fork (.fork (leaf 58203051) (leaf 4292973)) (leaf 1178595087991454503742496538716))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 55974555)) (leaf 4456879)) (.fork (.fork (leaf 96218744217647) (leaf 140200551833759)) (leaf 53401953))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 44] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩,(monoC true 4 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 80823165411331)) (.fork (leaf 16079734143533146123) (leaf 931005867666333557036501762104))) (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 1238016210762704572061983604852)) (leaf 673482905652376172523805573128))) (.fork (.fork (.fork (leaf 58384713) (leaf 38521659407)) (leaf 141304358985975)) (.fork (.fork (leaf 1124119076801860423673539772486) (leaf 2163392811492445440261135065858036871672676356)) (leaf 57269049)))) (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 4505999)) (leaf 455456154355)) (.fork (.fork (leaf 67626206978075) (leaf 69827243663455)) (leaf 56138415))) (.fork (.fork (.fork (leaf 54696447) (leaf 1084492905179650891422031331382)) (leaf 1143928535060736335292688089166)) (.fork (.fork (leaf 58022805) (leaf 124806046703747)) (leaf 4473223))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 4587979)) (.fork (leaf 47830836371463) (leaf 4555257))) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 55237185)) (leaf 4571547))) (.fork (.fork (.fork (leaf 54139323) (leaf 4342021)) (leaf 128104447402121)) (.fork (.fork (leaf 95115071037453) (leaf 1247920940039705221737177874552)) (leaf 1183547452611514839356069757022)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 901291679798411096616602468428)) (leaf 4309317)) (.fork (.fork (leaf 1178595087991454503741959667804) (leaf 4440571)) (leaf 139104127393965))) (.fork (.fork (.fork (leaf 56367819) (leaf 92919001391241)) (leaf 46843117578)) (.fork (.fork (leaf 70927023825015) (leaf 130304812884013)) (leaf 53746059))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 35 true (by decide)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(monoC true 6 2 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 57730333745223)) (.fork (leaf 59928820162629) (leaf 4473333))) (.fork (.fork (leaf 4391269) (leaf 451026428647)) (leaf 891386950410734484999266664488))) (.fork (.fork (.fork (leaf 121509793849485) (leaf 4473299)) (leaf 827006209981051255601953816590)) (.fork (.fork (leaf 34636696870935) (leaf 85221748859011)) (leaf 113811198828687)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 41743278143)) (leaf 86322065793051)) (.fork (.fork (leaf 123709085573265) (leaf 1267728283084220674327277469824)) (leaf 455590388467))) (.fork (.fork (.fork (leaf 435992208065) (leaf 127008962797667)) (leaf 35737953542169)) (.fork (.fork (leaf 136904298930329) (leaf 57629541)) (leaf 96217938927759))))) (.fork (.fork (.fork (.fork (.fork (leaf 15944730714125) (leaf 1138976170883411369896294056012)) (leaf 70926889525345)) (.fork (.fork (leaf 4440533) (leaf 136904835670185)) (leaf 452368769771))) (.fork (.fork (.fork (leaf 42817151055) (leaf 1143923699357457876775989264462)) (leaf 4522397)) (.fork (.fork (leaf 57105189) (leaf 53332287234073)) (leaf 48185458718)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 66527500509225)) (leaf 35737416605737)) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 822053844696854088489839919116)) (leaf 4407803))) (.fork (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 127004935774343)) (leaf 866625127531766708720460546126)) (.fork (.fork (leaf 4538777) (leaf 99517815234611)) (leaf 58384695))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 44, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 54] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 20, 116] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 70] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 6] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 39, 63, 111] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(endC h 26 true (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 70922862583841)) (.fork (leaf 4211023) (leaf 136904835899561))) (.fork (.fork (leaf 58384741) (leaf 4506059)) (leaf 4407799))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 47782756376)) (leaf 4456887)) (.fork (.fork (leaf 827006209980988204657079271438) (leaf 96211495673871)) (leaf 812149115899509319876720771140)))) (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 4260119)) (leaf 57449295)) (.fork (.fork (leaf 56548065) (leaf 66524279136309)) (leaf 74225826193411))) (.fork (.fork (.fork (leaf 51809779796) (leaf 4407683)) (leaf 69827243532351)) (.fork (.fork (leaf 31339638497305) (leaf 119311441272983)) (leaf 698225385127853240133640929290))))) (.fork (.fork (.fork (.fork (.fork (leaf 4587997) (leaf 451160662759)) (leaf 138003407855771)) (.fork (.fork (leaf 35738356211743) (leaf 4440477)) (leaf 1049843277800734667185996464168))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 119311039013063)) (leaf 134702322458677)) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 117110136348821)) (leaf 38655893521)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 4456911)) (leaf 4571527)) (.fork (.fork (leaf 141304224751841) (leaf 625)) (leaf 732911280207620468745741565960))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 136904298930391)) (leaf 130304007577645)) (.fork (.fork (leaf 4407711) (leaf 110512261243017)) (leaf 4391243))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 26 8 (by decide))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 4440565)) (.fork (leaf 4424105) (leaf 56924943))) (.fork (.fork (leaf 138003407790235) (leaf 139105067032699)) (leaf 53942691))) (.fork (.fork (.fork (leaf 4309295) (leaf 134702322327605)) (leaf 132507192058031)) (.fork (.fork (leaf 127008828317795) (leaf 4407755)) (leaf 141304358985919)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 822053845287203942044074016780)) (leaf 141303956300021)) (.fork (.fork (leaf 51407077454) (leaf 46574649350)) (leaf 52232238784583))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 4555259)) (leaf 136904298930377)) (.fork (.fork (leaf 114908697059465) (leaf 464584073995)) (leaf 693292364427729395758477246472))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 1129071441200555326253214793800)) (leaf 871577492225609516479488393248)) (.fork (.fork (leaf 42682916941) (leaf 62127843434573)) (leaf 4227333))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 122610110881991)) (leaf 128106595147973)) (.fork (.fork (leaf 56187573) (leaf 1208304440598833875863278780520)) (leaf 742796666782183246296282071052)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 440556167885)) (leaf 96217938911367)) (.fork (.fork (leaf 1242966761957119472988094644342) (leaf 4292891)) (leaf 41877512257))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 132506789388489)) (leaf 122608365592731)) (.fork (.fork (leaf 100617059360903) (leaf 56515293)) (leaf 4325687))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 104] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 19 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(incC true 6 13 4 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 56498907)) (.fork (leaf 136901614297269) (leaf 105015105872015))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 762606125262424593148619816980)) (leaf 985462536780692576485103419406))) (.fork (.fork (.fork (leaf 688339999733990169691568619526) (leaf 1134023806189564056888371396682)) (leaf 54494462076)) (.fork (.fork (leaf 4522423) (leaf 1242968575382764907675556167798)) (leaf 119311441764553)))) (.fork (.fork (.fork (.fork (leaf 4276549) (leaf 1044890913106860332580175134758)) (leaf 970605443289509498214958530568)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 118209782145159)) (leaf 54122937))) (.fork (.fork (.fork (leaf 58384681) (leaf 1138976170883411369896697168012)) (leaf 58006419)) (.fork (.fork (leaf 127007083520135) (leaf 135804250415303)) (leaf 66526963769417))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 4243813)) (leaf 4506001)) (.fork (.fork (leaf 119307280507017) (leaf 109411541508227)) (leaf 42336097181701))) (.fork (.fork (.fork (leaf 4506029) (leaf 26941189365801)) (leaf 4440531)) (.fork (.fork (leaf 117111747322053) (leaf 97318389293101)) (leaf 136905641074869)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 56335047)) (leaf 69825364418591)) (.fork (.fork (leaf 4358513) (leaf 43435608825863)) (leaf 46440415236))) (.fork (.fork (.fork (leaf 57728185999399) (leaf 141303419314385)) (leaf 114912724066449)) (.fork (.fork (leaf 631) (leaf 135805726941411)) (leaf 136903761928345))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 3, 27, 43, 75] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(monoC true 8 3 (by decide))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 20 [19, 28, 52] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [116, 128, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 44025258081)) (.fork (leaf 48856629288) (leaf 109410601984131))) (.fork (.fork (leaf 4538769) (leaf 1049828770395719859609753681960)) (leaf 101717107974313))) (.fork (.fork (.fork (leaf 4489629) (leaf 48933972287557)) (leaf 1168690358493065901385463300184)) (.fork (.fork (leaf 4440475) (leaf 861672762837914890463374573596)) (leaf 1242968575382764907674482425974)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 53188935)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 4211019)) (leaf 123710025162911))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 137997233135739)) (leaf 1138976170883411369896697167948)) (.fork (.fork (leaf 120406926319643) (leaf 4465183)) (leaf 475322802985))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 470624609051)) (leaf 48933703852101)) (.fork (.fork (leaf 135805190037703) (leaf 123710025179345)) (leaf 91819355463811))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 4571565)) (leaf 66526426865737)) (.fork (.fork (leaf 141304358969569) (leaf 950815326183454880137059500096)) (leaf 1247920940039705221737177612408)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 4473271)) (leaf 68726792233005)) (.fork (.fork (leaf 113811198697607) (leaf 21442020302851)) (leaf 1119161876109595754168954421316))) (.fork (.fork (.fork (leaf 43756789853) (leaf 70927023743041)) (leaf 436126442177)) (.fork (.fork (leaf 132505178595533) (leaf 1129071441495734758279226654792)) (leaf 4440517))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100, 124, 76, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38, 62, 14, 110] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56, 48, 32, 128] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926084186193) (leaf 931005867666333557036501631032)) (.fork (leaf 101716972740661) (leaf 657))) (.fork (.fork (leaf 95111044505613) (leaf 47830836387863)) (leaf 66526426882133))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 58384719)) (leaf 4505993)) (.fork (.fork (leaf 575) (leaf 44535522664463)) (leaf 106115691372703)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 4440469)) (leaf 80823433846787)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 4292897)) (leaf 4473301))) (.fork (.fork (.fork (leaf 42145980485) (leaf 4489709)) (leaf 4407783)) (.fork (.fork (leaf 4588017) (leaf 140202699514015)) (leaf 460288582399))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342023) (leaf 4522489)) (leaf 105015105871919)) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 66526963769429)) (leaf 1153833264669796396540917596242))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 679)) (leaf 965653078595662189055595044870)) (.fork (.fork (leaf 53008689) (leaf 4505991)) (leaf 114912858317003)))) (.fork (.fork (.fork (.fork (leaf 4473225) (leaf 476665144109)) (leaf 822053845287203943693542785036)) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 53221707)) (leaf 141303956300009))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 1188499817268455151218130681952)) (leaf 47833655336967)) (.fork (.fork (leaf 123709622509721) (leaf 4489631)) (leaf 47245819920))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 2 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩,(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 39192829977)) (.fork (leaf 841863304062539150880236142612) (leaf 4456849))) (.fork (.fork (leaf 57056031) (leaf 124807791796355)) (leaf 99513654485013))) (.fork (.fork (.fork (leaf 119310502125765) (leaf 53328528793617)) (leaf 54876693)) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 46734412161093)) (leaf 136904835915977)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 26941055115281)) (leaf 134705007239381)) (.fork (.fork (leaf 42334217707533) (leaf 141303956299993)) (leaf 67626341195803))) (.fork (.fork (.fork (leaf 4325659) (leaf 100615985504407)) (leaf 4292939)) (.fork (.fork (leaf 58384693) (leaf 54843921)) (leaf 55777923))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 463107498759)) (leaf 1059748007188411278803332268172)) (.fork (.fork (leaf 53565813) (leaf 4489645)) (leaf 1163737994057491022557568221270))) (.fork (.fork (.fork (leaf 4292893) (leaf 48934106505287)) (leaf 44532435656719)) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 46173003905)) (leaf 452771472107)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 139104933028021)) (leaf 135805189939383)) (.fork (.fork (leaf 131403384971431) (leaf 4424089)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 4440523) (leaf 43891023967)) (leaf 123709622509769)) (.fork (.fork (leaf 140204578824383) (leaf 1188490447982663666200514658400)) (leaf 1228113899115955196763739390064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 25 true (by decide)),(monoC true 12 3 (by decide))⟩,(monoC true 17 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(incC true 21 42 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 119] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 136903762043081)) (.fork (leaf 70926621089897) (leaf 123709085573321))) (.fork (.fork (leaf 17044108140551) (leaf 30239321546759)) (leaf 4473241))) (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 51132995575837)) (leaf 105015105904807)) (.fork (.fork (leaf 4276505) (leaf 140200686117047)) (leaf 122606218076311)))) (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 4456929)) (leaf 100615985488007)) (.fork (.fork (leaf 132503030849709) (leaf 4522453)) (leaf 132506789159081))) (.fork (.fork (.fork (leaf 4563499) (leaf 43433863553039)) (leaf 443509318355)) (.fork (.fork (leaf 124805644050563) (leaf 53331750412305)) (leaf 139103053717709))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 91818415939715)) (.fork (leaf 4587985) (leaf 841863304062557166928214392852))) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 85222151577731)) (leaf 131407143362735))) (.fork (.fork (.fork (leaf 141302345490649) (leaf 467671458581)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 140204578660475) (leaf 137996964618331)) (leaf 43488321625)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 120406925860891)) (leaf 1119166712108040132263515553860)) (.fork (.fork (leaf 767577834835412069279418597398) (leaf 103915728511021)) (leaf 1129071441495734758279361364040))) (.fork (.fork (.fork (leaf 4456857) (leaf 4440541)) (leaf 4407743)) (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 58384705)) (leaf 140202699579551))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 128] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 4407751)) (.fork (leaf 4210975) (leaf 30239724199943))) (.fork (.fork (leaf 4571585) (leaf 990405230067978467210733617168)) (leaf 85214231765019))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 95115071168557)) (leaf 4506061)) (.fork (.fork (leaf 4530727) (leaf 649)) (leaf 141302345441489)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 4555189)) (leaf 132507057627309)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 97318390276241)) (leaf 118209782210711))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 4292929)) (leaf 639)) (.fork (.fork (leaf 99509359501333) (leaf 4440525)) (leaf 123709890961617))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 70925010083873)) (leaf 1163737994057491022556762914902)) (.fork (.fork (leaf 96210421899303) (leaf 57730333745221)) (leaf 4571537))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 54155709)) (leaf 911196408632676376074215096368)) (.fork (.fork (leaf 4571549) (leaf 130306155323589)) (leaf 57731139264581)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 4260121)) (leaf 141304358772929)) (.fork (.fork (leaf 461496689413) (leaf 67627817787491)) (leaf 97318390243373))) (.fork (.fork (.fork (leaf 4374809) (leaf 53331750363153)) (leaf 454248047345)) (.fork (.fork (leaf 4260169) (leaf 141303419248833)) (leaf 141303956185305))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 104, 128] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 91, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 133)) (.fork (leaf 53959077) (leaf 85218258296859))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 708149458509379421723259224078)) (leaf 62128917192777))) (.fork (.fork (.fork (leaf 130307766132963) (leaf 59930430972003)) (leaf 457066963705)) (.fork (.fork (leaf 4587981) (leaf 140204578889967)) (leaf 4243821)))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 4243757)) (leaf 4538783)) (.fork (.fork (leaf 120407060602907) (leaf 70925010329693)) (leaf 140204444672231))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 123709622395033)) (leaf 4587989)) (.fork (.fork (leaf 641) (leaf 66528037642313)) (leaf 4456919))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 4424081)) (leaf 4276533)) (.fork (.fork (leaf 44964896879) (leaf 911196409186092210183895384112)) (leaf 4456953))) (.fork (.fork (.fork (leaf 4538837) (leaf 85218258280459)) (leaf 55253571)) (.fork (.fork (leaf 14844279480323) (leaf 4243781)) (leaf 68725718491165)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 54319569)) (leaf 139103053652125)) (.fork (.fork (leaf 469013799703) (leaf 105015642841255)) (leaf 54680061))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 70926620958809)) (leaf 58384685)) (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 4358455)) (leaf 4473289))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 442032743119)) (.fork (leaf 4497955) (leaf 112705378295877))) (.fork (.fork (leaf 4325685) (leaf 841863304062557166928214507588)) (leaf 111610833232003))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 452637237995)) (leaf 4587977)) (.fork (.fork (leaf 48051224604) (leaf 34636696870927)) (leaf 96218744414255)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 4334095)) (leaf 114912858284177)) (.fork (.fork (leaf 1119166711812874212685653246020) (leaf 14844950634499)) (leaf 1138976170883411369896696709196))) (.fork (.fork (.fork (leaf 4407727) (leaf 95118829920301)) (leaf 53332555767885)) (.fork (.fork (leaf 4325697) (leaf 120406926254107)) (leaf 4235779))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 89619526868995)) (leaf 101716973658265)) (.fork (.fork (leaf 17043571204103) (leaf 1143928535577249675704961974350)) (leaf 4424093))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 96210421899279)) (leaf 70926620958785)) (.fork (.fork (leaf 1208302022488926717672722595944) (leaf 812149115899509319876720754696)) (leaf 4325717)))) (.fork (.fork (.fork (.fork (leaf 59928551710789) (leaf 4538761)) (leaf 5014110)) (.fork (.fork (leaf 44535388905489) (leaf 136903762043093)) (leaf 24740957888517))) (.fork (.fork (.fork (leaf 53926305) (leaf 16084238292916330507)) (leaf 822024830477183337389646970892)) (.fork (.fork (leaf 4473335) (leaf 87421711769627)) (leaf 42414448713))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 100, 84, 52] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 54] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 4 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30238650327047) (leaf 4571545)) (.fork (leaf 458543538941) (leaf 11545744547843))) (.fork (.fork (leaf 55530505183301) (leaf 39058595863)) (leaf 1188499817268446144018875940960))) (.fork (.fork (.fork (leaf 4407763) (leaf 17044242358287)) (leaf 62129453998121)) (.fork (.fork (leaf 457201197817) (leaf 53331750395921)) (leaf 35737416605713)))) (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 136905775554793)) (leaf 123710025162959)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 53286355050)) (leaf 671))) (.fork (.fork (.fork (leaf 136905775456473) (leaf 119310501748873)) (leaf 136905775440087)) (.fork (.fork (leaf 135804653084887) (leaf 4555261)) (leaf 467805692693))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 4456897)) (leaf 4473315)) (.fork (.fork (leaf 136905372803241) (leaf 139103322218709)) (leaf 1109271653573455062324326301760))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 141304358969585)) (leaf 95111849811981)) (.fork (.fork (leaf 688339998553290462583100424198) (leaf 72018481422339)) (leaf 827006209390692394298373619726)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 1010224359954776731096469012504)) (leaf 4522421)) (.fork (.fork (leaf 53330676293661) (leaf 114912724066501)) (leaf 125909315919971))) (.fork (.fork (.fork (leaf 54352341) (leaf 67627683438643)) (leaf 4276521)) (.fork (.fork (leaf 95117218521101) (leaf 1158785629363652716749034913876)) (leaf 99513654485043))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 27] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 10] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 123] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 106115288703145)) (.fork (leaf 4424129) (leaf 138003542139035))) (.fork (.fork (leaf 4506083) (leaf 4473337)) (leaf 55958169))) (.fork (.fork (.fork (leaf 4506095) (leaf 50467438656)) (leaf 99509627953173)) (.fork (.fork (leaf 140203907735727) (leaf 139104664461493)) (leaf 62128917192781)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 84122371432583)) (leaf 80814775779332)) (.fork (.fork (leaf 130303739125805) (leaf 4243741)) (leaf 31339772813337))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 132506252353741)) (leaf 439079592649)) (.fork (.fork (leaf 4506093) (leaf 99509896421429)) (leaf 124805778268291))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 1228113899115955198964373520496)) (leaf 4358505)) (.fork (.fork (leaf 807196751205662003570263212038) (leaf 35738356146207)) (leaf 123709890928845))) (.fork (.fork (.fork (leaf 53598585) (leaf 475188568873)) (leaf 105015105675311)) (.fork (.fork (leaf 66526426865689) (leaf 4473303)) (leaf 55024167)))) (.fork (.fork (.fork (.fork (leaf 1168690358751333830315790762072) (leaf 55810695)) (leaf 128106595147913)) (.fork (.fork (leaf 70927023349823) (leaf 469148033815)) (leaf 4325655))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 140204578824415)) (leaf 110512261111943)) (.fork (.fork (leaf 1188499817268455153417153937504) (leaf 51129505521691)) (leaf 1158778375661147563935220793428))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩,(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(incC true 29 59 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100, 124, 76, 44] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 116, 68] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 114912858316945)) (.fork (leaf 583) (leaf 871577492225609516479219892256))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 466060649233)) (leaf 105015105904687))) (.fork (.fork (.fork (leaf 601) (leaf 1247918824308831417896466317432)) (leaf 1183547452611514839355532492894)) (.fork (.fork (leaf 4473267) (leaf 136904835915945)) (leaf 673482905652448238364382052360)))) (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 4440549)) (leaf 123709622493385)) (.fork (.fork (leaf 7194383321030331514884) (leaf 438945358537)) (leaf 139105067180253))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 4309323)) (leaf 62129454227497)) (.fork (.fork (leaf 123709890896077) (leaf 66524279119897)) (leaf 1010224360840251973481186525208))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 64327672045637)) (leaf 121506572230797)) (.fork (.fork (leaf 4588021) (leaf 131403384938543)) (leaf 95115071070253))) (.fork (.fork (.fork (leaf 807196751205662006868865245250) (leaf 460154348287)) (leaf 139103322218701)) (.fork (.fork (leaf 4456839) (leaf 121510330736797)) (leaf 52228882915351)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 125906229502117)) (leaf 114912724033613)) (.fork (.fork (leaf 4210971) (leaf 92919001325703)) (leaf 831958574674898568059919368264))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 140200686117023)) (leaf 51944013910)) (.fork (.fork (leaf 141303956250817) (leaf 1228113899115955198962762645616)) (leaf 46732801155093))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [46, 34, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 43, 51, 99] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 56, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522485) (leaf 4227421)) (.fork (leaf 4555177) (leaf 4407779))) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 688339999733990172990103502854)) (leaf 861672762837928402911926845468))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 432904823479)) (leaf 46732801122309)) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 1109271653573455062323789299776)) (leaf 15976151900248694787)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 141304224751857)) (leaf 52232775721031)) (.fork (.fork (leaf 453979579121) (leaf 123709085556937)) (leaf 106114751766697))) (.fork (.fork (.fork (leaf 4325761) (leaf 135805324288227)) (leaf 136904835801289)) (.fork (.fork (leaf 137997098901619) (leaf 125909316690019)) (leaf 4506087))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 139104127590573)) (leaf 4391247)) (.fork (.fork (leaf 970605443289473469417939566600) (leaf 76424849481731)) (leaf 4210991))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 53689057392)) (leaf 56171187)) (.fork (.fork (leaf 34638307647527) (leaf 4366867)) (leaf 117110136316053)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 827006209981051255601953849358)) (leaf 53331750395977)) (.fork (.fork (leaf 4334095) (leaf 16084304263614980227)) (leaf 110510650499207))) (.fork (.fork (.fork (leaf 4571523) (leaf 101717107974297)) (leaf 141304224555201)) (.fork (.fork (leaf 53332287348809) (leaf 1105924)) (leaf 4243789))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 18143888236557)) (.fork (leaf 132506789388457) (leaf 127005338427527))) (.fork (.fork (leaf 59930162520133) (leaf 57809787)) (leaf 140200686117039))) (.fork (.fork (.fork (leaf 154) (leaf 99513654517813)) (leaf 4227353)) (.fork (.fork (leaf 132506789404841) (leaf 445120127705)) (leaf 1064700371882249584611865968782)))) (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 732911281978507899821858521096)) (leaf 635)) (.fork (.fork (leaf 123709622493337) (leaf 127007486189767)) (leaf 136901614280857))) (.fork (.fork (.fork (leaf 4260137) (leaf 42951385169)) (leaf 70926621139049)) (.fork (.fork (leaf 4235779) (leaf 4268551)) (leaf 53002939))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 70926084186217)) (.fork (leaf 4555201) (leaf 4473257))) (.fork (.fork (leaf 70926889525313) (leaf 53332690001999)) (leaf 56892171))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 131404458745903)) (leaf 58384717)) (.fork (.fork (leaf 4522451) (leaf 1049843277800703140339202981928)) (leaf 85221614641283)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 812149115899473287231209766920)) (leaf 55401045)) (.fork (.fork (leaf 92918464454791) (leaf 4358445)) (leaf 87421577486363))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 53385567)) (leaf 4260161)) (.fork (.fork (leaf 52212482138) (leaf 65427317907527)) (leaf 4424141))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [47, 35, 59] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 136904835899593)) (.fork (leaf 56908557) (leaf 4243805))) (.fork (.fork (leaf 49796268086) (leaf 1148880900271092483464258715728)) (leaf 48933703852103))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 70926889607277)) (leaf 57645927)) (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 30239724216359)) (leaf 54335955)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 767577834835439091427274178582)) (leaf 56531679)) (.fork (.fork (leaf 136905775554777) (leaf 119311307448473)) (leaf 25839664226311))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 54712833)) (leaf 140202833862815)) (.fork (.fork (leaf 4432411) (leaf 53332555702301)) (leaf 4210983))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 64328208916533)) (leaf 85214231748619)) (.fork (.fork (leaf 69827243728991) (leaf 56154801)) (leaf 103915996749877))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 62127843434569)) (leaf 57088803)) (.fork (.fork (leaf 4374789) (leaf 141304358904033)) (leaf 127008828055651)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 54628696190)) (leaf 4538839)) (.fork (.fork (leaf 106115691372719) (leaf 141303419347177)) (leaf 4309293))) (.fork (.fork (.fork (leaf 57729259987013) (leaf 478275953455)) (leaf 629)) (.fork (.fork (leaf 53331750035473) (leaf 119311441666201)) (leaf 103915459813421))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 120, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 52] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 1188499817268455153417690808416)) (.fork (leaf 99517816021045) (leaf 458677773053))) (.fork (.fork (leaf 122) (leaf 51132727140421)) (leaf 58383297))) (.fork (.fork (.fork (leaf 452503003883) (leaf 54893079)) (leaf 70925010313305)) (.fork (.fork (leaf 136905641205941) (leaf 4342041)) (leaf 4506089)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 1119166712108022117865006071876)) (leaf 4374791)) (.fork (.fork (leaf 4374801) (leaf 140202833862863)) (leaf 4440493))) (.fork (.fork (.fork (leaf 4588005) (leaf 4342045)) (leaf 693292364427837485998026178568)) (.fork (.fork (leaf 122609976598687) (leaf 43433863536647)) (leaf 62129722466349))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 95110776053773)) (leaf 4342047)) (.fork (.fork (leaf 141302345490653) (leaf 57072417)) (leaf 250))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 62129722662957)) (leaf 53332690001951)) (.fork (.fork (leaf 53332689936415) (leaf 4440501)) (leaf 1168690358751333830316596461656)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 62127843418185)) (leaf 434515632827)) (.fork (.fork (leaf 62125695672361) (leaf 767577834835439091427274276902)) (leaf 132505178595473))) (.fork (.fork (.fork (leaf 476933612333) (leaf 4522393)) (leaf 4522491)) (.fork (.fork (leaf 4210951) (leaf 437468783299)) (leaf 4588013))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(monoC true 12 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 64] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 128] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025212121) (leaf 57826173)) (.fork (leaf 58384761) (leaf 47832447000599))) (.fork (.fork (leaf 112706183635021) (leaf 95110776004621)) (leaf 134705544077493))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 123709890863261)) (leaf 1015176725534081272640691126410)) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 4522395)) (leaf 4325657)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 87421577519247)) (leaf 58384647)) (.fork (.fork (leaf 47834058006599) (leaf 4538849)) (leaf 4456945))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 1158785629216065251710269030484)) (leaf 955748349207967563039883952259)) (.fork (.fork (leaf 4358441) (leaf 29139004465157)) (leaf 57731139051561))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 62129856700463)) (leaf 665)) (.fork (.fork (leaf 31339772813353) (leaf 140204444672215)) (leaf 96218475782191))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 693292364427837482149534138376)) (leaf 57730333810761)) (.fork (.fork (leaf 45636067449) (leaf 1010224360840251973481320742936)) (leaf 18144022437911)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 29140078338053)) (leaf 54303183)) (.fork (.fork (leaf 100617059377319) (leaf 128107668906181)) (leaf 767577834835439091427274276886))) (.fork (.fork (.fork (leaf 131406606508239) (leaf 84122774184073)) (leaf 469282267927)) (.fork (.fork (leaf 58399683) (leaf 4260113)) (leaf 110512261177481))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩,(endC h 2 true (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 52] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [104, 111, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨⟨(monoC true 31 11 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 4227345)) (.fork (leaf 655) (leaf 53332287348761))) (.fork (.fork (leaf 450892194535) (leaf 4473305)) (leaf 445254361817))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 62129856946281)) (leaf 136905372803303)) (.fork (.fork (leaf 647) (leaf 127005338443943)) (leaf 4260225)))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 58384657)) (leaf 437603017411)) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 55630449)) (leaf 1143928535577245169356555534414))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 4555249)) (leaf 4555181)) (.fork (.fork (leaf 1005271995260933923337441165334) (leaf 693292363247137775041065943048)) (leaf 141304358969537))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 55530236715013)) (leaf 101716973494325)) (.fork (.fork (leaf 136901614280873) (leaf 52642485)) (leaf 990414901474535384244131266576))) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 136905775325399)) (leaf 124808194449539)) (.fork (.fork (leaf 50601672770) (leaf 48934106112023)) (leaf 472369652513)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 5014111)) (leaf 615)) (.fork (.fork (leaf 822053845287203943693542834188) (leaf 454113813233)) (leaf 792339655980340863884071403552))) (.fork (.fork (.fork (leaf 4587983) (leaf 1025081454921766890906921844766)) (leaf 4260177)) (.fork (.fork (leaf 110511187435657) (leaf 118207768879239)) (leaf 4440451))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩,(incC true 4 8 4 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 35738221977645)) (.fork (leaf 46734143692805) (leaf 4292895))) (.fork (.fork (leaf 134702591025205) (leaf 58384753)) (leaf 653))) (.fork (.fork (.fork (leaf 467537224469) (leaf 128108474425541)) (leaf 4497955)) (.fork (.fork (leaf 464852542219) (leaf 577)) (leaf 96218610196615)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 53328528777233)) (leaf 4424161)) (.fork (.fork (leaf 4292909) (leaf 1218209169838954549289179250796)) (leaf 970605442699177659059233914888))) (.fork (.fork (.fork (leaf 57285435) (leaf 141303956283609)) (leaf 4530727)) (.fork (.fork (leaf 464449839883) (leaf 18144022454287)) (leaf 4243715))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 97318524526737)) (leaf 136905372803273)) (.fork (.fork (leaf 118208171532423) (leaf 443375084243)) (leaf 18144022437905))) (.fork (.fork (.fork (leaf 4506097) (leaf 846815668756404478836625522758)) (leaf 4588031)) (.fork (.fork (leaf 35737416622125) (leaf 86322064891931)) (leaf 58384727)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 43354087511)) (leaf 1010224360840251973481320841240)) (.fork (.fork (leaf 444985893593) (leaf 141304224686305)) (leaf 4506085))) (.fork (.fork (.fork (leaf 4407775) (leaf 85214097530899)) (leaf 53330676293649)) (.fork (.fork (leaf 931005867408065628105368862776) (leaf 4309321)) (leaf 128108608643239))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 108] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(endC h 42 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 62128917192721)) (.fork (leaf 4522457) (leaf 33538661785629))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 1109252612881106658073752371264)) (leaf 96214716899343))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 226)) (leaf 53778831)) (.fork (.fork (leaf 99509896388629) (leaf 4571575)) (leaf 5218911)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 55417431)) (leaf 51129237069845)) (.fork (.fork (leaf 4489697) (leaf 1138976170440675999679115264076)) (leaf 48932092911641))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 56695539)) (leaf 1084509830362490931464203714614)) (.fork (.fork (leaf 132503030833297) (leaf 4456841)) (leaf 4342113))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 4456873)) (leaf 48934106505241)) (.fork (.fork (leaf 4424109) (leaf 1163730740281207899548793618518)) (leaf 47832446984199))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 34638307647519)) (leaf 52822711)) (.fork (.fork (leaf 53330676293663) (leaf 53025075)) (leaf 132507191861423)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 141304358985967)) (leaf 132507192074449)) (.fork (.fork (leaf 4473321) (leaf 53328528744465)) (leaf 58384669))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 123709085573325)) (leaf 131407277777123)) (.fork (.fork (leaf 76425118900227) (leaf 57432909)) (leaf 4358465))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [16, 28, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [3, 27, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 134702322065461)) (.fork (leaf 140204713140347) (leaf 95115071037483))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 50064736314)) (leaf 4596271))) (.fork (.fork (.fork (leaf 460020114175) (leaf 112706183602245)) (leaf 132505178546321)) (.fork (.fork (leaf 58384725) (leaf 990414902064898750246649167888)) (leaf 55827081)))) (.fork (.fork (.fork (.fork (leaf 4276483) (leaf 4587991)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 4571573) (leaf 58384671)) (leaf 136903762026697))) (.fork (.fork (.fork (leaf 4309357) (leaf 4211039)) (leaf 4440557)) (.fork (.fork (leaf 130303739076653) (leaf 132506252353737)) (leaf 43085619283))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 4342033)) (leaf 139105067245805)) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 846815668756377456688769843222)) (leaf 70926889394241))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 1005271996146404661023355322390)) (leaf 45501833335)) (.fork (.fork (leaf 44535523123217) (leaf 113810124972175)) (leaf 4424117)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 472235418401)) (leaf 99517413531813)) (.fork (.fork (leaf 141304358985951) (leaf 461630923525)) (leaf 35736342700049))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 95118293082253)) (leaf 4358529)) (.fork (.fork (leaf 70927023611969) (leaf 54499815)) (leaf 4555183))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 41 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(endC h 14 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 118] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 91, 107, 11] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x37a724ce1d10660b24723cba11c8b1ac45eb4e4395ba135a720cc21190231ec28f8749007238da71fce2f0826037c47a88330d621d945eb8d611c7b0b2470e4e3b965e1d5419b4e1d96be38746248c4b156a171404e855e9c3b382c52781211276027455a8c4f0b8938e671a8e2f1c7218d45d086b11402037c70a8bd70592027470e85c518ea356c1994e1d8f8a18d45d086b101be280470e4e399c5e38d4500863501be31e463f8e378666355c3b24e358f8a38be13e8e33938e0b245af8e311c66312c6278e2e9c6738cc1ae88ad138e0f441648bb9013a34942e24e338242157c5278e0b18922ad468e8d1f0b8a2ee43c383d1115938c66268c511c5f2fec7058ab51c5b24ec5274e2b8bee250a714c51f082605144698bff0da603f45a08117147d389e28f8d631aba389a70fca570e0a2bac4a18e1e9c4f308401c87491c4b1d9463a83329c47135c2e24e21835e159c3c585f71c3f12046e082689c3b1d9470a8d6117ae1714164809c9c370b2c03a4e1796b2385a70cc7811c2f233c2794e159c2a31d463e83331ab22ee270ac7651aae357c1998c771771384e2868cff11cd38466808d051c1f14346f488e69c1b30241fb4e0b90261b32704c3fd0cad381e4f586569c0b077432b4e039626195a700c7350cad37fe17f86569bfb237c32b4dfb8a0a195a6fcc69b0cad37de23f86569beb010c32b4df39792195a6f8c7e90cad37be15686569bdb195c1a182169bd7195c51a82169bd3195c21f82169bcf1b143b84de585221dc26f1c87b0ee1378625187709bbf01a43b84ddd97e21dc26edc26d123d3766025891e9baf2f3448f4dd58fde247a6e9c9bb123d37462ef891e9b9f24bc48f4dcd8226247a6e5c851123d372648f87670a91371e48f83350a91371648f80fb0a91370e48f8bbb0a91370648f89a50a9136fe32b8235020d36f632b8455020d36ee32b8019020d36e632b8c2b020d36de48f8929087136d648f854f087136ce48f810f087136c648f8a3d087136be5bc87709b5b0e7c3b84dab93221dc26d4c5b10ee1369e0b987709b4b2a8c3b84da38d761dc26d0c2830ee1367e43787709b3b12643b84d9b80be1dc26ccc47d0ee1365e3b8803f068136563b88bc50681364e3b887e7068136463b883bf0681363e3b889b3068136363b885d50681362e3b8818f068136263b88ac30681361e3b886e3068136163b882ab0681360e3b888910681360621c80bd123d35fe21c8b85123d35f621c87ab123d35ee21c8383123d35e62fa81069aef06b40834d7595d2041a6b9c703020d35c616881069adf22dc0834d6d88b6041a6b5c01f020d35a629b81069acf041c5d98a309acb041c1d68a309ac7041c2e08a309ac3041c5588a309abf041c3638a309abb041c1498a309ab7041c2528a309ab3041c0358a309aaf041c5f98a309aab041c49884389aa7041c2a884389aa3041c08a84389a9f041c52184389a9b20c43b84d4b88221dc26a4c9ff0ee1351e21c8633020d351621c81f1020d350e21c8b25020d350621c8747020d34fe08f84389a7b293421c4d3b8cda10e269cc01b087134de61684389a6b210c21c4d33884210e2698ca11087134be21c817b000134b621c8aa9000134ae21c86c1000134a621c82890001349e21c88730001349621c849d0001348e21c80630001348621c8be90001347e21c88050001347621c83df0001346e2ca82169a332a1410b4d1784ce085a68ac3c5042d344e04382169a230d2410b4d0f924e085a686c2171882195a685c21710b2195a684c2171686195a683c2170672195a682c2170a82195a681c2171782195a680c2170776195a67fc217135a195a67ec2171396152267dc2170be2152267cc2170352152267bc21715c6152267ac4ed068133ce054834099e31e5c1a04cef92ae0d02676c2070a9133ae3b1854899d3244c2a44ce78a921b2c48f4ce58a920ba448f4ce3842e05d45184ce1842e1af45184cdf842e0a145184cdd983e0d0266dc1b706813366578834099af1c2c1a04cd585ae0d02669c8bd068133462728340999f2da41a04ccd8f220d02665c36f068133264a68340998f0d040418770998b0d045a6877099871dd41a04cc186820d143b84cbf8682248c3b84cbd8682152c3b84cbb868228dc3b84cb98682196c3b84cb7868208743b84cb5868211043b84cb3868200243b84cb1868230fc3b84caf8682215c3b84cad868203fc3b84cab8a420d02654c6411461329e5998a30994b1d6c5184ca3864a28c2650c90b1461327e2988a30993b03bc5184c9b975e28c264cc7d11461325e24f8a30992b01945184c9397d628c2648c8071461323e1f08a30991b28c44618106991728c40538106991328c45b78106990f1e545184c859462254c0834c83946204ec0834c8194621a040834c7f9462119c0834c7d9462009c0834c7b9462304c0834c79946210040834c77946227bc0834c759462188c0834c7394622acc0004c7194621b240004c6f86820f2c3b84c6d83360d02635cad1068131a6379834098cf0af41a04c6591420d02631c4c90681318600083531461317e0d8800098bb2bb40004c5b9816000262cc00114f610e262bc0010d2a10e262ac25d0001314e00089b1087131460008ac10871313e00086e10871313600084b90871312e000807f087131260008b4b0871) (ReplayFast.packedGroup 6 0x2f2c76a87ea9fd7245c4d34fe9974218d42c18b071fcf01dc51f81851266194429e4fe58a7a061403b4fe388c206ca7cbcf9705dd3f866aa8db71b7a087a7efc12f16713f7623082809fb72d047ecc8d301fa1b4c5ff4fd79286191a7eac17115153f4e12f8d989f7f023c5f68fbf11353f4635c8a8a9f9f3cd42b14fcd8ed63f2e5de82a1103213dc7294fc997f62ad27e3cf3f0b06234c5ff86d301fa2d0408b889f04e21a943788553126610c432889170a7a269c0c284b100ee072c3938b8106f200e4419851f174205ac3588e1515ba388c5dc8bd705923e0c1a74fc5832a022c57f85131f87299c4fc4fc18c7e08627dfc97107513eee6cf8d4b1b7e36e47dd4fbd8b5e05ba7ddc7e10d663da41064fb99d7a084a7dbc18302a53ed61738fb3947e089c4998a249f4f3e9c6248ab50abe38e42c188d317fe1b4c07e8b41022e28fa7d8cd0b097d32e65298cb906c13ebe75f8dc51b8610ac42583a7175a265434b8ead1a8235146cc4e3f9c5e38fc4198bb91abe1d927d6c6551a6a0cf27d5cc631e0e0fc47d4c1c719360b927d3ce0b149e048471c858311a62ffc36980fd1682045c51f4fa59c6a2ee27d1cba10c6a160c7d0c8d3147e2ffc7cfc1170da62d0407e4f6d9e2a36bc61e844d175a0c8c34b800d1ed93e7668e85c49f371ac447a83329f330bbc7cbcbff0da603f47cacb411f27045c51f4f5b9eb6311a7c8cf25069a2a9c75b81929f1f3de45504f8d888e060c55b4f8b9e6a2bbc3af8bda9f133b9c5164e2398a6388c7184f879d4a0d7c4a884ac9c2b104c3fc848f0d622e8447a88331c293dce78a8d9f1ee53e163978a2c9f07348c6948e1c9f032cc41164f7f9a960ee47bd8f69167d3df66a583b91ef63da419b4f7b9a96379c2ad83b913193de62198c469eef367c6a58db51b622cfc7b48a9e9eeb25c45d14f738392287a7b8c23b14aa2eb4441860a9edf118427c4f6d943e186c6cc4f6b9662111a7b4cba312e230f27b3c63f0cc53d963f0898c9ec725c41324f61820609944b886529ebf220c55b8bad16622954223823b1d961d827aec7d31eb710cc0094f59889a16bc0064f57988e10cc61c4e439a5a34a45dc8c5318fa38c42e28e4309ae385456e88331ea61fe27aacbd71771391e63a8c770eca2ee44198e469ea72e843584f51828a104c71788f50c6a20cc35885830eca082463e8d211772387471acbd70591394e3468e5314de07cc71a4e539ca608241648f4f9a42349c70e4f4d9b86371c7a5c48104d22bac0974f499e82239a7a3cdc31b8e38aa7a2c58d0e6214327a1c27101a227e453388cd17ea2ed432387051c92159c2138539094e1c642bd882911d605841a74f4198122082706ce0d03ad3cfe5008e349c5f037c7174e33953638ca79ec81316093cee05a8b7c9e731e841bb4f3792ba15fa79ac14114d13cce34582529e6311dc0194f2f983a20b2796c40f13f93cae31781ec9e532c8c3a14f27861e23ba792c51901b13c8e5cc87be9e430e4c4c34f1f8b46059278ec48700a53c6e5e887f29e330f344e04f178bce067278acad50de93c4e16088a49e23133c04b4f0f82362922786c66904613c2e614883c9e13106c5054f07965e1d52782c31d12093c0e31b8e169e0307e470b4eff9656385a77ec74d1c2d3bee18b8e169df323f470b4ef790261bb277ac81305653bce40988969de3204c2614eef9c2e13c43b84eed9c2e02c43b84daf9b5e385a775c6871c2d3ba61278e169dcf11cc70b4ee5805e385a771cc191c2d3b864158e169dbf103470b4edd93f6385a76dc62d1c2d3b660f58e169daf0d5470b4ed59c2e24d470c4ed39c2e155470c4ed19c2e046470c4ecf9c2e199c70c4ecd9c2e08bc70c4ecb9c2e113c70c4ec99c2e005470c4ec79c2e20e470c4ec59c2e105c70c4ec39c2e282470c4ec19c2e18e470c4ebf9c2e236c3b84ebd9c2e13fc3b84ebb9026024275ccb551c2d3ade3bd8e169d6b0d4470b4eb390262a62758c8130d5d3abe409848c9d5b204c2db84389d57219c70c4ea997b23862753ce19006a0d0266eccdd1c313a9670c882f06813a8e5cd8e189d431f0470c4e9f872a386274ec9891c313a6e2d28e189d33059c70c4e97952a386274ac6ab1c313a4e13b8e189d23122470c4e8f9c2e20fc70c4e8d9c2e107470c4e8b941a3862744ce190c7a385a743ce19063e385a742ce19120e385a741ce170a563862740ce1901d2385a73fce191756385a73ece190f96385a73dce190746385a73cce1917ca385a73bce1906220d0273ace1911ee0d02655ccab1c3139ce70c83311c2d39c629d8e189cdf03dc70c4e6d976e3862735c7db1c3139a61d88e189ccf268470c4e65902608fa731c7bd0c561a1446682e314ce06544fc8aa70a26022a730ce2902d5397e4c0834e9cbb385c4e2847314461e6c72dc0131cb310cc3014e579c1a302401e838505f2075c4108e109cab254470c8cdd19b2386a721c4131a5a34a46918e3f11ea2ee43588c531c621fe472185c49ca738d4717863514022e8406f86b117ae3852728ca8b0fb2191c6e38dc31ca2383460482f903ae20847084e51870a00f418c817119ca38ae2408e2b04d1392652b8dc71c91393e6e48e4d94ae392657582689c9738bc6418c8118f6392c6408c7b1c7e0ccc6ab8d5b1c921d92725cbb91ab2357c19987651066)) (q (ReplayFast.packedGroup 6 0x9ea87fceed1d6a353449b823a9f8703444668fc29f3f37b463b8c7d1906388c51f83c715ba2ed43fc8bf50d62233471b8a67028a27e446980d11f3d43a63ec84a70e3215ec41488eb1bda315c1a7816104121bc47d3889f0d4a03444fc8a67119a2fd45da83c71c9643a451f50fd9e3e36cc6da837c9c1f340c6838e0ea1f7165c74187b4a18b3c3c8624f659bc23d9287ccc7918fe38dc0a288d317fe1b4c07e8b41022e28fa87bc0570bda0694711848f177139263828567084e03d414a81c506ea00b439f8a8f130223ac1a788291c9243d62bd86470e321f642534f43976a3d0c3238acf1c9e3e9c10450f38242157c5278ab51892382a726cd2f1b92418c1a7842702c223ac414857b0e32129c3ec85390c8e0f1c8098e4ca1e322cc25450ef84e22b3c7d382091a5e433c1a790ed8d4a0aea875cce71e1e39d46008187170e29644268e651d122882874c93321cf0de4872c6511fcb3f9439350e39e362fb469b86c2a04f143447389e7204d38de2098ba111ea20cc71b4f9f8d4a2ffc44f8f9ea1c335843d284f50fba069470e50df9b5e3c5450f50dd9b6a36c46f387831319436e8248d631286191c51f89330de209c406889f914ce23345fa8bb51a120f1a86cc2710de1435e6918fa7041143566d78f15167539166b38d651ac635742098e151c8e2b741998e2311ea39145dc50d380f23a144f050d19e0e058c49e89d89fb7045c7ed50cf9f9a28fa866c5af0899432e632878913b143267838d7d1af61da4863cf5b145943164e28f88a18701c450c87069c37337478a8ccb1d3a15cc70d50c18a863b345a250bf9e2a3a9464f8ca90d9d42f678789c5216142ce78a8ea5216542ee4bb877702a942e6006832302de42de79a8de10656028c5ed50b59e6a37841958b6717b542ce5288e9b0d9d42c675e8a2d1eb638ea857d09b1eba38ea7c0c4471f0238ea856cf0b02a942ae74f86d4a1533c946db8db11fda2ff47cccf9904c9429e7838ccd0d4e071a852cacf1255428e17c87aca14307a44f28b46a13f36bc3b0817f143d427613490491285426e6d88db30519426655d9052a12f3bbc2ad8de7150142561d38c3b1b95424e784897ea123072c5c04ffb9e2a36bc50f4e5f886628aa801c3c720060a540e28375005a1cfc5478e5f11d639447fd508f98964072846c4a911660eca845c46107a9422680a89d69f1b36740e49068a0ab3c546d78be31f1a4152843cf151b5e181c051832b0c962f6c842cfbd0019420e2c18f3f0ec94206170907f9cb230e283ecaa71d6e10d442f800308760e9c5d683231662042c13289d701e23fb4056828d1e4607847f04e2199ca3882829cf151b5e17ec2ad9052a0f7368c6af8d61039241a42158c39074e14bc4ca8c471d5a1cbc7c4504b83d2412a803c53d200e10b2835cf1120d541e623080d4a0ef3adc553879aa02734048094e138b1a140439889e71c253d3654588370a4e1ae47a650759e3a0a3a839c99316ed41c643682d2a0df233409f4e1f9c3e191a836ca570c8d41a66d79068a0d726f44c250699e2a287a833cdb11b6621d2708cf250879383617c8e0d1e823842832cce51c42109c3ec85390c8e0f1c8098e1ea0c737242b3904904d141867928c42a0bf18fc111505d8bc624aa82dce490c8d3ffe7ff834ea0b33cdc46c50578e32256c15a500fa01e2a2a82acbe30c15414e3058f8d9f1a1d82828ca3f12661942827c0cb0a1a38343d65025906e149c812504d91463b5a7f8c7190af620a4185808b01a2305c44c89f914ce2bfc7f881950d3a0d3429780e11fa9412e1c680669fab16b46cb816ca06b3c9481a4fcd8cca3f327e5c20f1f95395e72b874e9ca70bbc7294e219faa3882801d003065d4006800878aa0933f542fb4fe98fa610cc14f4f4b9b8a37247a54e0f8c2e383a81bd03714f13d366728f4c9e8f3f546728f469f2f09c437885530862245c4d384b10c1e3e5c7f48379113e1ac4352834f1f0638d47215047869e4116352889ea08710cc34e50419dce368c3cd8a2d207f275c81ec5af000540ee27c8461095d3ffe2538ffe9c573f546e28dc91c5540e64fc85129fbb3f7427c503791ce279c46e503599ee33ec002503381e240c60c1843aa05f2ce431583af0d0a2034057502d9e463f827cbcf971ca540ae2ac871f04e940a621987d2a02734146f58ded0a1a239c8098a8aa04f23745d28a79140d409635c8a8aa047185c280873113ce3842707c5010e62279c707502197be0b4c134501f86461ec280ecf1d10f13efe5a88fbea03710cc5b5501991fe25ea80bc37910653efe75f8f0313ea3efa7ccc97111053fd64148ff49f47394c7d18e331f32245280ac3231761404e7a086b90e62149c2c68836a02321b445c500f8a4e1ae27cace5305de2ffc3698f9501f93e4e7c98b40a01b3bbc5404f999f123e642164f899d7a3e227e8ce570e9e3f42805c46106e140261bc818500ee1c9a803c18500ee2c1a70ccf111c31385e793814e9a372ed45fa4d179a2e346c70cc4d1114e38640bb8e16a00b3c9c1305003986a0d94800c1af1fab3f5472b83189fe303444fc8ff114cd3ffe38c81610af63ff641488ea9fcf3f9c3934ffb9052129c7fcc7190af53fde7268a1b00913fd6185808a9fe72cc44c74ff18e322bfc2bd819510523fb4185834d01153fbe31f880a9fdb) (q (ReplayFast.packedGroup 6 0x3d3459c899f17ea233453389f901a209c43788933147d449e6d68c391b5e0f6c7a04fdb9fb6227c51f82710d4a1bc48938e151c4e24cc164816b0ca2391429e900904113e1675e8f0f058e3e12872cde1153d389e51f8e27126643944b1514b9872452621988eca28f11c4185514594d6332c8595143926e3f528a0c2d506da3f1a89fc5db14ce21f4466513d9cea31ac0078e64a277048c0998154a27335646ad8e3b215e3e764298fc99d5a11844ca4c4f9e3e051a879c78706ba157c8798c4f18963f22879cf9d21e5424648b89a70962424289bc3751c43071414a80f51c42109a7e6cfcd147d44d621385389fb728fc7ed8e3ca2672034898c0af225f1a1471cc62b219f1ef462ccc59098e433a801c1991c93392468490029c93404c7244c59809e227c2428c589f4f3e9c44f86a51a5a0d3a896d12d1a3e38e27d3d12d1a3e3e9a896cd2b0411316686b834ea08b20dc811858c9c2b3e0c1a74e359c6a411470a4e359a520d3a705ce0b1a3a38e687985831c7138567058d1d1f4d382e69382089c5b38b47054e319c6238546268c5100e541966808d0920c943e689590f90d6144ae8958e3518b2312c894512b98a644945dc512997f63872893cd2f069d435e69790d6a24b4494893810715f610e2893d127146227cc083512780022c6421c5125a24a449c000873b0871449e5188405020d449608381c10871448e39b82fb135244866648f0f19562c9c74986d4a23f3cc41d2899312b1447679c833a9c473e0c1648d2d1a521fe45eb8add1c462ee288dcd2321e638e46978583041144667988b749e833c543b04fc79a5e435c44f804f0f7a18ac34280af101a35747e383c7075e2ce47a6858d1e82239c67f850d22321cc27b2cdb51b623d927a0cf410e62340428651199e8234144734fc79aae34bc681850d21ae227c02787bd0c561a14057880d1a0e28fc4738fc71e822ce4398858d1e993f1e6ae8d5b1ab2267c1d78bf5078e2334640820914ce1d944fc80d11f8d445e78f868ea20b3c946db8db102f23bf44db51139a92357475e8f072226140c6068a2310a630f41d38bad0dca1a5c6cc8df31bdd444e2b590c69f2b258439790c79e1e3af478390c7144538a66908d271c3a0b246958bb917ae35f47148f950b5610b47c489149f3f36b4783801315421da41b4805aa2131df42184e4f989a312c407838705b6321a715cf1115ad389679d88c09c5f38bc1994f3f9a863514383509d9b86371c84e84809ea33c2c1704f5599ce39d47428f549f47348c1a786a5113e3c2c69082091f2e3e8c56d842c9c7b0514209851f02d6359c71e8d210412359c6b28d631aba160c7a88f3f1c4938f67228e3ca1eb34bc1a7816111d643d46728e2aa1eb43d441450ff9afa35ec1258ee90ca93f2e08b8fca9fc33c8c51c8fe09c8f352c6f08dad0fc208341e991079fe608b2812cc8905153d0e4658ecb16ed38562098e3f0a3e17140b584d71c2a2b72877cbd70df944460e88cf1059d3d565108e83044a399430c83669c7f312c6298c5918f231fc5fd8e371c3a38fc35882c91ab23d5271fcc7918fe38fc19950f7970e224c66150638db2172a881c5cb0db2268a720cf110ded39368178d271b3639347208a3f022e2d0407e86d317fe234c7ca8145085a38548818add1c45440e6908d271c3a0b246958bb917ae1ac45d08e411c5216ac6ce888f031a2f0c72691031256418c2138ded222a0f1c29c84a70e3215ec6cf90f70fba44446c08d7d1b3636846628a3f21de045c0688b411f9627e460b80fd14ce1b4c4668bff17ea234c5da8f43028a191c7e88833204a25ec8838e0d1d1a3a847498e9f0196089c48a881102960e942cf80d50a2a0e9c5d68afd0ce60844196833b1daa442c72387651ad243fc44c8c6703a23ea2885c9bd09dd440e6cf8d2b1a4e348470e90f70fba0b246ce8d9b198a3a9451f8f95022e10b45a08cab1d3203f43698bff11a6051470a8add1c462ee45eb86b122061b3c06186d49c8337b47208d2f069e227c35280d113f2299c4668bf5176a442c3234e419a120f1a726ce4d0de237b40b58a3f1266194429e818500ee1c9c4b18e41078e05ac28f8413028a39343788d2f069e36746cd8a3f1c5224cc44f8acf0ca21a94495853d01a206144fc807714ce2c1c2168e99198a366c0c688cd17ea2ed43238da11c9e3f44883897aa217339471551119c9a1bc4697834f1a42349c70e8d2b1b3a366c6d08d9f1bda3cec1b6902f086e44443ee8a3f21ee24cc0b586511c5214f444f81850d4a01dc068872713f2258c5338e41119a0f1c5fa8bb50c8e393c8128fd112f63834065910b22113d2e4cf8bf4a05f34bc1a78ded19ca34248118a8b078e28fc2c68fcd106e131c29384850d721ef47a5902ea2232f0c697834f1b3a366c662911119ca38aa888c64722222fd44668a6713f20344352889f1f3d39366848e4c9f3f34846938e1d059234ac697834f1f3e2ee45eb86b11bda28fc8898d2f069e348488251159c9628fc889cfdb028944466f68bb51a120f1a882ce4b078e2ed45fa88cd14ce27e406886a521de227c4958f95220a10b2887c8cd14cd443665582a2a21333dc67c91091809442e5448e2aa2133a8474e842d12562b3c7ca4e0d9c1a1eb2883ccab1802166c71551059d4a3a6403a91038ac2136471b51019026) (ReplayFast.packedGroup 6 0x34290eca450ca1486e0a28412a433147c0b54e5397fe394a716c5ed1c593e3656e8e2d89ae38b27aacf070fa614bc009864e9f3f3cd47cf4fb79e4a3eda857cf1b215d43ae7aa90eaa1333cbc84c50539e5e414a7b6cd9d1ed93dfe7838f7e9efb3c1c7be50239e1e408a854cf2f215141ce78590729eef3c1c7bb51599d524562840cf0b1daa3b348408f8ca1773c2c85d50cb9e0e432a7d4cf071f5142de6d090b6a42f3c4474d82550c921bda90acf2f17f941de7859076a4273c9c53f52119e4e25ba907cf270d3148367928004a4173ca407552099e5214b2903cf3517b5481679a886aa4073cd43fe52019e6a12428ffcf2f07d53c7e78f837ca3fb3c7c2c251fb9e3e25928fccf1f14e547de7858b8ea3eb3ca419051f39e6215e28f8cf070c9d47be7838b3ea3db3c1c3b451eb9e0e288a8f4ccc7155d479e7988798a3cb3c8436d51e39e620dca8f0cf3b16d9477e64589cea3bb3c1c4ec51db9e4e00928eccf111521475e78886a8a3ab3c2c4bb51d39e4a17628e8ceed0475473e79c891aa39b3c944db51cb9e4a064a8e4cf250785471e7978816a38b3cbc4ee51c39e1613ba8e0cf0b015946fe797860aa37b3cbc5fe51bb9e4e297a8dccf2708c546de793867ca36b3c9c09b51b39e4e09128d8cf1b094146be78d8beca35b3c6c14651ab9e36019a8d4cf0b0f35469e78d86c298af315c2ae51a59e7230128d1cd8101c9468678882c2a33f3c440cf519d9e7613a28cdcf310c49466679889f0a32f3ce43b651959e72040a8c9cf290ead46467978c1aa31f3c2c0aa518d9e5e09428c5cf2f0d1146267978474a30f3c9410d51859e720fba8c1cf391039460678d80aaa2ff3c6c5b9517d9e360b728bdce8f140945e678f8524a2ef3cd409351759e6a19c28b9cf3b154945c67978030a2df3c1c172516d9e361c528b5cf1b118d45a66738a20a1573c1c580513d98ae274271fcc8b142538c67838604a2cf3c1c38d51659e0e071a8b0cf21144d455e78f874aa1c33c7c18a4e439e3e23ea80fcebf011d3d8678d88749c6f3cd402d50db9e0e0832707cd0d1821455675291549c2b36e47958ad8a117322c2f08ee309ea07247c689cf211610aa7a0cdaf1e8138366dd8f2d11e143566d490d4a04b3374812510d9e1e4432834cee320d1419e78d9066a1373c6c84d509f9e2a427a68bcf111a2d3e267878f889cab3c5472a4fed9e4a3fb2860cf3921813ec67858f429d77353c75d4e659cea3992753cea71f61434e79c90d2a1f73c2c87d4e899e4a28cc744865899733cd465c4fab99b63eaa7b9cdaf1ee543166d290c4a1cf3b8c7c65125a24a12aa84ecdaf1dc63d027a3cf47213a191c87382b49fa33cd41e94f4d9e62300281dcf1f172e2b3412c874aa04732ac74f8c009c9734bc1048d631ca2129c38c857b1b8e348c6e18e4b219e408c7a3903b0c8e0a948738bb5056a2fd484e88cd1132299c205503ba25e433c66787a51e0e36cc6da85471e8e191c8738bb517ea23341718a670816226467888d72076370c0ac848122662ed45fa88cd14ce27e406883af1672333c79a8f4d1b8e3cc45c982691fa2383479a8f3b05aa19c45c980caa0773f3c81d8f3310ee3cac52582b5032a16148af84f918de11844298b3e9c970f1c51f8cdf19c6392c1bc872700ee061429e86511c2a24cc2c686f11c1e09c42a380d1182e226467888d70356082c24090db04d140ee79a8f2f1b6636d43388fcf1e763ccc43b82b502d2161481d83eaa12f3c1c6da8db10f4a3dfa7cbc19515fe299a84ec877199e259c79a8a2f1ac6371c6788fcf024e09a40ac8f3b213a191c7cb80d113f2299c4668bf5176a34241e34f979b8605642408b930a163cc467889671e6a24742a38f071ac634bc1048db51b623f441e38f9719c2337c671842d165223ec6d281e71e0a3dfc0d54fd1a26644bc69782091b6e36c41d78bb516722fd47a6812f21b60b8c57586511fa214f47cb8185085a383403b80cb0e4e3be47748379212e38dc0ca8a4b10e23d847f650979a1636d46d88f7b212e407c29150e79c72358c72884a70e3234bc1048d23027e256c46689f917ea03445da8271147e0f1c378893321ce392a71bd0cf18b225ec6b18d231c960f1c71186b1191638dc72184130a3e05ac24790e12046151c7a38647176a2fd44668a6713f2102c2899157011631b4481915ea04744cc1d78b391e9a408c2c650e1a26625ec6b18d231c960f1c1d78b391e9a163481190cf1c46104c28f85ab1b3e3c1c721816b091e43848b08915199e358c6918e4b078e459471186b1191638dc481833f02023c6c7378f251e0e390c209851f02d6123c8708d9f1b6636c48b3818d00fa38c471f87f7227a10b414d8cab03ea42aa8b3c769002610cc3e9828d1e5216d40658ea919f6086a8b2c8990816299c4668bf5176a3d1c32351638b5e1ca28b0c1011e363c1c6d98db1079e264c3b48f5d0519457e6788b3d11ae13728aec46f1d5d456e78587690026113421985af0c061b445bb8d7313b945667928b3d0ada310a8abcf071132379c1dc90e11eed455678a807505d61b3a8a9cf691fa945467988958a20b3adc8824fb79b6e36c477190691d6e111c7db85d8a29f388c3588d2f1c6e0de4104514d9e222612804cdad0fc2352c71d4e459e22167a713cdad1e0e137c1b487689c2b)))) (q (q (ReplayFast.packedGroup 6 0x4ee64ce91e8a76f1f5c8f453b58ea2468a9d9cc890ce647429d8cc89128247429d7cc89025a47429d6cc890aca47427a1cf0b115617847a150b59356368485a50a19d7a3c3c2f590a0a7573544784838ea127354484953a99aa23c240af53a79e6e1cb29d2cf3705e94e8e79b81d2a7433c646d98304a73f3c646d981e4a73b32ac7878886a73732ac7878c009f0f336478a8f86a7333cb46dd80daa72f3c640ad53959e2e044280ecce3203941d66719074a727337c795863aa723337c7958b2ca71f337c7958418a71b3c64135538b9e5a33842f253899e2623429c3cf2b1b721be2639cf0918e628ea9c2cf0918e60d2a9c1cf0918e604329c0cea51e2a01d29bfcea51e2a12b29beccab1e1e30029bdccab1e1e1b529bccea51e2a0a729bbcea51e2a1b3a9bacf3716194dce6be8f0d11194dc67868a709e473c8c6de865ca6df36cc78c8738a6db3c546d7864aa6d73c546d78b3aa6d33c4c14c53679e2a36bc10253659e6611629b1cf2d1b761d129b0cf2d1b76146a9afcf051a8618329aecebd1e1e28b27dccf0f1f714d6e75e8f0f168d3eb67878ebd1f594d667878ebd06794d5e7878ebd0ca94d567958db905894d4e7958db903414d466dc8f2b11513c766da8f1d1b7e24329a7cdb51e3a36fc193534d80e6171455a87f91f193aee7398971113a3aea87fcf0f1b4e43fa779cf171b623bca77bcf171b623bda778cf171b623bc277acf171b623bd2847cce3211d4d2e66388b3037e23129a4ccc70dd21c4c4625347998e2be4462501f99ce16bc377901ea68b339c21982b9203d4d0e67389711136407a9a0cce7032e407a801ca3f044e400c3be88549f9728fc7e58226a21328fc80191089fd710b47f584b10c1d394e2168e5301fa1b4a80bc209202e1d92841d083041142468488208a67f08241bc8412a67b08242c18634a6770ccc48a87490b5538ce199891511ea38ca99cc3330e9205aa800c4810092250c50d513589020f1c8009134a66f1204024900110913f5e7eb84809fbf3f7c2405131878e176c8988bb500d93f361e385672269346e68d83c6a26744cc1d783c69c73065415a8e3915fe04fa897d12f05c60652710ce210f3a0ad2837c2b520de38e2876c34f125643b47e64ffd869e3ff40b053358eca0514419533380721d92998c50d01961cc44b55037a06e1432851d0a3019544de43e85daa28f22640459137228d4cbe44c808b18b2305c289532d9132305c06850cfa19e102c44c5039811640e462c5071951641c41344e57951625ec72b86b8a0234044545532b95d609a2824d04904d14ca6024856710914c9e0248a57143539264bd8a0701c54176724905c998722cc3738cc2a27b22cc5f0913c9ccb22cc2b48e64a64b22cc4cd532391661312990c8b317dd4c7e45989a89d171b642298e8a98ab1b6405f8c54a63b1b640988e64a6371b6401453198db2202298bc6d901194c5636c8302a6271b641584def830626d46f7504d830641326ccc1830b1e3662988c1830f914c3e0c18c44a61b060c3a0530b83061ffa984c5af0f7605726e5c5af0456372a983c5af029a366262bc5af16ba315a756c5af12123ab2982c5af02554c0e2d78716a60316bc50a52ff8b5e11a297ec5af008d4bee2d783d8a5f316bc44252f78b5e147297ac5af0a454bce219844b1b953b5e21980931dad4bc6219878518ad4bbe21980ed1d594bb621983f2a5d710cc16f52e98866283a973c43312494b962198308a5c710cc06e52e181f2125c89e52df81f20d9c73252dd81f2078a96dc0f9052d4b665bd8ac719854b5e5bd85fea5ab2dec23552d396f60b32968cb7b17a54b3e5bd87dea59b2dec1db52cb8cc20afc76b52c98cc225b46cc4d698cc219146b452c78cc2135462b52c58cc207ec75652c38cc22c7a707c4610046383a960c4610dca37ba95fc4610b3a05728efc46107aa477a95ec461122235a295dc4611272315a95cc4610c294ade2308238a56b11840f752b388c2042a958c46116694abe2308822a55b11842e152ab88c21742954c4610a2138fe3d984231c7d321e3d982db190d4a9e3d983d722794a963d989bea5471ecc5c452a18f66105294fc7b315594a763d987b8a5371ecc39052998f66130294bc7b30bd14a563d9867aa5271ecc3d352918dd2005c745528f8dd21c44643528d8dd21ebc62a50258dd22aac812528b8dd2296473252898dd2309a943c6e912414a1637487faa5071ba45a95281922a147c2d5527f922a2e8471950f397721f7424781a4a1df2ee43ee90ef21e549f64b88ac51bdd49ee4b880111b9549e64b88b571dad49de4b886971b3149d64b8832d1ad149ce4b887cf1d5949c64b889c2a4df25c42a6526d92e207f2935c9710fd93a9e4308ea6a4d308cc7455267877a3a2a932c2af1985498e2e98cc2a4c330bc71f525f88ae38fa92ecabf1c7d496e0be9024a4b316e48125257932e409292ac6df2049494e57a8c86a4a306f4643524f80ba44f2926c4b72279492e4a28e64a49319d4732524780fa3992922c56f1c1d490e0c88deea4830f046f7523f8bae37ba91ec0cd02b948ee5208dcaa4731dfc76b523789963b5a91aca7d1b3148ce24991dea4632f748ef522f840235a2916cb371ad148ae04d8c56a4530d6c62b52278eb23ab2912ca071749488e5ef88b8a44308f459c521f93f2) (q (ReplayFast.packedGroup 6 0x4e049bf8e8d1d223a6c7898fcb270a49fc4de8adb1f46515c21a903d1e3241e44eb8cfb19f245348eb900f1d8a376c99591c120da3ca45c69213226151c673684d90e5e366c7878c631cea3a948ee916f162a25cc9bf83b30b8e268c7328cc32512409498a8ced1a264d2c40f938f1452216c9f5927f1dce2b6c7d185e1086a40f483c89d719fa4a447488fcb07d245347628f50a8b738bc6ab90830ac229ac0b1937f076643c48ee545fa8be318c2b08a6b02c64dfca2d83b2a8bf420c6ab8e2f09b23e4c7298e9927020ecc98f945ea8df0fa48a6546d9f123b1421a946ba0f24532a34cd9b0e5e3b9c56d9467a6ba519681f8f50a7db4cfc9f654639d324deaa30d10f20de055c81c545fa1e251769bd88e123b9516e87891dca8b3264c1438f972071510e78e8fd4a7d73a6c8c754579f461784a26d2bb08695156a2a8bc328995156a2a8f531f263f64a2b8fd927d23d4c99e93eb2436355c7cd8c652266510c822900f2849515e5359334a8ab4dfc9f48f931fb1514e3538f8ca8a34774470944f9d324dea83ec34d20f951367c98fd91ea64cf49f59133208a403ca12544b83ea4deaa24cc7d23ba47dc63182031f19511e6a693c4a43b3d4c90e8fe5288a355c80b5445a67e3e6a9f4d21b1ea6158426c93e8a88733345e1888f2883477458a937ea87f3fe490f932d287650a47cb543d9786063474c937901864deaa1dcff9243e4cb40078f96a87307d49265437a6663e6aa18d33f286150d66cd8ee91f5950ce841933d18ea38baa18ce3322ba49faa17cd9f1dd23e12a16d21918424ccc63a9338a8573134628935f97f64d328aecc75202d44ce7a59133221e509e90f8fda9d1f3e4c729542998d639c492351e9a21e41bc867825920714be670784af238948e66b58d571bf236546c68db91b0235ec6908dc51dca48e47a0884b1872417c938927d24f24b9472c91491dfa181c75392f91b72504449b91e92852403c8228a2f067e1f940c68de11cae333c6848ee51bf236e46c692391e82212c93e8c392292181c7538d811ad636546bd92791dfa3a3c006903d1aae331c79593f91ea634bc6e48d7d1b8a339467d8cf919fa41247eb8d1b221e44bc90f90471f263f2c7ec9335284e257c729935d26ae0e6479890390cf2184c8c38fcf1d060c0471551e99b9237148248ce520014be69e4935306564be41d291c3275209e453b9244a5f33b946fc8d6b1b1a355c7768d5d1b0235ec6be8d7f1a423714400893725f23b946fc8d971b1a35746908dc5100224dc7a0800d1096433481e8fbd25ee47a493e90ff065624648ae52f99e820034425905f1f7a4be497d91e924fa49e419586070e0e4d7c4448a972406222c92254299b725094a084ea79b0235f40a58e44a84f34bc68d910f243e411c6c08d7d284e3cdc53b814b22623f2c110895f1d4d509e72291211f953a9e5938e18a4733b946b58df91b2a331c6dc94111e5636046bd8f3b0f1e4b0491c8e8f1d4e403ca124e138c2e384aa12cdc91b8a508e6729421a6563f7a753c837208a3a9ca0fcf451a0a3d228aece3b22ba480aa0ed0492651506e8078f93208a394c0c69120a833486ca0bcf931fb14fe6690912b27f23134628934ca82b4c9c6e4932aa82748846e49070a82334847a59133221e4454a07d21f280950360098e5910a64aa475a8d571ea24f94a00540b92f246eaa04cf03011219ac8e553e399c6337c9f1932ca317337c670918d10c6462a9f6d27f1c66355c80b5407990632049f5940718f6355c7178d5f19064cf49f593eca80f4fe4841540584e2411c37894039fce4f72a00ceb523514ffe71193f924f54fde63d8e2f27ee320c64093331f36388c9fc8ffd202e1bc47f353fd9fca3ff49f94d039a9e35447a84d079a0e340c9fdd0a3209e37a47a453f99a564fb2692d05d20a23f946408c7b1ea64fac7ec8f93214a43d49edd3db202d43be8778d250fba1fe40d24d259a3e349470e53f7a212258c8488fe527eb43d49f9c6f120a14fc62c085e123d6396c7a853ef9d6a36946a68f89217a217c38093c4a7db3e947a753eb9ea6320463d921b27d34f6499a53e79dc24d729f2cb9527514f8e0d58cc115c94f867708d9b05ee0b9c9efd35d1eae437a9eecc8118f6453a9edd33f27b3355c7cd53d785363cf29ead3d51906320463d933f202e35846af8d5722523e6c7d253d5990631ec7a98e2f27a7356c6ac8fa522514f466a5881b1c753efe6d18da9200e382c89690f32251456e797915aa0fb3c6c792907c9ee332247768f70a0833c3c75e90409ebf3c546d78f5e9e7b2fec0398f3c9cbb36947858e5ca1671bfc7838cd7216642344ec50c99b4a3c3c86450b19b4a3c3c85850559b563cbc82a507b9e1e3b8483d4ce799ce37747df4f8d80e6171455a8bb9091e3e32716c0730b8a2ad43ee80571c59442e7858edd221542f66d28ee721794f3e7528f1508f21b3a843cf351b42421a825c5eb1e36412a7ddcf071bc23eea7c5cddf1b423e2a806cd0b03062e2c80651e98b5e0eac8f4517b886630948bd51d1991219841b191d0a2d3118429491a29cef39dc374884d22d14f3668589710b2240329e5c971106a45ea9e4c9710b7e47a29e3c9711202468a9e2cc8912e229548e853c39cee08548b453c19a16030480653bf9a161ec480653bd84b645ea9ddc03b22f5) (ReplayFast.packedGroup 6 0x34bc80794f9208a443c5e1921f04e21bc482894bb1fca4514a9cd33f2501503e3ec84a721ae41bc82b940ea9e336cc6da80b729e154de6658e9b270143966a58db51b621f848725535836a49f2a99ce6727d60aa4822900f284554c66f09472aa5f52dc0b1888f22cd54b6737890324a954ae35390caaa533bf40a9930f232953762d99060aa4b3574a924d259c4634bc9ee94451aba346a82ed0d71c4641748528d2504e2487c8878d1b1aba5372a86d4f92a1a4142a93d4f7184234bc90c9339267e35746ab8fe526665496640950eaa472a9c7cb55219d3e463aa8fd36d1eae523a833c683206740cc833514ba296475aa8ece692a3731aca4b5519840643eaa52d4a5229d545e101829aaa2b44b47f255139bd24e1a7c7d2031f1e523a87ec75f21f954466b1950f9a364144a86d10f0de2487c138550b9e5619ac92a8e6f225d52f6697921920a252f2a84cff3240d53fe88d8db31b6246b48d38bd51e6253faa70cbc319ae3194a709380aa0f3cac33592551cde3e5aa82c7c71ede47ea86cd423299e53e488790d8aa0711bc8d355019b6a36c47ea90cea9ff401c74c937ca9fb223c66b8c6702c64772a7dced5232953e668490131a3553de6979109212153d690f94f39a36443aa78c75f23f953be310846514c24fea718cdb31b6240cc8d84cb790ee45da8b3d167196e38c2a76cc6522dd53ae65d9254a9d31d4ca7254e79fe648baa72ce6718da4952a71ce69053553867419254a9bf4e046689051200d500e7118f531a5e536aa6ed4dd1ac6500c68d54dd9c463d4c69790511fca536e80b8c75288933fe82790a319fe3d22a6ccc2126764a04a6bcc752665408e6649022a99331b45d39254a9ab332c535937ea9a33d247a254d3a1ae388c69793dd267e453c94094d31e5204cc5b294d12846435c80790451786535480790451786063472884a71ff2446c6d98db71b62487c7fa8f971fda2a0c80a94c90b521fdc8d38f312046401c8a2912ca993487c8079045145e3fe46d98db1213646c42e6853f09663cc4a64932ca9ab09c48a290a4a9a7527ca0e900f1a3641148878bc3243e09c48a290a4a9a3533c9ee90d71a36443c90f827119964292a67cdc71b8652b2a66cdb51b6237844c654cb9b6636c48d885a9234d532672b905719e2531e43b8fcea98b058c8b34fdd9fba47f2819d03326b1530e81888f8a97f3424a5f54c1a01e41144478cd722dd52fe6ae9045201e414482d8fc38de2346c7e18270a97b3f9499f54bb9a5e355c7118f53202e41447f254b99b6a36c46f089ab131952de6968f831a4652d68798c4d18a2314c71654b39cd2525aa58d33f20a23f92a57cce520924002a56cce5295741247eb541d9b8e5072a54c35710ee45e286cd21f21b24142a53ce51094e435c8978f97281f503c68d54a5999a058c8b354a3999a058c8555423a936371c6e19422a9431c247e3549fa936371c9959326a93b33542859174a937435c7a59133221e503aa4ccdb71b623c048e954978c9a491a8b4ce7922d152569e28c3d23d5524e8fb9491a62a268aa47c2f726ad52366f28089203d522e6b08d5f24e552266e08fd6a90f39ac8ea548599aa33648969006a9072fec0399125258952067749356a3b7223c666926312e645929bad1d1288937de611919e9b2b1e948f553d98c0e4db2a3dcd5b1ab23ab29e9d28127a638caa3ecb0f26ad4e8623c9378a76f480c72b512da0ba4142a3fcd971b1a3b9c4e28e3b002639646818d8d1dce27146cb8e3b00263de49ac8dcd1ece17249758c3d24e23e5485882f7281a43344298a5b08ba2c3c33b8d7d28fe36d4694912d276e37346fc8df31bbe46fc1d2899322314ede9db8ae70d064e8478393511d6e011472e53a1a3fe36ec9d085a725794e8695a8f6f255e51e49d0512d9a5236347738f7926b237349748e59257244b46f68de9257a4edc573824b0d0651f47d883c928f544b66da8f6f1b6647f46db8d291b6236347738f7926b2373472f92eb25d240a472c92b9256a402c95792a9225a4f646e692eb256a36546c88d63258237dc6ef91a31dae10248ef936300c22f9c88c53d9a7ca3d449ec93b704964dd46db8db504961a0c8ed512d9ede47f46e692b9256a402c95792a91dce3ec48d491ad1daa44b46b183c9258241646f98ddf223a4462896cdcd26c24ea4896937504964f649e4547f9b1a3b9c7bc93591b9a4252a3ccd63258151f695c947d1d6e1024a3c9192a8fb3d445ca947b9ae64e9492254798f86477a8d1ce7908660c6c8d153d99bd648b2896cc4f26de46d28edceb70812464c8ed897523fa4d828edcc4f26de476a9d0d1bf23fe0f749cc93a123f9382e88d8e0b225a49ca7cecfd91ca6446c705912d1dce27147ca90b11c7635f47ce5477a43651dc9fc8f5325024cd45b093d8a8ef4cf4841927f1aae2d8471754759b421d7c71b54738ebe481a909c2c715b64a048775471a072443c3ec8d1b094e3f6c7fc8ff4a8b7405c7174fc5a67a420c6ab8e2e98b33164007864d1f89398e7318c58a8bf374c0c58b8d274551b63f881d515b63b9c6cd946907d251b2a2ace35208e43e4876945528563e9c7d28e1d22524fe4a2f8f931fb1517e6319047267a517c99e8c63208e516c3978d9b1e1e4cf4a038c491fb631d426c908309ea51c4447880f10fe411494c92a3259e))) (q (ReplayFast.packedGroup 6 0x2a7c5c188f9281e3fcca3955b3911e533c6ae90d707fe19fc2b993fb2b660fb4a07898322cd435e3ec84a71ff2435c99690cf280a53caa5dd4bb1e76533c6ab905d1c463d4c697942321b2403c7f29045202e2f0ca6a54bba99e4174a11900f208a52ec72b8cf1298225443958ce0a98333946e390492936370c80094232976395c86c8fe5299e4174a6094cf20ba508ca5d8e5719b2403c822888f1912549c68394b6a983403c8228bc3106e533cab9953aa9773574a678d091a36443c90f82710de2371c82490d928463394644952720ba526c6e194bb200253047908b0b0d2252dca078d492ac553066728dc72092526c6e194cf20ba508c86c8d5d1a12346c887921f04e21bc4a5d90011fca403c8228c892a4e5304a5b9581229e3d94a695581a01e411441b94cf2b0254eaa60cc67298152ee80790451fca533ca5d8f2129fa56eca9d54fd9aae34bc7118f531fca405c8079045299e3224a9394fd296d52eea678c892a4e52ec6ab8d2f1c463d4ca7e9016a97752dcaa394baab5727149f74e89967a3a22683c1d118ce45ba8b8c9932359338666c8bc3145e4dfc0ef9176aae7367c66c8d571912533c7118f5322363f646978d25202e443ca928a6b29aa487c9bb8247027227b41388e8d1d223a649fd86f11f66401c1d282f7138a50048c5d03f1f113216a929016a9a72d243f08d4d1aae3574a678e231ea634bc80b94d3190a46327b2cd5d299e3cac2d98f651d72529aa69ce231a5e4cfc9408c891aba533ca69813316b6529a8a7cd5d299e3ad47b28b5b294e1f846d68d5719121f642538ff929ee2d248a78b491aba533c75a8f6516b6529c2698fc71e561f846d68de11a9a558c195940f240e0d5c1ce918d1ece19e480483cf28cd453e8a793331fca41443788271243e443c68d918b1e5255ca7b2cd4d2aaa3d92ad3d5a7294d519e3ec84a71ff2435c7fa940528e132161ab9563281d56066a48da12212355c6448d5d299e1f642538ff929ee06345e18b492b0224742a38d5d299e1f642538ff90dae14fca078c8528cd5606ab1940f28ce1bc4138921f221e349468d958119c2320466f918b1c7645c49998f29187a15cc8578f631a0e56ac7fa54679b42519c8288fe4a8cf2f0c75a8ccb1aae388c7a9911b1fb234bc80b905114d6034c1ab937724ba3a347488e991e123ecc80382f7138a519aa5dd4cf1aba352448c9563281e332c6ab94f71c462f0c48e94bb123a151ca678d5d1a922464ab1940f0fb2129c7fc9567190a56eaa5dd03b1fca5494a5d93330de24a041388e9b243e4ddc88781df162a346c6708ce31c8540ee7118f531a5e4cfc80b9145250132163788271243e3fd48878d1b19c2320c6428ce327c640ec326829aab772f0c8288d491996355c7118f5322363f646978fe5202e29ac9bb8e911d323eccadd90069c632f5471855c99d6a0e947b855c7a936446c6e38dc3079e2714a38900719a23a649be95c5a0921edc80055c39d923662ae0c2e721bd53b6711921929da3e6aa50c78f294156fe0da80a31f8d56f640d91eea173003497a8da91a9642e2addc2f7217952663c19498ab7328648fe55b79b3a36d46d88de1153e56d618988f920be3fcc9b58947240d56ce6a68db51b6236846f08a9f11f23fcc903832b1f8e3be4269900cab6343348f555af9ed64272acfce59280156ae7118b650cf256ac94055099b4237843f090e51eee23e41b49508a1bb3c0486e878325ea4efa85cc7e11eca42e4acf55ad809a44847d955aba20a3e5aad4ceb91f2d569e75c8b5b2b3656968e88592aae735247118d2f1a4619e40998ff52ae64a02ad1cf6b276156864c190aaab3f134c7e3559d86ae4632acdcdb71b623ae477e91ccaa0b3f540b487252a0956666cf87a50b4e47bc8e295979ece1722a76d4b719b60744a765595a96e0bccac65593808a3c049e04f99a37e3e647f65591ab22164c2e491cd238a3c042d39240ab233f647b38fef23da442c4e2958faa923ecaa96cc6d2a595636a5b8ccd2b1753b4a5b55899cb638eaac3cff3216956167ac936aab0745447e852f982964be28adc9191b5a3c1c3d2915aab03332c4e28feb2aff3a64abed44f01864ddaabdc9372286557c1895579967a45faabbd20306d247baabace05238955ce1e79138aae328bc0c68fcf06024e72ab7d05b1ca2129c7fc900f208a28bc6e38dc3243e3fd482b8877209255747eb556d9ebe46faab5cdad1a463b947a09127001a4b8c7bc90cd1c7647bc757867704964d5aab4ceb9023a3dc2ab3c9191b5a55964c983cf215d558e6d694f1016e073c7b391eeaac3156c920555fa0be47447658f40aabb33bc0ac8fceaab74ddc58a91dcaab3319c179916ea9f753ec8d455578b3652aaa5ccd4d126e52e4aaad2f52759554e9b583590c0e3f1aaa8c4e30bf63f1aaa7caef16ce3f1aaa6cee11e81552e7a0936b1dc23ed4aa4d121200d551e49b8d4d1bc252e418988f923a23fcc76a90b5201a3f1aaa2cccd2a87058c8ee55039b6636c469183a52802540c8804e318d06264c7185517a0a21bc4138921f221e346c6f58ded2a2d55067908fd4aa7f254472b9422a84f503c82b9426aa2f188423294d099ff028c0da83db19fd548663f8c7d2a4243ec7349516a0cf14fc6d48ee120cd54f663f8c7d05525464a8e829aa0cf1fdc833553b9c46) (q (ReplayFast.packedGroup 6 0x371c6e195912ace447ca339569238a529c13c8b3d2262076c8bf54fda976554448c8d491b524dac7a086070ad63b347e391ef1bbe0d6486693bea9a7554449b956c9ecb52ec6d494cf223656441e790070a16519a8a7c29b03ea4e7428587b71cae5082ac0d569294d3e66711911b20ce0f3c803902325013d1eacd94a6ab2327148628e318cee47aaadccea111ca4df2a80d4bb2b7e552c88d54d798ca358ca678f211616435c5c194271a12346c88794d7001a10ac97a91632a0256e479594791c624952a6bc2a918ca52ec0e48d9d1c46439c86f92811d1a399c8c780d724a9549e69792192a4e535c99f8c7b2a223f92718c7831c613186050918e99072d948c74fc3a99e358c6ab8fc3296e56347f28c8318c154ce736864d1fbb399492c4e27a2fa0adc89854a59fca3224a5250b5a78a217a630cccd22de3184631829b0d4e459a9bfcce1234d51d666d94c4aa7f548480354278fb2129ca134d0783121a0c7e84cbb8cf2529aaa5cd9d2a963f62a85cdb31b8e36c46e190152606469c84d839923cd55eea5d95512af556e66d98db50e4a56e27bfcd7120e555eea5d8d9d1a9a36d46d8957aab6b3784a5d8dab1b6a36c4ada8fd4992f3c846a695b718ce223caa255b7ab6e52ea7c3d5a32139535ea7b921929ae549a670d01500193a067408e7f24c552eea67949b22363f647118d2f1b8e370c82e94bb19c2332c86b8ce528464364824900f29f23f94822910f267e500c5e1921f04e21bc47c38d9f0f4a352c64b94cf19c2435c7c38d4b297643647f294030f4a367ca11900f208a0cfc7118d2f288a20dca7c90131a0a340467e8cfb19ee41747528db51b620ee47bf91ef1e8a30f47a48f751faa3cac335950b294e32ec64a9267230e3a747948d0727f5325e8008c971e765424a9f4f87a846403c8228bc3111e52ec86c8fe52806388c6979445106e533c8098fc31b8e41246828d0119ca338486b905d293636cc6da8dc3296e3e1c7909475299e417471194bb1a5e43647f294452846403c822888f20263f0c7c38f21296e3194a7c940319c2435c6da8db126fe542c79d8fd5216a3dd472b88830172389c8ff5475a002386c40f89e317064fec72b9467281e11bc6f0875f0e4a3f74a3a4c97aa6e4e049408e8d1d223a647d98c97200d341e1b69598a6ff3194a67905d1996223c5e1937f162a4772718ce6f294d42d6a678ce121ae37846d08f2118ca31ec6b18d1b221e487c13886f12a224174665911b1fb236d46d88bc329723f5418987c711f23dd49618ff3110642d490391ff28f2251c52d875f1ae64034a078ecd1d8e0dfc8a694671f6638c49e74c9785ee56ce4e290c6a9c336e46dd91fea1af1f642538ff9265a3f6c86b4ce1a976533c82e949b1c4634bc6e38dc319ca3404682942321b24124809900f29f23f9441b9045221e4cfca2294031786487ca968271294e1bc46709423201e411444794bb21b23f94a018e231a5e511499f94cf20263f0c82e94e1299e508ca7c910f243e09c43789013201e411471194bb1a5e43647f294452a5a529c5e18d051a02500c99f905d22363f646db8db1199656cc7958c971a0e388c79482872a664a02683cfed0b263fbc68394cf29f2443c90f82710de2403c8228f3b2b223cec8079045106e533c6db8db112320a940808e5728ce04e47a3904f1e8a21c47a48fed0b4e3d8c44191c6ab231e946cf818d055234bc7f2933f1c4636dc6d8959125023a6c8568f291f31341ea9b938125023a4475b910b1f6556ce6658c6d1786446c7ec8e231b6e36c4a729255250239cc7418287279e4ddc7d98f13221626f40e18afd1ec63fb452594790f4a56caa70cf87296e3c8466b82f30292519ca70940e99c34004a648e731d06399c940911b1fb2332c70d93cf27f63ecc775910502f226f42c994c19fde470aad9c5a723bd3fa67948feca6a3441c7e84c8399065442718cd2f1fca4cfc711911b1d1a3a6474d90071c624a02713c169281d3e7e4e28dad28fe3e7c713935c9f1705a46b18db31b6a1c948fd88d516123dbc9388ff3095e3e2c93e8b67238a47fc24d93509c63369c71854ff9ec64412a70cd63299e54b4a53818d1c46126c0b490a91e565384a728f3b250247147f494fea9e73a6c9bb55738b365082a87cd632a1d3dee1dc8d631b6e36d46d88fed21522a0c82185a725ea3dec921552f920639bc812550fa7ba543aac3cdad0772352c6da8db10f4a3dfc8f78853045a561ca3c503b96ce2bbca6851719b6636c48b84f5b9eb64d72ac8cd63223636dc6d88eb7050e56427e1d4f718424ce4a5e8c7b1f8556367118d2f267e511490c958ca73315c49cc4f87a96e335cac5553b9e92428aa5ccdb91a36542a713ca5b0cee481c88391ec9f3f36847e08f79073a004c7cf8e27240d52eea67905d2936388c7a98d2f1b8e370c6ae8d572976435c6a694b919ca3404682942321b24124807953b1fca20dc8229017178629aca6a8f871e7604e480093fb126e40ec79095c89c870d5c43b80d31c8540eea678bc329723224a938d571c463d4c6978fe5202e40ecab9952ea973533c6ae90d71a9a3224a938d572936388c7a98d2f1b8e370c672942321b241248078e572a763f9441b90451d6a405c5e194b929aa400479d94f32a1256cca5b54f39e42533c86b8db51b6254246d08de1296e) (ReplayFast.packedGroup 6 0x535c05c9001284e52e4a8254a5a846578472b900f208a223c86c8fe51b8e412467294cf2936370ca0194a521b23f946978e231ea6405ca1195e11cae403c822888f03a251d2a52d0d7294a3c8440f957b20013a2633c8e88abc3578489c94cf21ae1f848725139abc234bc86c8fe5267e508c8079045202633f467b94cf1c46446c81591391aae511466e952d294e56d469294232026533c80790451c4643647f28d2f1aae5114a9694a72bc252ec6d58437267e20dc6e390491a0a340467c8ce519ee526c88d8dc3123214fc8009467174e5324a728e8325023b8c873800d109640f47b1910527f61e348c28f3111ca3e048034d25a846404ca67900f208a388c86c8fe51a5e355ca22952d294e57843d294bb039236ac99f8ee121be0034425842b219a47bc8f68d97138a421c940947929ca06d47808c96ab6b401c6558cc91f8656d289cd5e1299e508ca7c910f243e09c4378900f208a041469790d91fca4cfc6e3904919ca3424a4d8e231ea6370ca0190171a9244e486c8fe528065784a11900f208a371c8248ce52936370c79089191a4a400289cd1392ac63c6c8f48d252002447ca7e55b5a502399c74f92669f87508c8079045031a20dc6828d012976533c8738e0f1096519c7b195b9220a4fea64bcf2b27995786af094cf2a4e52dca11900f208a223c69790d91fca4cfc6e3904919ca3424a5d949b1c46370c86b8c971aae3f0ca228f2129ae319480094b917c656d264bd4cf21ae508c8079045111e43647f294bb1c463d4c6979403202e5294adf8c96abc3533ca9394b72846403c822888f21b23f946e3904919ca526c7118d2f1b8640acaf08d57288a5634aca8f2116160524a3390011f16509aaf0cc672846403c822888f21b23f947118f531a5e551480b55df8f4a36a477087f71ee63d648f65573a936371c6e19572abbb32ac0c6926304c64deaaedcda90f4a439c7ac91eea6e73b8476c8dfd26e61c1a707c3cf2a7d574e762914caa7f3b8c873907f20ed3e064e29358ab8730e42159149256a475c8ef838102964d8aadbd49b1b8e370ca10c7b728414396a6790d71a9652ec6d48daf21ca56dc6f088f925ea06d47bb915307f2570aa4cd4bb1b521fdc7c094989e8f003442590cd1ec638ec7a387f72a7d56766ae94cf1a36443c90f82710de231fc63e8d2f1fca4cfc6a594bb22363f64711959d25022d94a9094e321f6401c7d98fb51e122874770949905ee44c40068c3925ea4524ae98e0f23ad56766ae8d4b297636a4a678eb52aaa003442590cd278a47bc7958b5b016e529ca1386790b1256728a9c00d299e435c6a594bb1b5236d46d8909f21be15ac91f91ef1b72454a707c0bb1f8d3e667f79076aa030f3c4c9909b0a663d9c05b91ecabb33524a5d8da91d6a3b8c1e792091c765544a508c3d045a4f147b593112bb144e6a6794672a4a06341548d49297636a4711911b1a5e36cc6d88d232b7e419c80392092502548479491392a02003480a91a71e623e62904cda9213a0f3c7c04f479e523d1ca854d6ba63e1cdaa4cd4bb1b523b84a4c8f40abb3427c6fa91729e8f357479481331e8d575ea5d8ee529423d02ab5cee31a9236a42b582e7281a47aa6c8d105232a3be49a95575aa1655d488e539986b24e62a7ed4fd001a3ef4a5d95511b52352486691ef06d2481c6ef8fc71b2215ac33b8e3b20be172461c92e925ee10ac4258daf1a5a348c6e1956b1d5e3b84aeb95d91ad6047401b93cb2412383c76b80bb2345575e7e3914925ca52ecaa88daf1a5a348c6e191bf2ad247146b593cb04f2381476b93ab2bad57668ff93c504f23ae490455d7a3ae468a875c7b721d557567cb921e997732ecae6884b25023ad49e24cbb9aba2d24a5d94cf1c463d4c697933f202e0d5cae692811d6a3b8c84e91d1213e3cec2c98cbaaba736d46d884d31bce2632ae8ce9f19aa142c9be5555a976555484e50dda006570676c95c0ab9f34bc7f2933f1a92357415494bb1b52533c711911b1b6e36c4ae7900721ba5284aaa92812b9a5484a338f290266542ca538a8316b63fb286ecd5d2976533c711909d26d64a0430395211f8e04cc6f390dd294d5556a5d8db51b623ad4771909f1f8e37cc6fa95551319573ea5d8da91b5e533c7118ee11e82437c84f9113138a573aa4ccd49297636a475e8ee121be427c2b58fc723de37cc7b655cf8fee573a65dcfc72322526465d4e31a976552c88d55ad9a9252ec6d48daf299e388c77095ad297636a4a678e23219a40f4ac892812b9a519c2d48e3127cd56b60068f4121be427c88989c50b52573e94095cd28cd538e87d8e950852538c8c74d25a97656fc6a48c891e5e06346d494cf1c463d4c6978dc71b863f9499f90171a4a443c90f82710de25404006884b217243347de93031ec649c4ae794bb031a3f94697933f299e3224692910f243e09c4378950118723964006903d219a212c9ee8d491aba2d246d4911b1fb2388c36b853f284e519c1ab95cd25023ad47719591278a401c795918d1e520fec8e195ad2261573e8f78e3b06d2481c9018ddf1e623e64a3395cd25023ad47718f9f278a45448829352ab9b2d94a9e55cb9d3e4dea9ccd1bf273247faaddccd501924df288fc91929fa00347de94bb2aa236a46a490cd23de0da49038ddf1f8e480c798905f0b924c0c81e8d5d299e))))) (q (q (q (ReplayFast.packedGroup 6 0x383c3d294bb0392533c86b8c7918ee508caf08e5729f2443c90f82710de2403c822818d0552341468088371b8e4124672949b22363f646e183b910361734800946716ca574487d94e3231e401c7848fb31d1a3a8c17b8f732b864fea955cf7723de36146f38853045a43346f792ab1fc63dac8a9937326d53dee1d092549c1f388c86c8fe51a5e36446ab9445294a508caf08e57201e4114082933f106e404c6e390491a0a340467294cf2936370ca9694a71c1e3deca5294bb1b2255ec7078d4b2bb53dee9408e6729ca53247958237127e40047bd8f2910e2126c9fd9467172645faabdd4232026533c80790451c4643647f28d2f1b22355ca22952d294e3adca5d8ee31c1e52946d495e11cae10dc41b8dc7209234146808cf919ca33dca4d8dc307721734380900128ce5324741957b220a05e477e85931f6e3fbc9c1557ba7f653bc3c69182a70735c48e14e0fa846404ca67900f208a388c86c8fe51a5e36446ab94452a5a529c63695e11cae33c466e94a5267e371c8248ce52976526c88d8dc3199e383c9408e6729ca532479590012706371c8248ce52936370c71190d91fca34bc6c88d57288a508c8079045267e404ca67952d294e383c9408e6729924004a728f2b2bc2395c6678cf1294a28bc0c688371a0a3404a5d911b1b6e36c47908101054a519ca1395d110ee401c7e78ee117263dcc9fd884b10e255ea9c1d3831b2252eca528da92846578472b900f208a28bc0c6883721b23414680911b2ba2401c7258ee11e8a3dcc7a4905f09c6169c7215383a8ce577c8038e9f2bb9390e2e491feaaf73d8c7f64e0fa846578472b8ccf1b2252eca528da921b2446c6e38dc31dc6439c7078fc3001a212c803903d26063d8c4e29359220a44626c8d4a52bc2508c807904516920aa469790d91fca4cfc41b90131b8e41246828d0119ca3424a67949b1c463d4c88d8dc32806405c6a48d9121ae55eca678d9121ae43647f28d2f1c463d4c80b8c7f18fa500c64494a52846578472b900f208a2d2419f891d1b8e41246808ce519f633dca4d8dc31e420ee440d85cd2002509ca33835710ee034c721917920ea2b3494f829b10764e0c5b28e69231a3d7c9c853839b2243647f28d2f1c463d4c80b8c7f2846578472b8f21201e411448e8dc720923394a4d8dc3294a533c86b83b92002206ca138e4320ea16f498985cd28ce0d5c069887722f22b3415b8ccf2806063499f94bb2236348c9408cbb200e142c9ce912101864e0c92e557baaf64004ace94672bb2526494090072a423ca405081332b4e4fea7afc42f1c2132ee7718d491b522714ab593e121be5034006903d2b21364686c8fe51a5e388c7a9901728065294a1195e1201e41146e3904919ca526c6e18d9119763d7c80095cf1b8e4124672949b1b863d7c80094cf2b9a519c7118d2f21b23f9499f94031b2232ecaaa9281294a35247a99017297636a4af09423201e41141548f4722353d7ea6795cd28ce388c69790d91fca4cfca018d911976555494094a51a9232247a99017297636a4a11900f208a1dbc8098cf91a1233ecaa889371ebe46fc8ff8f290bfa3cb48988a1d1c2d57367118d2f21b23f9499f94031b2232ecaaa9281294a35246448f53202e52ec6d49423201e41146e3904919ca526c6e195cd2a7a400479494d2aaab52946a494bb1b525784a11900f208a0cfc8098dc72092339467d94cf2936370c75a95d92aaa519c42593c51e5624dc5ad90011d12529a65dcd91294a43647f294031a9234bc7118f53202e52ec6d4933f2846403c8228dc720923394a67949b1b863c841dc881b0b9a1c0480094271976519a6c8d0d91fca34bc7118f53202e5294a018d49297636a4a1195e11cae403c822818d05524cfc41b8d051a02533c88d8db31b623644a7692812bae388c69790d91fca4cfca7692811b225294a018d491ea6405ca11900f208a404c6e3904919ca52eca67949b1b865734a9e90011e522524aa89580abaf519ca4c90072a42408c7948f310192469caeb93faa9db3644a1195e11cae33c4a5290d91fca500c6a494bb1b52533c88d8ee32bb2519c46b94ed200e3af44e2947f1eda38ea6c8d0d91fca34bc7118f53202e500ca5d94a51b52508c8079045031a0aa499f88371b8e41246828d0119ca533ca4d911b1b86364494095ad1c4634bc86c8fe5267e36449408f53202e500ca5d94a5299e508ca7c910f243e09c4378900f208a063441b90131a0a3404aa881011c62519c425953d1ec63ca44a484e1294e566c9fd55ada00256b4ae6900728ce54848118f2901423cc49fd94cb2baf3384aeb4d919e42508caf08e57199e33c4a5290d91fca500c6a48d2f1c463d4c80b94bb1b52403c8228a2f267e20dc6e3904919ca533ca4d911b1a46370c75a8ee31b223c84a1195e11cae333c86c8fe5294a500c6a494bb1b52533ca7c910f243e09c4378900f208a28bc0c6911b2aa204041528e3128ce509c0068877219a40f47e795910a16401a6c8d0012b5a401ca7694670b5212ccab5942721be21dc4258c391f9e45dc7b19271278a397c7988f3b29de1f346c854eda846578472b8ccf201e41142859570a94b508caf08e57201e41144478d2f21b23f9499f8dc72092339468494cf2a4e526c7118db31b6a36c46e194b719b652946ab944529da3194ac590d71e42) (ReplayFast.packedGroup 6 0x214c83c8fe3187a3e4c7ce8fdb2a4a346c87c8d7f1afa55846b891331f6e44cc6908e99199231dc7ed8fa726ee4de46478c9119263cecacc8287225e55ec7c681f526f60634822900f284935c6a3883cf13263ec4acc8d731ae246f4383855b2705343e7058bfb1e8639b46348993050e51c4897842f1cca4a2c98e83b3030e513c9be82630186142c3db92651a1e4de2aced59d1c4e352c3d28d9f208e37146bf8d7d1b9235ec6c095b323c654948998e431786411480794249c871e946a58d9f1afa56cc7478e9919563374a9291331c86323c1659415201e499c82251e3a1da36bc77190e70392576c006884b187210ac3f0881b0b9a433497d9303260a4c1c9378f631cbe478c8f5870716c622c46f393651c0e37f470191df079209344fb902d1fda43049e5559da67a3d4c7e191291c3a39b463485e111563d94ae191eb1ca6214c1168f6b1fe6439c876959d293256746cf87a5115647ac0098e591f26570c72985e118d239b4a928d1b2b4e0ecc98f8e65224210bc7e5912f1dba3adc9f855a79d3233246348e6d1cea3374a928d1b26ee324cabd912f19ee33f475b92691ea24c7c76e925ca93351c473185cd29322f0c96795a705960e8492b55a7a08a352c6cf87a523d6569c42954999d3233246348cdd26ee4de41659133264e52640c69045201e548495d8c07265555566ab93731b6e3f62ae6d27f25024fe499e55cfa64e1c149958dc1200152669938f3b1d323324ad3904526fa5264aee8f31198e211c7e88e56ab4f4c9c80795212576301c9955521a64e0e3499554999992513c786932b2bb30e3495d559d9b3e1e9445591eb10a641e42f08f1308f23f2c76e83f52ba64fc292ed1211f954e462858e24a7974f2c93c526799ee33f49334e439b3e1e946a58d7d2b663a3c74c8cc91b9235fc9bb93cf1e2655847e5830d229226f486692fb260a48c48f7870703ee381c3f09364ab8b37246e29415201e41140c695c526f9343e6879346a70737f493e4fb7978641148079424aaf710bc7328773206955866c08d7d1e2611e47e589bd1dba4532accc7a51a96367c1dc91ef1ece1724acc9561237d4dce717921b267a3e6c9fc55b39dce56ca8a9c86326f1570e4558d9f1dce3e527e1d42b1f493d964558f431cb647aa769d0471cc13d367d38e35208e43e4a818f4d1ea631dc7c990f31fb23874690933c9e9b411c87c95031aae3e6c90d8db71fb1540ea1590eeaa4b3e84a034e278fb2129c7fc90cf265a443c7ed8d1b280e3f648238f929b6f411c7c94e0f80aa3b5475b8e15278153dea7b8e0f21b23f92a7bd4f7299e549ca5b8db71c463d4c6978e2721ae52ec7118d2f2a4a158449e8fe520ba4cfc6ce92812282526a713d01721b23f926dbd40321b23f929bac37f22c955d60c6888f199a55c49ce8cc111c24592a4dd49b1b8e370ca5751419d6a353449b95511f0d53dea7b8e0f21b23f92a85c789296d55e64a49578a9ef53dc7118f531a5e533ca9394b72a16388c7a98d2f228253dca6795752a4e52dca5d856120ba31d46408c671c4634bc6da8db11a463574a928d4d126e55447f2933f25023b8c75a9375278a0c4c2c98b9f0386212c6db8f41294e33146c68da3131a3c8455d89df28ce4404a138fa9167a50040378f2907ba4c647135575a80643647f25141a02e43647f2550baa16319ca5d8e231a5e158449e905d293e403ca7c9045221e223c90f82710de241447f2933f28064a0475a8ee32282395c66d81d11f51542e80b90d91fc950a60079428a2833534a5d856120ba36acadf8f41001a212c7de93c50e02134c85b8fc6a94b24dc6a68eb5275a2aec4c994a52282542aa52cf2f13263ad47b854f7a9ee383c86c8fe4aabf3334790888922ca260ca135553aaa2367482f95532abd4aae48e8acd249a0c048bc4e0fa976388c7a98d2f267e405c90c866f296d53dea7b8e231a5e533c70794cf2a4e52dc95594a528ce55d4a6794a528ce549ca5b8ccd255643646d09527296e52eca4d8e231ea6446c6978db31b8e36c46e18fe52806405c49e856120ba3b8cadf9033213a401c0068c3919564bdc80a8e5919ca340468294232092400480789932a0620dc82291a727f606347508f4caaeb43646668c672976388c7a98d2f1fca500c80b893d0ac24174aba949f201e395c82281d1111e3ea2abacee31b3a3ad47768d231b86264caa8909d001a212c61c905f25ca39648a48e5f0b92470c8e291bf1ada0d647e393c90c0e55d413c8e051da63b1c9d48e450e6649daaf0c2631d015296a679527296e388c7a98d2f05e65292a71d0571b23260c8b250338d062f5481952aba99e549ca5b8e231ea634bc9558d9128454aae80b90d91fc9383ea6c9281267e4ccca928fe49b23319c66694bb19363c848079045111e4592a52d4a5199a319c7d4888f208a403ca1154a5a02e43647f24db79b6e36c408e82871fd950e65669438a977371c69194cf2976508c80994a51b52364470790d703921e946a592ab1c4643647f28d2f1b22355ca22933f29c65294a678e0f21ae352c6c887a52846578472b8ccf1c4643647f28d2f1aae5114a5d8da9201e4114517818d2026371c8248ce52936446c6e190e72bb6003479083b91036433481e9001284e47ac7b2959110ee401c7e7937d1f8633047418f7b294d538e9408e67294a)) (q (ReplayFast.packedGroup 6 0x38d4a9894e71a9a3bb46bd8d7f29a654c46f09412a4af3e4c7ec9334a0e73e849b94d119f424fa2a09d2770d6d575e66694c5266a3e4c7ec55319e420dfca69953120dd534e4f183f11cae5052744cf531ae3505c99e510195b61cbc7c44e2995b63e22ad3cfa12105343e7c98e52ab9b39c4ac5c42f248d555676990472aaa562c7c98fd9243657348238d0f2b4e3c6c68790e71872452472c800d25f64bdc7de81c91b3a3b8c6328c77199a3c1c7ed90472a4a346c89990f91f4e38d47138e291e1e44048738c391cb23b8c7c98fd918ca3f6ca928d1b21f23e9c6908bfb0bc24cf47368f531ae22fec1fa8d351f963d448908eb7030e53b48974d719f8635c40e490e7001a3674a928d1b18ca3b8c215884b24de3d8c61c8e592292422c5fd8e6d1d1217845fd818d1f3a491c8908f5123863c5c2178fcb1a6a44bcacc91d703723b1c702902d28f21e0c8e94e89a08a17847de905f22663a246ff8f4729a621fc5fb92cd2516448478b842f1f9644bcacc8eb71d8e470ca3c81b90f0651faa69ce6d18ca333468d913322ca45bc4c188e1115e41bca698f310a161edcae78495203237843af83ed1c6d3a265fd8e6d0bc23194a928d1b1d1221fc5fb92cd251644842178fcb225e56648eb8ec71c0a51e46f395d69d1339b46328ccd1a3644cca9e916522de260c47088af20de534c798850b0f6e573c74490190929440675691011afe35f4a0994531f96506c890818d030e4b34822887f1a22323c45794151eda44bca768f8d214e3c841bf83f120de40646f08be328e538a678d8d0f21ce417c2e4800d26064bec81e8f6b0392367477190471f26319463b8fdb2a4a346c89990f91f4e38d47138e531d7a41ec7568dc51afa372471493571e6241cc8998d811b9235f46bf8dc521ce003498192fb1872212c0e48c65199a346c73692571e3636747718daf111e3e749238ed7085e44bc77e8f01223249f46f0832b210e1c1c7908f0522c9495e822900f284941ce7c690731f6e495a839d0731afa35fc4f1837f07e250548378e570e4a5482839d0a7111e41148079424ab4f5494a3890e720be172461c9149001a4bec81e884b039236747718f93199a3f6c68d91331f4e38d471395a72a4a51c4873905f08564ad461c91491cb2212c938800d2606458c98090151f7a4bd47b581c91dc63e4c6328fdb1a3644cc6ab8e351c4e2fec2f084f50346422c83d8e751cda41cc8408fb11ea254fc7968e531e52398c5f387cd1da23b14acc8fcb224206340c392cd208a4a2c43f879f1e2e08a4a89873314b6301c69f900f268a3cec8c495cea68b36746d7900f0e0a4d147909099256a36746d78f211ec238c48379363017242da84ccf61202238c49938b8320dd4d166328cdd199a45948b7898312e622bc83790f7200218447188cc72689544e915815712aa3c749b195131fa9569e7568d7f1afa504ca298fcb2b36394ca0d9121031a4b34822887f2b4e50544c9909919c249f2ac5cd5726e636dc7ec4ce18b4e138cace55a798ca22bc8ee916f1e0a2c7440f95a6ab372f549f35189915e0e848c450b7a16e4062718cb9d2a6247f48f38de528f249dc09293c0ab5b2fec7c64f6d9d6e0a1c8d4547fa05a474a7a3c9e307e24c9c7a381b524f9575e3c193c0a9db10bc9454e899bc20fb47e854d3a73a061c945900f109e573aa9ecf2113c60dfc1f8932720de54c47a3d019202154863af8706a4af4fc4837837f159a429c407806f253e4a8498c90752302455c794959ca7e305a4392959d049a48ca9bac98326e934468ee916f1e0a2c741f895a78e0e41bc3af90189a1f411c6328c771fb6549468d8e2721da136468790ed09b2319463b8ccd208e43e47d395a7199a515487690471f263f6487c8fa71a223f0c7a9933d2a4a44cc69084d921f24e0c7214d119f26394c26c8ccd1c6a44a470e8d1123c651b47e54d0fa8e2333482390f91f4e569c7c98ccd2a4a44cc7298ee717aa366c6878e29086a41e4a298fcb23c62f0c7214d0f9f26394c6cd8bd51fb2333487c8fa71c6a4cf47a98fc31c3a178427a872f28ae0e34a308d0f13063f2c8ee908d23c5569ea288bfb1f1a1a9c0fa91dd2b4e513aa28cccd28a22c5406191dd28c6569e831806ea9331a9c8ee545387d241aa9c1cc6518ee3334447938328a64772721d045201e50928f1ce91279d34467368c65199a0ecc2e390f11cca4a24812916f085e34444f1938ea70739b473a8c6519ba33344479255248e47748b78d11085e213c4b989e307e24e3c931934b08a156661fa914ca0d736046be906a9f6f2f8c40091189ae333347ed8d1b1c6a44a470e8c63211605a4837898306fe4594407929f254241d48ab507b9a422b6c83d545198c63a64666937707664c7c87894509a1f2f546cd8f89207a275c21a907910be3b9c1f4914d1d8e3b148e0927b16e204f46f29342a3172b6c8c54f9d9ce63adc923842f225d462e6cd85e10e5e462c7d8557b9ce255eaaced1c50736471a8abcd1b1e5a05a4356906f2262260c1bf82b722ad555676990471e9a55547c98fd9243657348238f931fb2389c6a587a51b3e3f6ca928d1b226643e47d38e352b3a411c7c98fd919ba389c6a587a51b3e3f6ca928d1b077247bcaed8f9d187a004c8768cab19923a6472c8d0f0f4a352c6cf83b923de3d9c2e480131cb2) (q (ReplayFast.packedGroup 6 0x3f62859c16314d642ca9b0d3610c0e37fc9b54eab9a9a3ae45ad93c4a81b3a7c8908649259a2c5c8fb5115a22a44c2a0dca510c92524a88ac5cd12f2436c9788012a82352545ad912ea9233a6c8a29491217538b68bc906ea9273a6ca4993769d87332c74d8a51228a0ecc4d1931f262a4df48fb918f1e62287479491ab12f244c2a82cd4d1b3e25848f58853187a3bb4a828d4d1b3e25848f5885320f239a476194d321063e4c7ec5505a4ee37946f38fe312c2367c84a92c1180e07fc38354d39d3629448a294b913463f2c98a83f5229a3c248fb5555aaaa534c82394d6a9a75554a2094d31f4e38d4688904721f254146908e1d1c5a367c8238fdb2822389c83992c921da44547738edd1f96506ca12511599963bb46cf8d7f1af63ad4a908d4d27f23d4c6909115282236046e2940d079e2714a388e8f1d323e4c7ec933514d63aac9bb937906be3cecae283b9126e3dc49d791d12b920a1c9de8ed6a81b332c7768d9f1afe35ec75a95211a9a348488a8d1b281a539c71d91eb27a20ee42b5906f1c1a3de4ac88e9928e23ad4a088d811afa34849728e5922923d448d48f09172a3ca49f291311c8a0adc79b95c5148e483c3b78e42ab2356447474e0d9a9a3bb49d788b1246954168238e272a0a367477190f91fb63e9c71a9525282e3a2468d8eb51a9a540c7e191291c3a22ac4b095d71c9a52548f58d0f1f963cac49b84d316b6214c61e8013045a2c9c749912f25623dbc95a8f751cb23dac7f993111ce23d448d490df213a427c7848bcf1a7a3ca478989471c1a47e4a38842f277554168238e2721da43e47d38e35282e3a246a695031f86367c70e88ab12c2570c8f58d0f00263964a0b8e9921f23a24a1595251996541476e8fcb08f22c9c8908ab920c64a5c64389a323c6326467e919eaa0b3ad47a88f090fe23f2c23c8b2722422ae494b8cf91c3138c671891eaa9733a64664912122064f3aa6bcc7521023e4c9fc8fd9266a3d4a670cd4b077238ea85bccc91b92371474c942126f93d1e6a594e71c634334771800d21bd495e63e92569d572f0c822900f284938b68798c4d18a238b2a73c5cd1c7550366a68eb51dda36046bd8d211b8a214c61e8013281a41e496093c524f2204475394e6ab6356c400651f98b9a1f348fc91731bc238dc57b8f1d153d41869439061201e3aac3829000a777448455c8187252e4a1c8cf8e7d20c151068238d7127f250649404d719ae249faa69d55529a642048238c7527f23d4c99a8f931fb1534eaaa8fdb1c4e534c8238d9d2592411ca698e2721f23f6c7d38e352a4a3a24a0b942b1f863ad48948e1d18c6575c6879441282e575c6878eb52a4a346c6ce8ee327763e4c7ec9083193a326471895d71a1e318c6a68eb52a4a44cc6ce8ee3199a4f1449b8b5b225e39c421794ed248e061c5fb904522423ea47e582e70fe20fd486f800d18723ef48a491d72a7a37ec7a34e319096437c1738fcb22422c9c55c929719f238629ddcc63282e353487c8e89285654946ce93bb278a212c86f82e71f96448455c92cd190e21fcaa25441a8e2068c7268fcb22422c9c55c92cd252e321c43f9545193a326467c8e18a70713645e1888f18ca31e466693832881426669991c2a313319466691dd22de25cc4f193459cda39d466e9289204a53b487b95139a264e3a840cc75208e569aa09c9e329894b266c08d7b1afe37147718daf20e63ad46a68fb7213e5484920924323a24b24a0992caaa4335342698de71b3336649d84fb79a9a36046bd8d7f1b8a36bc006884b18724c1c9e292791bce504e91c94e796b645ea62bd531260a4bec3838c57071a4d92a98c15705da315a779c7f12b31403673894ec9c9b367477182e70fe2437c83ed07f1ea14eee6318b5b225e39c421794ed1cca2fdcaa29250abaf353475a8d9d1dc61cbc714885f1ef240f49e28c3909a6427c91f4d11a432411ca0c54d3a9a6411c8768e272a4a51c47ed913321f233347d38e351a222fec6318d212bae366c68794510ac2420c7c98fd8abaf505c75a8bfb18c65494a3881a3199a575c690856121063e4c7ec55d7a8a2575c687887f1dce1cbc9678e2923c640f47e589d70fe23d42aebcbfb18c63484aa290831f263f62688ce1d1f863a248398d111c86575c0c68bc31b3655fc74755d79a9a3ad47768d811af635f46bf8dc51ea654948998ccd1a22390c4478bc32bae478c7908f931f963f6476e933514d64ddc74c8e8f17aa3e2442f84351f8240f493b927920f2379c92088111d4e4eec5ad907ca78f39e49e34d079bc2341a9d9c15705da4aea674d37d19d2573aa0bd41726e5534e8238fdb1c4e534c8238fdb1c4e549468d90ed208e4ecc5fd8c631a4251442b095a6a767343c56d872f1b363e2481e8d9b0e5e3f6c7d38e35245a353456d8f8920623ad45fd8c6327623cac5ad912f1ce210bc73287732069534e88a8d1b208e44548998fa721f238d470e8fc31e3643b46668fdb28aa3cec7448dc529a641cc75a8d4d126e4eb49d892f525fa4c049d98d8d1c9a37bc8068f011de6219413f89df1e394ece75a8d4d126e4f1444193b3275a3bb46bd8d7f1e763e9c87c8e351c3a3f0c7a98fdb260e379c96095311e420dfc8ff8a9720dd54c6a988f931fb154c69f495d7111e40baa69cf3b1ea6390c4478d112bae534c6d08fdb1f4e) (ReplayFast.packedGroup 6 0x34049c7553da3ba45bc4c1906f289a57040068c39085640f47de914925da477c7d691d702d20e5c5ce953d1ba61b749d15455a08e3e4c71a91291ee2394c666878918d239d46248e1d29ae3f6c63d8d1b1cce3374a2a872f1b3613d40e48ee1282234cc9ef5455a1da5154a8991dd22de2c544b994f30766171c6618e65204a33b4689920ea697344c9a58451271d4b96822900e990730547d68fc12681544e43f90e5259e478aa08c72f1b3633343c48c691cea399c66e8c7b2822260c4b9944d2a2631a47338bf700de320c9a25513a2de46244f188e3231e11b44a4924b1cca4b64228951324b15046666878918d239d47338cdd23ba3a2c0374c83a62a320a98fce751d1733dc67e8e8a9ee333343c48c691cea399c66e8e9f1ee244840c392cd25064094945887f162e47748c4918f12e628a498f90f69ee33a7c666878918d231247338c7521ca4774470937b15724b3494c8b1728e94c7e6769394a1cb399c63a880f00de4a6498a9474aa0b411ca828d5726e636dc7ec5505aa0a4394aaa8d1121f234847d393f91ea6495c7c69073263e3dc49fc8f531f263f6499a95252822367c9fc8f531f263f6499a82032a4a44cc78592e51f96257ca0d5411a1da45145e19045201e5094899531fa1f234847d393f91ea6495c7c68f931c6a3874a928f0b21e64c7c7298d9b28223a6c74a90ed25ca3f2aa08cf931c4e43e4a928fdb1a364fe47a992571a423e9c7c68fd9266a38d470e90f3263e394c6cd866f199a0e44a08888f05522f0ca2491451cd643b48978ee11f6d5046a929133208a403ca1254d39b3e4b92adeccc91d3e512a6fbce95085237da761cec327cd4c7e66691331d3e512c0c69045201e5092a82d5051aae4dcc6db8fd8aa0b4394aaa8d112a0951be6c08d7d28dd52469ae8ec387324d5a9d5c5cd275554169fc8c4d1ea638d46908e1d2a4a44cc7858fa71f263f6499a95052a4a44cc6668c6302c619bc8ee888f208a403ca125505a1e6367c7b89505193a326452890ed25ca506c7e55505a7f23d4c7c98fd9266a549489995051b3e4fe47a98f931fb24cd4734952522663c2c9728fcb27a20aa4822900f284954168769145178641148079424a83733e467e94251c82403c3f290449f6f35347768d7b1afe3ae45ad8fb723a2548484f92409ee3367c7858e9b1d2a43b49728fcaa7573b843fb90b0a5cb36046be8d2105ce3b64ae08c3925ca4524722914d019e4eaa872d0e51aae38bc99e8db71fb1439687c95551f4e38d4a0b8e891f8644a470e90e51c6a3e9c87c8e891f8638748948e27282e54947ed8f711c6a3e9c87c8e891f8638744b08d9f225239a47139417283638d47d390f91d123f0c70e89612252389ca0b95251fb6541437d94711cd2505ca928d1b1d86332c74d8d9f1a9a29448a28a6b292206041d9949312924a8498f8ca1194a44bca27937d1d722d6c1808577104a4f148bc8c3d2b7a41ba761d0831f263f62a82c9611b3e39a47138d4d1dda3f6ca928d1b23d630f4a828e271a9a367c4b091eb002640a47348fdb2a4a173476190831f263f62a82d4712a0a3afc6f292770c363e4c7ec90832922534c4a48ecb2821534e6a68d9f12c247ac429907929a65244762894928215416a92947112c2367c7348e271a9a346ca828ecb292a2d6c89789492922420c7c98fd8aa0b5494a388e271a9a367c4b091eb1cd2541439995b510a6004c665952514a229aca498f09143a42549788509226156d68418f931fb154167138d4d1b3e25848f580131cd25494a8295b508ba3c4c6658e9b1a3629448a2949303020ecc4d18f091942329450e92a1263e4c549789131289e4df48c78f1917220c042bb8e2cab6b420c7c98fd8a837343c39782c7199635348638edb1f9611e4a0d90831f263f627b8d0ed1ee20b1c37d8d371a66343ca3895b51d3e35344b08d9f1cd2549468d95c91d3e367c7348d4d1a362c9c89091230c92257c55c90bb252e3ca44a4845f1c3244bc8988f371d5630f442587930c6247bc8dc83b910364d82ae4cfcb05ce3b64ae0884b18723dac7559149225e56644a4842f1d8a42ec9d888e31e564a1c81a55b5a1063e4c7ec4f71a82e38d47d390f91d123f0c70e89611b3e44a47138d4d23d6004c7bc8f712a4a505c6a68d9f12c247ac1168f6b2b823f2c73490f91d1250ac8908ab9190e367c6a6896123d608b47b595c11f96503464e8c992b6a3b647e58b2722422ae494b8cf91c3156d664c8c9d1a9a367c4b091eb045a3dac86f82e71f962c9c8908ab9252e33e470c4f719a1e1cbc9f350e5aa0643947b890ed18c633347348e271fb619bcaa2887f17ee01bc966928b262a39a49e88fcb1db20fd41738d9d1a9a549468d95c1109630e42158eab229244bc21794712b6a17ac6998d0f2b32475c74f8ec5217647dc9e28b4f09a644c405d92c0ab6b4f447e595b51e2e3674a928e9f281a4df485d91f71f963cc45318f29169e5704a389131001a25e4ae455b5a7c2343a872d0831f263f6289cc2c71dc23e52a3ad18f23ee2d3c63953bb9dc2431a8fcc5eb23be455ca38544da8e251842f5944d27cd483e00e93489bff3d8c76c91cb1d8e3c048a6927d20f24b0c05d842b117e46e46ff936cab233a7c9be8a632175383679086111c594f4674a864923ed572680a91b09ee3318c85990831f26)))) (q (q (ReplayFast.packedGroup 6 0xc3428a92c325f64bfc45f8707260a37246908e071432380c9b791b8a60b49f47778de7260d4eee6248b611d36399c63a93eb23ee2d3c4a48b6518e6504444a4f5b9a9617343fb8f5b21b54eae63d913305524c2e822900f284947e65b08c691cce40949418a2919ca4e52944d5552a0a51546bd8dc91afa35fc6908dc5208e39847c994d71fb631ec68d8c7918ee3e9c7138d9d03924a24a82904729ae07246ce8daf2aaa51546bd8dc91afa35fc6908dc518f644cc7ed8e2723f23b8498587a51a964eac7b993bb001a30e47b591ef207a4bec9819305260e452479087e10772206c9ab8707198e4d9479891191e66381c75392331f963c2474a902f013e50548078e57208a333c87b502f9cce47dc154902ea617389caaa950528aa34846bf8d7d1af647e482394d726163b840e48d9d1afa3b0c7bc8c3921bd4c2e77081c91b3a3c2c985800d21bd4a267c692892a0a31ec899955528aa56f40c69045201e5092944ce531dc24a243d28d4b27563dcc9dd9471001a30e47b591ef207a4bec981930522923c843f0881b26ae1c1c88c906f26ca3ccc5cb8acd1c0e3a9c9198fcb1e12308c970847b0faa41d487052899dc2411ca6b81c91b3a35f478592891d864c2c00690dea51307246ce8f791872437a9a2ce95085247da656d5bd259a21fc664952aa1ef28bc7e753499872437a88ac88f0552491c760d16f08da463a985cd7d1a4240f497b8eb19d624f9a761cee11d8547e682394d7039236746d78e611e163f6c7478f711e9a1e946a593bb23d647bc2e68eaf173e23cc97b9277261647e29ddcd9d1b5e214c61e822d219a3f8c93b91f99ed61c1c6f3936b1bfa48faa2ace27208e3e4c7ec933d1ea631e47d38fc328aa540c6a58d9f29ae38d470e84f5225231a473a8e6719ba31ec7ed91f90e5e0b1c9dd90ed1d362d846658ec119960b1c3978d4b1b3e173486d80131ef23e1476d8fcb08f2524c7848c3722293b06a388ec116ca4fac58b873711c64b3c73290251caa4ddc42780e7269243da760cccb16c23a6c98c8fcb09060b1c3978ebd1a96367c27a8c691892399c63a8c771f960fa476d8f8510be10d47bc9079255e4aec009959923ae376c86d8ec110364ffc9cf8de51e4e49dc656934511c6225463991f6a3f3411c7c98fd9267a3d4c63c8fa71f865154a8194d71c6a387427a912918d2399c63d8e271ca6332474f91f9208e3e4c7298e9f1fb24cf47a98c791f4e3f0ca2a95031c6a44a46348e1d29ae3f6c63d8d1b2266399c63a8e272512027c8f99121031a061c966904525162c5c78b953d0392352c6cf84f50b9a1bec8f78853187a004c11690291ed64dac80792b11e1234f49a591d4a5633dd495884f51c6a477caec8ff702d2095ca21553da8e253b4427912f2a7a3c24137929923a954f682281c91a96367c27a953d1a96367c27a800d219a47bc1dc900f2b9d54f67b9936b1d963b34a9e83b90cd647bc4298c3d23be3d8c0a191caaa7b411480795cea3e707247c98e531d3e389c6a58d9f09ea312468d8fcb09060fd476c95c1001a212c61c842b219a4c0c8a492b523be47ac8f7959923ae1bec3f083b910363b1c702947126c649f479384fd0702379c93d91f32686523478b912f25162524471889518e64752944cf931ca63a7c6cf84f518d2399c63d8e27251207247138d4b1b3e13d468d848307ea3b64ae0800d109630e421590cd2606452495a91df23d647bcacc91d70df61f841dc881b1d8e3814a38936324fa13f41c08de724f647cc9a1948d1e2e44bc94589492a794a267e59121030e4b34944902525162c5c78b91f7231e30dc7948a2922625134a388b651a024e3a8fcd0ed16c252e47e5848307ea47e4a3892db29da50445b293eb162e4b34967957ca1ef054487b53199cce332c5b08e9b1cea33748f18e8b13454b6e66481870b8e55f2a08cc6925124094680938ea3f3352c6cf85cd0df6436c4298c3d256257649d98f751e3a3f746f2927a9fbb31a454f86b31e2e3cac7ee529988be44c29a5cf292359576660395d8a89b352c2e686fb12f247bc7ae91acaa7b238c8c75455a08e535c71a8e1d09ea44a46348e751f263f6c63d8d1b1cce33747138789199a3dc47298d9b0e5e51547468e9b1d2a3a8c8768fcb090654f44479255248e47748b7898312e6513493189e307e210bc427934aaa7b120c0e4872f1b3633343c484f518d231ec68d9133208a54f424181c91b3613d463d8d1b18f2203c94f92a120ea4a647fd93e123f210aa94cce6718d22fdc9458f170f1240947958ccd19ba39d4407806f262a21fc96992990e5e366c7b88c4918ea31ec78594110742039c89792db0c3e260c4b9944d25b23c6c4f1884f16ca4d2487d8c731e4e4c64006884b187240f49378f6322924ba47d6902d23ae3fb40c5920aa6334db479d8cb91e623eb442f84351f8249bc7b19079108240b48eb8fed157a482a96dd2db016601bc98c9315199a39d45fb928310fe4b5c96a92d3101e4a8c94d92992526312490789e3109e2d9487d8c7319f633e4682937127124a546588389233a0104549918122ee466a8ced191242246740f38fcea52b4b6c059806f2632203c94a8bf710fe4b641219349121e0ca48c080412321483e6729394a8234a24822913328221cbc6cd85eb27ce10d495d838d201e3fdaa08d47129da) (q (ReplayFast.packedGroup 6 0x4a440c35319a14a4c649dd941111c543de713902f0fb2129c7fc8ffd0de2555490f910f2512320487b90751a96367c2538ff91ffa1bc47348e751896487c6ae8d631aca359c6dc8dbb1b7a36fc71e8e2f1f863f648288e1d1fca258480b8a51193a32648528d6b2272401c6648e9f24c242ec1548b170e6e238c8919045259a3ecc7da937d2ba23b64ae087b7001a43348f58d331b9e32f49484d6b92c241447ec8d4b1b3e39a462684a71ff23fd47f885cd23de004c1168f791ed6406cae090071f663a7c6b59120a0eb342468d50f78fb2129c7fc8ffd0de2555490f910f251243dc85290751d363a947348e751aba358c71790511fca405c8a292910b8d41d66848d1aa4c3129c7fc8ffd0de2414471e8d4b2272401c8878f2908be252489b8f97237644845938ab9252e33e470c51399b3e44e26b5cd6b21753206aad8d1b19024144970cfe527b5556e6ae8fe7288943de6848e27205e352c6cf87d9094e3fe47fe86f11cd231346259555243e443c68d8d5d1ac635946b38db91b7636fc71e8e2f1f86414470e8fe5202e43dc6b38c4b1aca3f0c70e84a71ff23ff437890511c7a36fc6de8dbb1b72352c6cf8e69189a487c8878f291fe2117c4a491371f2e46eca0690071dc20b1c7ca50f7a1ee25848288fd91a96367c88784a70df6173486d8853187a004c7b78f751ef21acc6f293ff180e0e34aec93e723f63c24803905721f6332474f940d01a62c5c98a8fb3259a2a349bd91370186556a87bd47121ee38f47ec8e691cea443c7a584a719923a7ca0690bb1f663ed41548b170e6e238c98a8ed9208a4b349bd937d2ba2030c47087b724464b846f58ded12c23c246998a8d24c23eec89b8e49099a340481b52e19b9e32f494850f7a00e3b841638f94a60b356c6ac8fc31c39406e3978ec2a0434f4487d8fb31e120e048eb5223a442488c81095419b823f7a6e7cdbd1b723994a768f171f2e373c18980e12586410cacc8ec71d8a474a6e7cdbf1b72352c8878f4b1faa09fc3f08de5203240447ef555b812a49828ddce3d1fb236f46dd8d9f1f663ed41fa8ed923764c344258ffaa61b36f46dc8f6324f602247f651bb951a142427e91bb23ae4c3427351b59cd221fc5fb806f259a4a2c98a95909fe33ca44b08d4b1b3e487c88784a71ff23fd437d85cd21b63fc44298c3d002627a48058f75205244dc35989791bca46d48d58dd327fd40be3ec84a71ff23ff43788e6918963124aaa921f221e4a24713902f18f631d463490511a363f946b18d651ace36e46dd8dbd1b7e405c7a995031f861e246668e1d2ab61f642538ff91ffa1bc481790512aaa487c8878c7b1a3638f46258c751fca358c80b8f532a063dc48038d9b1ace35947e18e1d0e5e1e247ec8ded1b7e36f46dd8db918d239a46248e271dc2373c7708d9b0e5e39a4761885f086a3de47ba900b28aa3ed474a95410e6e463c8fb8f291e122d3ca0591369b9f51c46e78d9b0e5e1e246348e69243e443c794845f12922d9489b901b01c2550422892591a024e3a6e7d46f231e43ec74a8f091f663ed4a2a8f792292410c9768fad2b32475c7638ec51ba64bcc6e78c1523a64e8c7cb8f2729da4c12aadd0a51d36544caad91dd231e47dc58a89831e523c245a794f320ae44dc1d98b912376550497a80a4a60b2254639546f8e6e238c8789188a0373de480d93e71a6e34cc8dd5541999a43c4732916f1e2e5502817c7d9094e3fe47fe86f12aaa487c8879289205e1f642538ff91ffa1bc4aaa921f28de3424982546f8fb2129c7fc8ffd0de2555490f910f28de342468d502fa14a40bc6258d5d1ac638bc8288fe5288a405ca818c63216540be6848d1aaab7332c58b8737259e43c4aad52339d563e5a9b7cee11b3a35846af81c91f86437c70e800d0e5e40f476153059dc236747348c4b221e1f642538d1b1aba358c6b28d671b7236f471e8e2f1fb241447f29445202e540c7e1950518c619bc70e8bf700de4a2c39793151e2e4f447d98fb528aa3de48a4904327ce3b0c69994712b3253b47638ec523a63e5a97fcd4d126e4f149d693af276217e497a930128f624dc6a68d5b1b3a450c4328d851bca379c78e92f31bde0bb460386430c0e1c1a9edd3db1ea547e66a6893709164f144419214a5b709bc35691dea61724dc7fd8eb92b4551be6ce8e691896487c88784a71ff235746b18d651ace36ec6de8e3d1c5e3f648288fe5200e405ca228cc91d3e3f0ca818e1d2a0a318c337887f17ee01bca0692cd25164c547d98fb52b2242ec8fb8ed91fea3ca45a78f0928aa44dc80d940aa513549468d8fa11c79515661c90dea9531ea4a545505999a318c0b1866f23b9550e6668c632a854a4667b8cfd25215556aaa950528aa35f469090471cc23e4ca6b8c7b1cce31e463b8fdb1f4e389c94490ed16c251bca82928921da5554a2a8d7d208e39847c994d71c4e4c2c6348b611d36399c96d928b204a4eac9f58a2923f22d94a08530b9ca64c2c8768b6119963a6c624951318d231ec89991dd162a53cc5e18e42a6173d343d293ab2632366c63d8fcb27763b6c7ad9470a8df3e34a378c7b226656f40c68e42a8df394c6cd946f199631ec89986a72196223c985546f9e9a1e946a5946f199610a423c9492a8df3f2c76d8f5b27560fa474d8d7b1afa35fc9f591f71e522d3c784913128de) (ReplayFast.packedGroup 6 0x43e47c98fc32a063f64894950521053b462b091e29c4f3b7471355499dc6427a71bcff31c6d40de8ee8ca726ed507e680941e991b34e47a85569850e55a2713c7f11ea13f8661e8f6310a64acc8e98fe1239550466d28ee1213d4d2e41b900eaaab555490f910f1e964d2ca7c9424a69755549a587d9094e3fe4a088e3d1fb23ff437890511c4e3b9c76e90071f6632340c69120991b487c88790271e95531ea639056a10b4214903510d9d264432a28c1f528424e72861c725218536667768eb51a9a3662842d08526d94436593910c9c4f50446b38d652aaa487c88787d9094e3fe47fe86f119023f0c70e90511c7a3f649a592891c4e51446a58c8d031a40dc4558d9f20a238f47ca954920e140de8529037199625844558d4b1b3e4484a278fb31e1a1fc48f58853187a004c83c92bb1cb23d447688ecf1d8a3bcc8ec861b1bb649dc6f292f2a06f570c8034c8da21e409c7a55451a822359c6b29555243e443c6ae8d630fb2129c7fc8ffd0de232047e18e1d20a23f949ea8c4b1c7a36fc6dc934b2512389ca818c6328a2555490f910f0fb2129c7fc941127aa35746b18ffd0de23204625950318c6359c6b28fc31c3a41447f28c8d1b7e36ec6dc934b1c4e367481b8adb0e5e3e2442f84351ef240f47ba8f6f1872275ca21888f21be15ac4a38c4f111e318c66687d9094e3c84a718fa922ca51c480b89831c5e415c7369117248e34f42179102989f3f546278f1720ae491c9ba8e7126363fd2a21d21f221e409c7a55037a82238f4aaa921f221e1f642538ff927aa312c7fe86f119024144a819007282255543ec84a71ff23ff4378903726955146852934728a2510c803902f1b362b6c39794c31f11510e88790271e954eee165835f28b54d1e2b084d928b54c6e83b8f96a05f223c6318ccd2a8645bc80b8f211c5e3f5473692dd9e2e491a8fdc93d115e4a3a813cded1bd63404682902724414dd66669374aa8308a494554e3999a3c8430894e2a0e3367471e8fd91f663ed4ae08e4d18723b148a48ef2a06f487c8878f4b1aba358c6f58ded191a38f47ec90131ace35946408fc31c3a40dc910d22119ca41c48089540a58f36fc6dd8f051306415c0ab92c7039e47ea81bcccd20a23f946ce922519ca34046828f49206e06348908fb31f6a1fc496e95c129da30e48a48ef31d8a39340d194712b724cc41d2902f2b9d4b760c6888f18c63334aa191dd22de405c47089731c5e4dec9ce8e6d1d423a0496e8c3123324c6c9a3502f927a22bca2d534baaaa4d2caaa921f221e4f543ec84a71ff240bca088ffd1aba358c9dd534ba43e443c7a594f928494ac6091809f286d54f69998b611f3547ce6bd8d7f1dde373e6f39276a90f2524a435123a3de43341865261870244726b5cccf1f9d41d68c78b4f23ed4c3674f937d265633ac7ef53bb8de23f9ca1854ed9b3a3b8c7d98fb52b82464661c8e592292470c7628ef2a5bb318c666888f031a491c8b791dd049223849ce53199e9653e47dd545d999a061c5fb945c9f773394ae75411aaaa487c8878d091a35454e23c9153279d440e7cb8eb71ea152e6a5c8863199211e4890910326f146ee81e89d723813f7681691c8a41711b4923557b9a9a24dc87b4ff18bc2439c83f8fb0a1ef3ad4acf93aea7ab1f642538ff927aa346c6b28d6722523f0c6408ffd0de1556eaad8ffd0de13f0e7e18c531f494f569ea8fe520a23ff4378502f8fb2129c7fc8ffd0de239a473a8c4d18963c2caaa921f221e4a24713902f1a9643dc63d8cdd18ea31a48288d1b1fca358c6b28d671b7236f46df8e3d202e3f647a98fc31c3a3fc46498b61214a44e48038e9f2af625846a58d9f1cd2173437d90db187a08b47ba8f6b1faa570478b8fb32516061c890557ba8e255ec7cb920b22424a440c3520b92c2352c6cf8fb31f6a0fd476c95c1001a212c61c90cd1ec6452497491ef23d60ee4699914d23ae3b1c76291c923a602249ff84fd12d2482a7f8c7d91c4e555490f910f251240bc87b8c7b1a363fc46b38d65189631d42538ff91ffa1bc48288fe51ac6405c7a98fc31c3a258471e8fd91bda37ac6df8db91a96367c7ee947123763cbca088e8d1d363a7c74a90a5200e3ecc7da872f058e3e147dd84351f823de45d480131872436c9b68f2110363cec8b9905726323c2454690fb226e4b7452380b32321504666e8e691cea463c94888e2a37733747fc8ffd1cd239d48dd8c751ff23ff437890511fca358c80b8f531ace35946258fc31c3a38f46a594111d3e44e4803541198d239a48c788e329da50428ddd0a51d364fac94888e299033d4c6408c7b18ea414468d8fe51ac6405a98cd07923ae0e04957539f999256e2957d2af20f24aec8eb8ddb273d3f764b08c691a96367c7348c4d0b9a1bec86d8853187a3dd47ee8fd51bca3c5c9ff928b2bb2238c78490fa9fe3359c6b28c4b18ea129c7fc8ffd0de241447f28d63202e3d4c7e18e1d1c7a36fc6de8dbb1b7233746a58e691cea313490f910f1e523fc422f894916ca44dc7cb931916c21a7c85291bb2272401c8909291030d4c663788e692632359c6b28c4b18ea41447f28d63202e3d4c7e18e1d1c7a31a48dd8e95277625846de8db91b3e39a4770872f058e3e1442f90311ec64c347f685091e2e48ac9458f0911c647da9ddd0071d2a33747348e752242))) (q (ReplayFast.packedGroup 6 0x1e2463d8d1b1ace35947e18e1d210632c4803872f1b7e36f46dd8db925123f647368c4918da17aca898d9b0e5e1f642538ff91ffa1bc48288fe52862555477090e5203642847da856b128e10d45418e951ede466c5fb806f23a64a2c98a8f971e2e3fa48c7519b9b22466c82b5513a14a3a6ca89916f23ba3c8458a92c71e12524aa24d4712ab31934aac931d00dd466e0ab9116a33b068c4c98fb0a1cb3b847618f7928a932c66668e6d1cea31b466e87891d3e32c474f8c4910fe4394966912099634774470897326f64b5696a9295a516061a6b8cd091ae2487c8878f4b204e346a727cedd0fe240329c4d1e328e94d7689094749ae338d47d391771f8644a46b890471fb6312ca818e1d288655549ae902b2aa94d7668a90ed2a4a346c8468d0f1dce2b6c3978d9b26ba40f44eb953b28e24e243268c6b10fe2fdc967928b1d0637fc7275389a636420c7c98fd8a6e309549bb504b8a6646ac825923b805648ea6e5cb0b2155428681e90a11f5a00ac6e5520fa1be4bce0068c39207a42847d6802b25e54a4e752929117ed56966cd935ca1d719346358cf321d53e466a68eb516b656947c8529b994e569aa9dd53b2636420c7c98fd8aa772fdc8e99077225d474e635800f1ce24a2a846d08d21063e4c7ec500d83464ecc57e8f509b2333340a48d909a2b505c6ce8ee31d6a3bb468a9417199a3ad4a928d1b18d64034a3094710c9a422488190831f263f62806d4171b3a3b8c6668eb52a4a346c6358ffb1f961fc41fa8e4d05ce57040d1800d109630e482f947125fa49bc7b18e5922924bb417991c31de6475c8b78ec717ee4904806912f02f206e404c93a3205a37048e94d159a1e3af456d872f27c24d7442f8f79207a4f1c61c9237213a37c491f50899b3a3b8c6669133189a312c43f8bf7259a40349459121225e3a0c7e5937d0fe257043db8c391cb2470c8fd82872b9d5186a0b8ee3199a3ad4a928c6b189a312c78d81a31c9a3f2c7498b2722422ae49669297190e21fc4af8c991f52467c79081491cf651849258f17001e44bc7319077211246b28e9cef523a53fee6268c4b22422ae49668c8710fe550a6e7c85f1b9e3fea768c9932af54c6e2b095429bff3334535856126ed423674c8ccd14d615849bb908d2a8545de8238e889ae3411c6b88c4b25ae540c8bb902b2aa945de8bb8fd9208e3e4a8bbce351f4e4b5c7e18e1d1fb6411ca928e692aaa31aca21908326e6541433790b317ee01bc876928b262a19349e894711f964a1468785eb27c146663268e649ff73de4921529fa396474c386902ca5a7411c7c952d5999a45bc8ee842511c24994831937aa50b3b6417383f51a3631ac734950517ee4a2c007912f1d721934a3884491e2e36740379315250a21fc96a92d3259a203c950929f253a058c3378ccd2266312474f937b26fa42ec83a91f706023ca4898938d1e1232944bc8ffb18d62c2c05091792332423c67891770a2e0b3a7fdd5cf023a3fec6ff884aa5af411c7444c4fa02a438aa21cd092026346c887921f2886411c7c98fd9267a34248098d1b221e487c71a8fa71ea63f0c70e91291aae411c7c98fd926e643e49728c4f25ae540c95190ed25ca355c7c98fd926e639b473a8cdd263639d49728cdd1cda3a64933531b9ca651b47e58e9124cd313e9728d571a12404c68d910f243e411c7c98fd926e638d47d38f531f8644a47368e752aaa337487c927f2a3a51c4abe8e5326de43b474d9266a88734248098d1b221e487ca218d9f189e4b94840931b031a1f945e190471d1243e47c994171fb24c146a4908312c222acae191eb1a1e004c1168cc91cb23dacaa490ed14d63a649bb8c991da23b747e58b2719f23862627d4431b3e34248098d1b221e487c972818d0fca2f0c840931b208e3a2487c8f93282e3f649828d492106258445595c323d6343c0098cc91cb2313c8768a6b1d324de49bb8c991da23bac76e8fcb26962c9c8868e190b0e3454a9d4e078bc2367c03884f51dce570c3978f851b0610d47f191df1c0e1c1a9a8d35123d94a8e45585e12aaa3b8c8738c391cb23d4475b9429225d4d8ea388be709664d8a96bce6d2aaa31b4887921f199a50a49239497225e51c40d1902f09b254fc876502f911e31b4817557d9aae411c7c98fd926e639b473a8cdd1d3e499aa26d3a323ad530e4478e6d18da1e246669247205f495450b916e9da33ad47a887f122423f2a627ceb51c9a44847e5531b97860634a218d9f1a12404c68d910f243e3e9c71a9555210251048238e8921f23e4ca0b8fc31fb24c146a4912921062584a8e914528e243b437d913923d6343c11691211ed657047e554439a12404c68d910f243e510c98d92e521022f0c8238e8921f23e4ca0b95031fb23ad49828ccd189e420c68794690e5e366c3f88fa31f963de461c95491da14c6e9728bc3288634248098d1b221e487c7d39081208e3a2487c8f93282e540c7ec8eed1d6a4c146669083189e343c75e8ee70e5e366c7d1885f1ef230e4a3487f11f964f1c93c927d1be24274768ced121d9440e63382f31f51313e68490131a36443c90f9081208e3e4c7ec9083199a55546338e351f4e3a247e1912921f2505c9828eb5031a223c7d4954322420bcc2b08fcb28e243b40d18e4ca8874b944478d092026346c887921f1f4e38d4a2090471d12) (q (ReplayFast.packedGroup 6 0x359475d9555205622ac94490472afe4ffa8e4cee320ee275c0e183e5219a3d8c7b593112b6a472484e853f22e5424e6648e9914d64ddaabfccc90de22f0c0c6943f22423adc7d98e4d2afe4292a24c8ab0de206346ae8d491d6a346c8f59407002641447ec8e59200e389c8908fb29c5b38bc7f3901698af1f642538ff91ffa1bc46b88c811896540c6669289208e555463593ff0a8e223c8158c572aaa40ac3ec84a71ff23ff43788d711902312ca818ebb1aca4a2482393ff034638b47738d9b0e5e3e2481e89d720ee50fa716d02b243e31ac0c6888f0fb2129c7fc8e2d18d6063444787d9094e357475a8d1b280e41447ec9007224236447d9944920ad38b69fb8d1b1c7a3f64828900722423644a1f8fb320ae3adca244c579fea0bcc326910327c6491c68d8e6d1aba38bc8288fe5202d512676e87f107ea403275dcd711d761f642538ff91ae24a24823955527fe35747fe86f120a23f94a18951d1fea38f47ec8deb1b7a36e4a248c4b190235946358bc32056315c8038e2d21263452716c7d9094e3fe47fe86f120a238f49ff955518d635c49449047189632046b294491aba36e46de8fd91fca50c4a8e8ff52056315c8038d9f0df639a45e18e2d189635c43ec84a71ff23ff43788c811aca414471e93ff2aaa31ac9449047289235746dc8dbd1fb23f94a18951d1fea40ac62b90070e5e25846cf86fb20363b8442f84351ec648a2716d0a51d36332c8a293cf202e3ecc7178fb729923de40098e2d26313aee6848d1aa1273af46cf86fb1a3e36bc80d8ee127c2217c21a8fc11ef240f49e38f63255214cc0038ba9002630e4ada8f41020214fc8b98a65212649ac75d9237135e3bec77890951c9f0e348d84e2d820256d2849d44d0d7e3bf48498fed239e2d442c59094996f33c46678cb6a89b3d8c39789611b3e1bec95d95d924f63c0c0158b5126863fb46cb895521b5472635f8efd239148a695c90791cd20aa42539247287e3c5c7f692291e521c3435f8e9521f63ecc7da8f092bb2513262bc9610df639a437890511fca2f0c0c682a9094e332474f91212b96491ca1f8fb31e1a3c5c9148d1512c2367c37d8fb52b8256c4006884b1b0643347b195b51fda14fc7948c571e12475268ad0a516c24514a2d5229a3ee463c83a8f091e5244dc7f689791ec648a2a24d289208e487c3ec84a71ff23ff43788c811896223ca8194491a2a35746848d1a9a2b38bc8288fe52862541480b4d71a21e487caaa90472102505c71a8fa725ae3f0c70e8d71288234544558d491fb6367c4b095c323d638b468752c78892573aad3ca6b2b4d3456887921f21024b5c6259503208e505c6b894412a4a38d47d38fc31c3a55549ff888f2886333468a90ed258e51c488190831f263f6294dd29b11c251a478487f1233e3f2a963cbc3031a223c6668eb5258e3334635944f224236447868fcb1c9e41ba963cd0f28d21fc47e591e30ac23e8484152f185e645ba7f4ce8326ed4ece0d18d9b276610d471455a1999a0524ad04d15a21e487c7ed8fa7205634526b8d10f243e4b5c82393ff189635c4a818bc31fd2420482395252aaa4ffca8e94711c6a3e9c96b8fc31c3a505c9788d0f2a264b1a7f4cfe921d935c6887921f208e223ca8290831f263f629ffd3ff1ae2409c887921f21014ffe9ea910f243e38d47d39177222f3f0c894516198d619346b3535da0c64c549898c491d3e4d729efcd9f058e1cbc77093de9ae335c490f9027221d527667888d72939409e7a58d09204e346aacbc8ab1326565a6dfd26b1bd636fc6dd916122e6445c69e80c728d23ec49ff8ed51d6e1f8c77b93429acf4a548905597820246f4acb95b49acb1f642538ff9260a4fdc68d8d651ace57267e18e1ca477004c7b38f791f7207a491d51999cd231ac8cc54939d3633449bd4d719ae238d47d391771f863874a498d9f208e505c7ed95251a3655546a488ab12c247acae18e2d1a1d39266e993a2a4473524ae14e2d9d6a214c61e8013278a39647138fcb2242061c8e9912f01324b02907cee1241d4bc66a49138a9275104a498fdb208e38d47d391771f863874aaa8d7128864bc4a0b8d491c5a36a4a0b8d491cd2549468d913318d631346258cc91d3e544ca38864d21d64a2c98e818711c64484ae8939f1f963b6492992230c2e048c85d95cf12923922716d1391a1d4bc68768a5128ee3e4c7ec55b592c247b27dbc1d51db65242a89d5130df63a7c6a48c9d193256c47e59121164e2ae494b8cfd233d524e7348fdb208e549468d91331c6a3e9c8bb8fc31c3a55546358d712886505c6a492c728e2193494585c71fd243b46d494931cd231ac326928b11c6061c30b8cc91d3e43ac9cf91212ba2463c7e5922316ca252476c8e492b9d524e89c8d0e9c9344bc08e8eb927623dac7a085fb17c620047248d0126614b1e82394171cd239d49638d49227231ec68752c7a1da3a9474d8fe92522171a7f4d1451f42420a8cdce691cea4a442e34c7baa261bec6a48e69281a56c47e55513a1063e4c7ec55b19b522584ad895c09ae335c4a898c7b243e443c68d90272265544e8408d70a52739b473a9292a89331e488787d9094e3fe47fe86f11902540c66690511fca39b4aaa8c6d191231eca1887892892555463c8c75221e1f642538ff91ffa1bc4640950320a23f946449431199a) (ReplayFast.packedGroup 6 0x4c740c385c70e1e4e7c9be937b0a16098c061926526f233d46828e24a1d704047dd525b9cda33746358e7505962e9c745925aa5673a647368cdd1cea2d848cd93770186572c9488186a4d307246cf902b1cda33742c09289221e54946358d5724d24acc8878cdd1cda07249348d9f0b0254948998c6b191643ac736910f18d64a546788e9f1cda33748998c6b1cea0404963926504c6572c9488186a52b40e432692952ba143ae8758e6d18d6040429f92c72032330c80850eba07219348759161263a3f2c661848307ea3b64ae0842b2b9e0a9496d92aea56756d44298c3d045a4acc7b192711ed6570486f90d51f963b2c76691611ace51c478b800f225e3f846fa935509364b6c847d02d2399330e04f8ba724b540468089326a58f39b4635935d263a027c96352699d3e367c73a86fb1a6640e48cc91611f963b64ae08c392292566473c8cf724d14b7e6b890471aae4dcc7c98fd89d773e8499e51bb9cd2491a96ad0471ae2357c6b092d51ae23b4c7a68ccd208e4a24a92955518d6510c8dd8cdd1cda3e4c65885e1201a43b426c92931b224bc4837947128c64ecc72951bb9ae2411c6ab93731f263f6296ace1d1f863d4c7d0933ca7671cbc9d9546398d633348ee897311c239d474c92d528c54a4e7368c6b17ee4a4c8e9928b1d1a3a64897864d1ca63adca388e6315b61cbc6cd91bb292140362f08f931cda3334944910f2aaa31ac771907b21ce07247298c391cb245249b7818717ee44846c88fcb20de0fd47798ec51c9a403475d9039192622bc96f536f98d6474c945912f0c9a3adc73191c29963411c7c98fd9267a3d4c7368cdd199a5494aaa8c6b1cea312c6ab93f724fe32c4729955928e24dbc8768e9b2526477458a897329e60ecc2e38cc31cca04a4812555998d6556296fc2f318d6193496f88690faa4c740378d91211e17cc6798ccd22ca3c1423d80811dc6549489992891ac645847e5871d2b9e455c81a9231225e396475b828723854fde99e93730f1249fa6b8cd7122ef4f54887921f1c6a3e9c89491771f85337e15b917898af3cc49a152f198d64bc275dc1a322de0bcc81c544da4de34f44bc902d28994ffe66591e29e8f36a47a34d659b46483a7c8ceab0386068c7c88ecd20ed35c63ec84a71ff23ff43788d711902312c6b28d1f2512411c90f93ff020a2f0c75d8c571156337c75e8da51dce4fdc6dc8dbb1bd638f47ec8dbd12c21cbc7c295c310be10d47e08f79207a40c46c18d971b2649ac7f19079255a4adc95c85c90026275cada8f6f1eda040415289191f2e50ec77b8ff520ae48ac7d993c726d222ac77389610e5e36947c2885f2062570c6cb843520f24ae481e89d724563de400995b51e4230e478593df213a251c391880120823ec476a8bcf1a7a44dc9d381db056e45b47989343257d4da68529369199611e4748870726f24d9479d8dc11bb2471c95d83a527953dbe62b8cdf1b4a312c6b887d9094e3fe47fe86f11902359475d8ee7251236f47c2903d13ae10d495c907910be49acae18d9720621cbc4b093f720a23f9471e8fd91aba22ac9ff8bc31ede42946658dbf28be4eec8f18fb31c4e48ac75b8ef6a8bf35c47a594431f754f2e20493caa4571fc47138fb124563b5476291d928be376c9a1927a9b7f312c3ec84a71ff23ff43788c811aca36944558ee71f0a40f44eb9289208e41dca1f4f6f9b4a22ac7738f851ef2004cada903d13ae30e47e08ba9088610d495c8f6f2b86364c6cb885f0e5e25846f58ebd1a3e4a24823921f0fb2129c7fc8ffd0de23204aaa8c4d28864f849ef909d278e251c6df8da51dce3e147bc8c39213a22ac9f080132b6a40f44eb8fc11752001c29984352572217c93590770a7e45cc53287cd1f6246a45e78d3d1daa46c48e78ef11b8241626dfcff51b7e27341ed95971a2a193419f8e710b6640d268acf971d6e3d4493c8bcf1a7a3c0c9d392beab2f3eec7a552bfa57e42526ded02b2aa94fde7738da511561f642538ff91a364fdc6a48f94a893305458d927a99bf3aec6258d710fb2129c7fc8ffd0de232046b28c5711564a24823921f1e96555463593ff020a2f0c0c6944319be3aec6258d710fb2129c7fc8ffd0de232046b28c572512411c90f8f4b27fe510c6cf896128924fdc68d8db91b7636f46f58e3d2b2e41447f290071a2a55fc68a8d710fb2129c7fc93f718ae312c7fe86f11902359475d93ff1c5a39c468d8e3d1fb222ac94486f11cea326464e90710fca3a4c5938cfd233d41c67d990711d4a3a6493350719dba41c48524e2d9c5a324caaa800f067e39c481a557f9f2e55fc75b88ab239155fe85293bb1f75337e7fa864d19be4fdc68d8db91b7638f47ec9051200e3324a4b8e731d0639b4738912126f643ac7168f971f663c343f88e2713ae070c1f28afd1fde43347b18f6b26221724abf8cc91bd636f46dc94e1115640246d4909d2b6a33848b984db02f23fb2a70d0a5212629ac1af93792b9e3cec1dc94e0aaff367c4b0957f1c9a56d495d90a51e423c64a1e835f22fa3cecae78f29238d337e32688ab243e3d2c3788c6b0a8e06343ec84a71ff235746a48eb51a36337c671940720a23f648038cc9292e3a0c73891211f2e3ecc71381c31d564f149f188b5023a13ec6744d159ae21f642538ff927ee346c71e8fd918ae312c7fe86f11902)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3eec08091eca567332c959500da21e487c96b8c4b1962540c71a8fa71f863874823955518d645dca21900d1ae2555496a910f22ee487c96b8c4b1962540c8068cdd13b639a471a8fa71f8638748238e75288635948cc8cc91d3e49a493390449ae340e4a5990451ae23324934500da43e355c9b98db71fb135c69ef919899633334887921f1c6a3e9c96b8fc31c3a411ca92955518d645dc65885e11ae243b4752900d1cda13647c992932b42518c978906f23324ecca38500da21e487c8bb8d5726e636dc7ec4d71a2ee443c90f8e351f4e4b5c7e18e1d1962411ca21900d1ae132c6887921f22ee355c65893731b6e3f628cccf931ca535c66ab93731b6e3f6275dcebb24fd45de887921f22ee420482394171c6a3e9c96b8fc31c3a312c6b895032332343caac90ed2b86510474d9177208e4204a0b8e351f4e4b5c7e18e1d2ab243b47528e752446510473490632522171aae1cd492b8545668ac912ea0c7411c84094171c6a3e9c96b8fc31c3a556487691451f42420a8ccd2d5221e487c8bb92d7189635c4a818d9f1c6a3e9c7e18e1d12c2420482394171a925554a21919920c6443c90f917725ae312c6b89503233238d47d38fc31c3a420482394172aaa3a7c8cd8e691a9231ecad8903922c23f2a8cdd0ed1d4a466c8a290831f263f62831d4411d6a569c8f58013045a39647b58e272a923f2c8768e93282e54948999121030e418c8e989a3225e047496751999992367c90f8e351f4e4b548bb92d71f86387482395252aaa31ac6268c4b2102343445586fb1a6a34cca2090391cd2466474f864d22c24a2c9248737076606ec7e581871022572c06193911bda02ec898845f2176321a9c8d14b21da45149bc94b92721452eae08ed922954b3e66591531f75569e6a488ab292955666a49138a53719249e89513993a39029c8c64d18d64a2c0c395b926fa34049c84c7baa2631ea6b8d10f243e45dc82395551ae240e4666929b2ab243b4ad392cf0ac2420c7c98fd8a59f193463592f110fe2fdc9678fe925154a6e66682f31c6a3e9c96b8fc31c3a411c635888f031a1f94a4b94b322ca39cc73d8e832882238494d937b1a1d55666ce910f1ae240e490f8e351f4e4b548bb92d71f86387484090472a4a5554aac8617250a4b546669555221e35c481c921f1c6a3e9c8bb92d71f863874840904728864b4ca2092f31b3a505caa48c3922923b8c75a8607199a1934a92913318d637a443f9089259a3fecadc8fcb07ea1fc48eb8d012442052c9989224a5e7440c8418f931fb15566687872f2ab25104aa48f571c5155666668c4d189639a48cc95590cde4942942d02b2aa941fe6ce8ee320ee41fcaa44d71a21e487c71a8fa725aa45dc96b8fc31c3a411caaa8d71250a51040d192f322ee443c90f9081208e505c6b8928528823ad471a8fa725ae3f0c70e81a32a4a555484690ed28c239347fd8fcaa5e7343c6cd8ee725e6428487689d72a754a1682392d31a1e4a1471a8fa725aa45dc96b8fc31c3a366caaa8c6b216643b4303920ea50b420c7c98fd8a5a745dc7348e351f4e4b5496b8fc31c3a420482394172a4a55546358ded28864b4c7ec90830cde42cca0690ed250a3f2a6b8d02b2aa94bce7738da325e6552296ad2d51ae2487c9ea910e9ae335c46af8d6125aa44a47e190471d11524e6f38ee30bf6156c84e884b18724f3472c8ed51ea14b566b892d5243e443c6b18d091a3541f60e490691dc641f2a5cce9f1cd231240d394b920ea47dc9bb8c730186524c564535da6ba01ba96fcde122314e26624927f28ee3a6c9c4553398d60b2c5d39532a9274b34a4952d59ae2411c7c992d51ac2357c96b8fc31c3a4b7c6658cc921da4f7c72952dfa5aa55546b8904725be3e4c7ec933d1cda35846af92d71f863874944910f18d6510c7d1833f28ae4f7c8768fb720721934a8e927f0bc251a475b912f120640d2a2bcfa325aa35c482392df1f263f6499e8d611abe4b5c7e18e1d1ca6515c8239289254655f493f5457a1da39d47368cdd1d32499a7dbc2c70e5e3c3c5e18d9f0b0254948998fb724fe51b48c594571f96264c1c68e9122a63fda7dbc2c70e5e2f0c6cf85811d362d8492a952d279e3cac8978fcb09063edc42f84351ef24aec009944ca33b04048ce8e5b2b693e8e96a8d9f2aaa40ac6b8904725be3e4c7ec933d1cda35846af92d71f8638742c09289221e54948998d571ac6510c8228fa3208a367c2c090472a4a44ccaaa90eb1b3e39b4a9281c924d249fc2f088ab1dc6439c8458ff1001a30e421590cd1cb2452495a95b51ea229b47628ef31f9645849b150eba1da3a64959927f0bc222ac92d8e2528e243acada88530026576472c919d26564c9a7d1ce530e5e0b1c9ef90ed1f4639b48878c6b1892322c74d8b6124b649ac163872f1b3e1604a92913321d656d442980131ece3de42e48f851f723edc7658ecd03d23f2c7fb93cf0b8e54bc812912f1e563f8424d8575237a35cc95d526ba71240e27d1d27f0bc256cca34946d2316515c7d18d971daa3adc7e58f291e32217c21a8fc11ef244bc748847924d6004c007890324b656d479090eb20723bdc70a87230f464f04a3c4e15a4e2385492193cd1e764de41d985c72642418462b916ca7134664375873707664e229efc1c927bd389674c8e6d19ba31ac73a864d2516) (ReplayFast.packedGroup 6 0x36947708ec31eae3dca90ecf931f963f64a3b9344a9eb352ca7350f5a1ea3f944b192d527f253d496a9133243a411c90f910f29f2509290ed2d5243a43a47c98fd8a9eb5364a208d5d29e954f6528953ca43b4874693930d25aa55546ae8d1b221e487c82394d31a9244cc6be90c728e24fe47a9925721f25474a0d8880a9a743b49fc8f531786451499a8f931fb13e3e76d8f8ea837506c74a94d31f95506e9fc8f531f263f6499a820329a63f2c4af941aa18f3b846d287f71d86431c7bc856b26914c3698692d51a22358c68d910f243e411c74793f9243632ac74f8d571f263f649b98cdd1cce499a7d0cfbd1fa14c3696a913325ca50926fec7a5039236a46d78d6323de214c61e822d1fc649dc7b5870721aa37f46f9927ca1d34fe48748f52a05f43d48038e8f1c7a53d482354d7a08e535a688d0f51fca258c96a913327f25554688921f221e53e468d8d5d1c7a4874a6c902f200d344689992d5208e51047478d111a4e4b54823930d031a4484a698fcaa61b4b5497294249a2343b46889132a05f06346e48dc5199256f48178c6b1cd24c349234d11a7f23d4c6888bc3228a3e8499a4d11a5ca50929d0ce91274143a699a8c7526e5349e68492d51a4e348470e8d2b2aaa43a46888d631aae346c887921f208e3b4c87c94b520e62204834941921d24b546888d631a36443c90f904721f2355c83988811a4e348470e8d2b1da652d49f492d52266223c9729424a7d33b8c96a8d631a36443c90f90472aaa319c8998d7d214e2c2c17981d128e24fa40c6906b1f9644847478da329223dfc42f8f79282a30e472b909d213e54d29f4d2e5284941a68768cd718ce4fe4353906923ba4fa47c98fd8a223319c8885069a266223c9729424a0d73b8c38e906b20f210ac8348dab1cae5092a21ce9328853dfe771949117aa3de481e8c3913ae3dfc8345419a5aa44cc8748d111ac6346c887921f208e349c6908e1d1a563b4ca5a941927f2355c90d90f920e6220466686a721964dcc6db8fd8a7573a6c73393ab23ed41ce63b9072a833223c97294249a234b546889047243e443c89994f9284934466889289221e487ca6b502fa7f240bc9998f9b18ee31e4440502f98fa31fc4404d11a1d24b549fc8f531a4e348470e8d2b2aaa357468d910f243e411c68890f924ae52d44408c67205e223ca0c8cb1111e319c89990a71e422c2c17981d128e250947718eb51dda36046bd8dc91afe371472b8dab19ca4124800899317c641546b6909c996343b46588f931fb1506696a8d271a4238746958d5d1a36443c90f8d11283252d2658ccd71ea64cd49f48cb0a05f4b5489992e5284943d696a90f50de24142721c66f2a89487696a913325ca5092a6bd4d720e55066aaa90e925aa44cc9fc8f531aba322468d910f243e411c87c9257283222049e98c6727f23d4c66686a7243a223c8ee866f266a3e4c7ec521da5ca5092a21ca0326f532c613991dca1d34b5489990e9243e443ca7c9424a1d34b549fc90e9208e32c46ab921b1a4e348470e8d2b1da652d47ed9555199a510c68d8c6b1b0235ec6be8d7f1b5e3b8c6ce90e7001a212c97d921d111e50a46c8912f20de3adc8618e4324f1510e8769443205e3e4c7ec502f98d64dcc9f48e6d205d510e89992e52849390e780927ca43b4874899521ba5023e8490d4cb1a5aa43a46938d211c3a34ac65892d5208e51047218fdb2aaa4fe47a994d720e6510c6668d1b27f23d4c6be8d9d201a36747718eb51dda333468d8c6b22664fe47a98d811af6349c6be8f931fb24cd4acd888f031a50a46c891031f524344890912f1cc641bca388f2103a23f2cae082e7001a212c61c905f1f7a4c048b192791cb245242e4934f1e0241dc722927d1c0638146fd8f1f238a13ac9db9414ab3744cc9729424a01b3a3c806888f285244bcacd947122064cd47c98fd8a01b44cc9729424a88743b4a21888f26364cd47c98fd8a88744cc9729424a06f335c2b09036a05f40bc923559b9dc6566c5ea8e61a07a275c83b4d6d9ada0d6408e800d109630e49839279247245ea90ed2e52849390e7ed92d5208e5554a6b8e4327f244cc7a992c91b5648747308ccd18d644cc7d481d11cae5092730d3351f263f62721d0ed1c863e4c7ec4e43a2664fe47a993352636223c721521d911e4b94a1250e9a5aa44cc874921f221e53e4a1250e9aaaa4b548998d271a423874695904721d2355c76994b51f263f649b994c325ca5092874d2d51a4e348470e8d2b19624b5482393f922663d4c8749505266a3e4c7ec4cb19a2252d2874c88f25ca50926f6c1d51c514b5696a8ded21d145de6ce95489bdb37b46848d1aa1d34b54874910f243e38d47d39177191632c48948fc3208e2fec87c921d18ee39847c64cb1a21e487c71a8fa725aa4b5c7e18e1d22ee312c6589503208e5494aaa9443201a381c887921f1c6a3e9c96b8fc31c3a22ac2f090471b52276c7719549187239648a48f5127be39cc762919926de3bcc0c391211f95381e8768ccb1c0e466493493891d3222ac2f091331b3e496c8ce8fbaa71340e4a998e24a01b443c90f8e351f4e4b5c7e18e1d22ee312c65895030b02411ca9291332aaa322c6ab94431d7639a480690ed19963a6c7c98fd9267a4dcc9c494710df64acc8cc8da524b61cbc91d8d70a4d3355c7d093729ae3)) (q (ReplayFast.packedGroup 6 0x31b474c8cab19963a945e18cf124c605449bb8c8f24cd4d4e72b853f23da214c83c956126ee323c9334fdb98da39b4a4b4d6f9ade3ec2964c5a72b39486e96a913325ca5092767ce8f1b4a3b9c86289c52b6642c442f903d1ade2b8493b89d71d9e3d42a6bce931f954a2696a91332512411c90f910f29f25092944d289221e487c90d94d6a86f0d7c1659436a84337246e28e9919a250849be521ba512443c90f930d2266349c96a8d811af635f46bf95551dda3ad46a4921b28e24b246cf8fdb21da4d4c8178bc3031a332c9fc8f5324ae352487c8e99287a42dca27937d1e763e4c0fa80c30a163f6444093771cae4cd4a14835f225e571448c9568a05f40bc77390c5138a37e485e5353a5aa44cc97294249bf3217c81e9271278a49dc93c89d71bf246a425e87a326a53f6e69392c91b3e486c96a930d1a923ad47769289221e487c7ed91331b0235ec6e48d7d1afe34846e28ee3197640bcad5818d22423f2cae082e7001a212c61c905f1f7a4bec9819307278a49e472c91491bf248e472293c924fa4ef48a88e031bf612f43839203076a46a2ad5d2e528494b2690d947125aa4fe47a99257261a349c944910f243e3f6c87c91331af637246be8d7f1b8a555496490ed2b5640bc74c8cd127de3b747e59521031a4df4a21850b0f6e22047ef8d9f28524cac8978e5716b637846cc5521a5ca50929f7ccd11d32352475a8eed221e487c7ed8d811af637246bf8dc527de06349be8f310a161edc7ef932b1cae36b46f087e12a42366493b92351fa64b045ad86b71dae3f444a5917aa7df4b94a12521ba61a349c6a48eb51dda4b546bd8d7d1afe3714aaa83cf2436369486290bd27de4ee290dd289221e487c98691331a4e4b54817921b031a2f0cab58d9f21da487476e91211f9548769fc8f53243a534c6e48dc521260d7ca57521da66a3e4c7ec53b990be3de429f93c524ee37e49dc54d3879e352475a94d2a59332246d492c8a4374b5489992e52849534e08089931c76396c8d4556b9b3e0f3c6a48eb51dda36046bd8d7f1a423714771956b21be00344258c39260e4f1493c8e591bf248e483b917aa1eb0404864530da5aa44ccaaa930d21ea358c6ab8c8b1a36443c90f904729a651c490d8ee11db643b490e9424a79f3d5c9ab521ba5aa4c3487a93f91ac6346c887921f208e486ca6993cf18be4b54899942525aa355c6b18d1b221e487c823907321f25554a38951d110228bc48e81051a4e1e946d28d811b9235f46bf8dc526963e4c7ec937329d24b546ab8d631a36443c90f90471f263f649b9934b20e643e4aaa94712a3a220451781051a4e1e946d28dc91afa35fc6e28d0b25322d8487681c91ee6003481e92fb26064d5c3838f311e66460487f8e5719e2235c6b552999bd24b546ab8d631a36443c90f90471f263f649b98e67269641cc87c95552a3a22045e182a91a4e36046be952d268a44bc7e58f0107d24a648a69079085608447b990ed1d36332c9f5953720ea455479484e11e7644c47a49261214553a6a748b6121da07247b9800d109640f497d927d26ae430c3838f3120de47a4799832b159a2e5c8b590e11cae03cc6b554e99cce0aa43d2913329d253249a28f451f96339468283e9253241247a4914d200245242d39230a3033cc488c875f20de46042708d0527f54a666b18f090d464a6487d4c5fa5aa44cc9729424a79f534ca3892d521ea355c6b18d1b221e487c82393f92436322c693930d226655549e790ed18be3b6c90e942498bf317c87a8d631a36443c90f92d52aaa349c986904727f2486ca6993cf21da51c46d29133284a4fe46ab921b1916358c6be934b25ca539490e8f9305523cc47ec935726e651dc42f84351cce53a493e907927d634345fc8ea709c24fea8c0c259159a46029d5cd4b077247ba62fd0f51ac6346c887921f25aa5554693930d208e4fe46ab921b29a64f3c8769471191644cc62f8edb284a487683993f9243643e49728f93055254747ec888126e6399c90e4c5f9b4a352c8f9885f1aae322c6be93571e625094a72d3f924363a6c83990f925ca3e4c15481052a3a3f64440937328ee399ca7291f7046e24fc62f916aa79f352ca388d5720e643e46b18d1b1b4a44cc6bd8dc91afa35fc6e28daf1dc24f3c082951d11024eac6d28d4b290e3b846d78d7b1b9235f46bf8dc50e3a437c006884b187210ac81e9303260e47cc8a493571bc251e47539118a90f355c83990f928e24f3ca8e888105523b846d78d631a3635ec6e48d7d1afe37149a58f931fb24dcc7338fcb1d2a10a4a4391d5225e3ca422f84e122624b7c6d78d7b1afe379c8638f010f064c1c67f93bea5bf35d4a08800d187240f498193071cbe4d5ca7992dea7574eac6ba9411001a417c866903d26064c1c2e4935715c2378402c8f31223247bc3c78b7f1aee47fc837941504b22b345b29180a7573b848f990c7109606d47a054f38f1e3bf453b911c9aeb36bc6a58d6324fa51e461e884b1fa6437c5708d7523dd4f3e89992e52849431e7708dc91afa37148f9885f109623249ab8f410e124462a69d2d527f243d46ab8d631a36443c90f90472436322c693930d1b4a35f4a6990ed218e2f0c9e794771b6e3f629e7cccb1d3636046be93cf29e63c4c7c98fcb1fb23b6c9b99491275610d4784946aa18f44cc9729424a9a7) (q (ReplayFast.packedGroup 6 0x189ca8c4f3d98fa56f48928f3c9acf400c7ec933ca81349fca208ff51ffa3aec37890a529624a04895950328124a04895942b24fe4cf47ec8ff91ffa1bc490f8cc91a4e31d471993d318c6359c0c68ab9030e4b34972929710fe1c14aa18fa921a24ca464c8f212a81359e6318d9d243e44847d98d672b82212c755935c9acf4b946728e1ea813405c8288fe4a6bb57347cb4f9b9cd2367474f8c751f3635349ae818d1572061c96692e5252e2c5c38290bb1e5225245b28f9726523ae45ad93af278a410c42594092b823f5c7d987b7109e1924593919f1ace39f46608e76a6bb35347348d9d1d3e33249be912126ba1edc7da8fb321763b644a48b651f2e4c2c99b4f71a256540ca158f7127624bfc74f8cc91a4e39a46318cad2106572c9be8fd911c246b48b292531f264c7482382491fe94bfe5fd93051c5e3ff43789282a76344ac7b88d27276246b4a8253b182c619bc8958cc917f64d7c98295bd03ea080ca0b8ab9259a411c953887f162e3fd4a62862721f5550649b8d9d1a4e387caa0884b2b823ecc59393b11aba3c5c11495a925fd4ec6749919f1cf6492aaa0cd4d1d564f147cb8e732a814c1e75f8de5260d51766648c7502c641447f2933f27a6318c8ee91ad911e4b946728e1ea7fb31e463f93fd27b5400e7c98ffd2149556eaad8f531ff24fcc6938c7d2006063497291aca0072fec6ce95bd224201cc8928f8d1d5a4864006933f2b82400c7f2555b9a4e556c0c692e52359556e7fc8ffd0de23d4c74f8cc922424df49bd8f0d25063cc46938e9f1cd24d747fc8ffd0de2367463a90bb20a23ed47d9955b1e523f94ae09445001a212c80a947b1d563e5c099945d1a664ec28d6cce51c3d4ec669e91b1159646aaa2ecd9d2b8230e48a48d4d10963b648a68ec5278a24dc2698eb324fa06246f09086a507405c8288fe4a7e7405c7f28ffd27e54d7615492e519ca387a67fccff21093ace99493370e0a166c72b524f9ff246d471e8fd91af6487c74f8f0f2256540ca158f71249e44aca818f711af63fe48da8e3d1fb250ac90f8d271ffa1bc46568eb32256540c7b88e9f19923c3c890937d26f63c34470935d1e6236747348c631e3654143378fb317ee01bcae0928325164c540068f1719d6463c97b9015272a3ca40999337157651729aed35d15be3cc46ce8e6918c644aca1590511f6a3ecc9288c871fca3b64ae090f11cca141c80b800d18723daca718f1719d638bc80a9149266e4c146a6893721c64ec47948ec523aa3c248a64eb3a14a3e4a927cbfb26be4c14ade81f5282e3ff455c92cd214a1bc494b8c871b3a2c5c43f86a70cde080c8b391f721f6493c7908e7b1cd63ca478c8f97069a467c7da8fb31db2515497190291d6646b28cfc95f233d32b655c92cd10fe5414643535d9cd2318c664935d23b93dc67b88cad26bd51768718eb3235d38f674f8f1b1992349c71e933d21063d4c63a8c7f2a064dcc3378d5b1ab24c146a68bfb18c6550c734945d10fe01bc941928b259a4c5478b937d23ee463c83a8f3119d63c2479493951e4a04cc99b8abb21c60ea44cc926d1eea49bc8058f23126e2aec7ea88651bca3c7489a91370916502a6bdcd271c6a3e9c840904721da35ec78d8d9d21f23a7c6648d7d1d12505c84195031f864c148948c632a8639a4a2e887f00de5034941928b259a4c547e58f1726fa463cae08f3119d63ca40069395202a04cc8718abb266d46d6887921f1c6a3e9ca20904721da36748da910f243e420482390ed1af643e478d8e9f221e487c7d38e3519923a24a0b90832a063f0c982866f02c644a46248c632a8639a4a2e880f10fe01bca06928b253a4a8496693151f963c5c9be937b217647dc83a95c11e620c047948ca5271a00347068c4ea36b40e48da8d7d1f263f628dad1b51f263f628dad0f919923a2484195031f8644a463191b52a8535f687c8e89210619bca814d7b9f263f6299bd33726524b566e090489a4f342469392d51b0235ec6be8d7f2aaa44cc98692891ac6346c887921f208e486c0c68bc30a8e28bcad9921b25aa4a246b18d1b221e487c823930d1a4e35ec6be8d7f2aaa352c7678ee31b5236bc6a58d7b1afe35d48f9884b21cd35d66ba9549001a4c1c57095da9d9f43b47678d4b031a355c83990f922663a6466894711b3e0f3ca7a885320f2334474c8cab1d4a2f0c6ab8f932ac23f649bb9373191e499aa38d47128424df4a27850b1f26395c7ec8dad0fc24dcc7ed888114063f2c3d28edd2246514aad9cd9f0f4a56cc6be8ee321ce003461c903d22924314a298e8f22423f2aad9d0ed199656cc665818d1aae41cc87c913324d24d4ca125269a8e2513c0fa888124d254cc71255b39d1e3b9c86289c52b66432442f84351f8240f46cb8d9318de3f8c83c94531f963a4423c915323c64de492b8f3b1afa431481e89d71f82001c77389c521923c8466590f5096614fca0a906f1cae4d2c43b8cf113da04e41238fcf27f63cc4a7d5257a8e250944eb87a51b3e355c6b1934b1f263f649b98c9324ae4d2c79d89d71082355c6858c6d1cae2464707923723523d447808ef92325495e93e80710e0e0cac72b824718d940be75b9278a3270f248c94c6d93da04e48af93fb225e05e475b91a8a9f71f34a7d5353879e3a646558ccb1d4a1e946cf8bc31aae3e4c7ec937326a6) (ReplayFast.packedGroup 6 0x3524528905d2b7e552c811800d1e6243347de95769f43331c7d0550fa212388c7a9911b1a5e401c7f5950f190a500aa9ed3f5297654f47115013a026508c70f4e219c4205241bf91469c4338847fa82f3265952363bc93429e073c0ca464c839dd23bec64153af98c60fc48b74e1fa026387c69350559dc6415298ec2e726d93576664910cab4725a439e90c0a25352d4894542b915e3dea817cf03205d3b067349246a1b71bec4b091ab1eba436a968cee726b153768718ff49d5339c40078ea914ba5372630ce691d463182883d1071a6347bc6988e3a9ba744746e99194a78733549be4e85909e063466487b726fa3a1474193c31982491aa9bc1a72a6d4b7696e901e9f73367c163872f1f714f4645595b49c3f339470f4cb794ea32da8cfcee510023d029a6cddf240d3fb66e48dc529594f666ce93d8a5cf4b9c821902d1fd9540e89595029f4b3d4c8018fd9267952f6a5e94b6a1df420c99e8d611abe3d4c62890ef1f4a4f7c70e4c5398fe31d463e933d26e63d4c8779559260942068409047282d549671a8fa71c3a3f0c8238e88a80b404c790825911ae503cab18e56a227368c7708daf1aae53dc3fb8d491c7608b47b5909f1e82444c86f513399ca526c99b8d269fbf3d2c8368d271b863f7a848cc2127eb258c7f293f5221242427a5cf4b221e487c89994052a49549ea938d2698a331446268bfb18a64d3267fcd9d1bc21d7c67f526d9bca35346ad926d1eea219413f875d1e395026a048ff92256540c8cf93d125a24f448cf94091ff2420c7ec90031ff244aca818ec1210644aca1595a31e2232246a68d591aba36746d78ff91ffa1bc47ec8c631cd2494c7c99051263a411c803921f1fea3af4770842f1f2e3ae45ad8eab23a24ebc42591a3213e3d0476b8df12481568e895942b21063f646448d4d1b3a3fe47fe86f118c639a49298f931f664c74823921f1fea10bc7cb8eb916b6568a760cec11b3a3fe47fe86f121063f646318e691a4e41b47c990511f663ed48238fe5200e3b6417b9455243e3fd480b92e31ef2452497390431c5e4f9ca478d33229a475c7638ec51ba6492c3c4946f18c63124666906d1e2e213c2178f97252e46248b7889513c611b487d8c7326564cdc79392e52a0e51fa925d24725ca4caa968cbfb26be4c1496890831ffa3f64378900321063f6482892e3200d4a2e71a8fa7222d3b0674a8ffd0de2420c7ec8c631cd239d46668f9320a2411c7f28ff5202e38bc66e878928de463c5b289491d824a2c9258e6517ee114492c91dd271e25cc68992d89d8339a474a878928de33746668ec1263e01ba94bc88f25ca387a760cc631cd23b02ad1d5a32b814f468cf912b2a063334a048ff918ea19bc0b193d12256540ca82888f25ca349c6728e1ea7a32fec9af93050406505c9b98ffd214a411c7ec86f11fea414480392e312be308c9e885070e6e4a5c95292a71c7e43c456685dd1a2e504c9c553d1a7a243ec73d8df70fea43c489e862729894b8e7708d9d1f663ed417b945525c63de4758519fa256540ca048ff9233e432c8cf94091ff2420c7ec90031ff23ff437890832256540c6318e691cea3c6c6668d2721ca3fe47fe86f12106353489593051aba36746d79051200e3af4770901b1ef230e486f909f0c36373a872d0e51d2a497c66e90810f12414490f9007221e47947708d9d0a6640a47e0929ca3cb47943c48cdd1d2a318c7348e751e363334a71888f055249548ee916f231e035c4b98a2924c6344c6769322a9c71e2466e8e9518c639a473a8ccd20da4b94a718cdd1d2a39a498f806ea9c7538c8ee898312e6415c70f8f1719da4cac93281e9150e4c548d38f29231d4796923928b249639949728bf711c6173c92c870529c647748b7918f01ae260c4b991e520ae4b646778fd720ca1de40159396a4bf3ff43788e2f202e41447f250cb97f64d7c98290831ffa3f6437892d121ca400a968cffd0de21a9c66692d11c5e1e2473390cb268a4c5403752d1a02e41447f25323a71e4e549918450a72f41d48c791371e521a848d3529da8aa117476150e5a1063f6482890e5200d467e78d912b2a063334a048ff918ea19bc0b1919f2256540c6939505111e4b946728e1ea33f2fec9af93050406505c9b98ffd214a3f643789051200e439474a895f1846467c2838737252e4a749538e3f21e238645e394c50d6a4e5a8cfd0fb27a239ec8cf87f525a2497c4598134a4bf43c489e805124be390ca6284bb195e1ad42d082431a324e2a872cd9d1f663ed417b90e4a8133fe4a048ff929623fe48da8d7b243e38f47ec924f20064ff4aad54b1a4fe510490f8ffd1d761bc485294b1250244aca819283250244aca15927f267a3f647fc8ffd0de2349c63a945d1c664f4c64c893d260a318c7b8818d1572061c96692e5252e21fc38294e32a824ca27b8cd9d22423ed47d995c107ea00344258eab1f2e3dc4738930125f64bd4631888f248e538c78b82291a9a356c99b89372286219478e8d851bca0bb43838fd70c8641227b8d2e519ca387aa04d4091ff23dc47a98d671ff23d4c9f98f531ff2349c96b933d1ffa487c7fa8fd90de252c47cd9282a7e74fcc7448c7527fa3cf455c8187259a21fc58b8ffd0de241447f294451ab6356489490471fea31f4664928d29620e440fa8203254e4864879866f298a)))) (q (q (ReplayFast.packedGroup 6 0x5424887921f04e21bc4828509ba1b23f9286ad0af299e543c86b90d51b3e42bcaa58e231a5e36cc6e38db11b8643647f2933f2aee3fac940801325d640a484d8f610f9a479a86ad55728ce235c6788cd12ae24b94a11559f9b5a31bc1958ff32405560e6d6954b1b8e370c6a58de12012559c009822d25d63fccac1515b9dd60e946d68feb22b6004cacf9402a15f42bc86a954b26994356a67905ca69b36b46378f6b1b5a3b248f6856b269a4daa637cd2d1a5208b471d91ed1a921e94917534d836a028c6f74ec99fe636bc6d68d2d1a52214c61e90cd293a3d049b58ec90392181c9168def1a92377c9a681d924ed52766968d292b7e06d40519479257942be857949d299e543a857ce5728453fae71d91ed1a923faa6b7cfef1add52766cf942325ca0634a4e8cd51b8e370c8578c6f2242412486a905d1fae166c677937d2bc24e7286ad0af1a92552c6968d2921aa47b43d29403257a3f9421590dca1ab42bc6a4954b1b6634b46e38d291b62370c4298013045a4af481492eb1ed607247b0909b29964352857d54b1b66371c6d88dc31c7642bc009902925d63d842dd91e6a9971f8c8f3549daaae508c66a92e5031a4df49ce8e9f1b3e4b9466a8e231a5e4364a678fe528ce417499f9281293a532a7f5c7a52805532ea658feb229d552e6cf954aaaaf39442538ff92236371c6e195571b8e370c8a081592956543aaabd4671fea09c437890512aae401aaa5d11b2a96436480351a3a976388c69791a2aa533baca949104a49b326c64c924caa97533caa55437a49651bc14d51099e1a4e72aa5d54b221250dc80983cf28ce41146848d1b221e487c13886f120a23abc66494ca9d5f404c6848d1b221e487c13886f120a23f94822818d079e519c7118f531a5e3abc8098f4b1a12346c887921f04e21bc48288fe5208a06341e794671c4634bc6e38dc3224e4f6c63e8c7f28a2404c6848d1b221e487c13886f120a23f946978e23224e51146a494bb27b6327c64c8c9b18fe31f4822891d031a0f3ca33908519a2513cae3954721ae558c18081f5280a503c66f829b226250a41ee9580a10b404c75a8d490a8e3c2c78394bb20ba2724771909d153a003442590b9219a458c9e290d723de3caca78940506d215aca0792ab210a31546638c6b20855146664945126560a6c7428fde9d5f453c63b8c7518f2405c664914126fa4e7474c81f520ba3abcaed5437a01e508a9fad3f5286d4ac69fa92b09b9f404c6e7542da7ea50b27fbcff71e95529e80994a6a9b34fd4a6c5135a02644d2800d0011e9535a68098d68a45b404c91652bda0264af2999d3f5266537be8098deea47f404c91f5243a026490a920d01324814b0680992c0a673404c93e522fa02648ba848d09126714a5e8099130a4eb404c93a4fcda0263f3299dd091267554268098d1aa5c7404c30454cb9fca51bc925818d29964b8ca8494cb1fca52ec7118d2f252e3cc40e681f505363f6ca4b8c6b27b63a1c1af905d213a57747d0800ca52f06349be8e83292e07d414d52e3a89e4e7482e8f31213a00348668fbd25c55426a8490d6a8df388c6978c7718fa4f6a925ce231a5e31e463f93daa5c7480c7e88d9706d247baa65cfe5031a388c697914126fa4e7474c905d213a003497a8feb27b6511463e8c7f1a9206348a0937d1d064e746e38db51b6207d414d8e851fbe4cac72b8613292e435cab88cc7153d525e63594969fd73f947118f531a5e31dc63a8c79202e576c0fa8eaf8536352c7ed90d6a28356dc2858e56a29f3f947118d2f27b6511463e8c7f1e9606346e38dc31992453c7a58dc7031a41246e18e851fbe40049958e570a164f0c7418e9920ba4504a8d90d6a5ef3a64668937ca087193426e5127a026411419f8837079e519c65594bb19ba323c6498cf719f6340468292671d1a3a8474c93fb20ba449c8219105294e40d44969186a21352ec7118d2f1e764424a1192e517864bdc65594cf20ba53e47528e9919a2443c9bc921f193a09c437890511fca4f6c6479266a5ef446c86c9006a3470b2c1af93daa9430b2c9ed5109a846552c1e7910922364d2ca0f8e57293a43648034e139c26413c0c695bb9d4256eaa0fc1b50146507aa4ed2e5145e06349a58f3b19aa340468294cf28ce5274adc90d727f6352ca5095db2805442686c8fe4aa97552c8848da923464bdc86c8fe4a5ef533ca8791091c4634bc99f92811d3e321497b9147100244ca97bd00f2845468eaa58d2323463d0400692f71d5e3fac7a5800d202a446c7118d2f1b8e370c0c68ce528464364824900f1fca401c99f8cd525023a7c642914726fa400479885b529953fae9729422a213442488d8e231a5e3fac7118d2f25c64a0499f90d91fc93fae8038feb267e4a04abb912ca5c733546e38dc31d3e4b8c0c6957326fa166c8248fd720ba55dca868fe4a5c74b94a115539990a54e28d1cee51d1a446c86c9007228e403ca115147906e41140c695bb1c3f340468293faaae7416ca87957327853216a5d8e231a5e027c09193daaa97533caa55577a976388c697902396c229449ed52e19c4634bca5d81a7013e048c89692e0aa9752ec7118d2f2a1e32aca1192e529f2395c0c6910f243e09c437890511fca4cfc9408e9f2a96355ca228cdd191e499aaa5d0511fca36b4a5d8e231ea6446c6979403202e) (q (ReplayFast.packedGroup 6 0x492c86c8fe4ab1335248578da51dce2714ac49400a06742bc7738da50a7e40ca857d423215e55cca7b911b1fb23424972934b031a4504a6795272a1e519ca7c9511296e443c7f28cd3243e52f4885950b04e2417477186f126fa3a847498fb30e3a3404682913327f6264c400910918724d9a884cedd22114506857914121224b947c190af20a6388c697957329ee3a246ab94bb2236371c6e195b7243e09c437890511fca401ca2294bd2216542ca1b8c8f214a50a49238ceb299e53e4a538e6320924d2c9bf941f100217ec2718d011c26395a9bfcee31e624d2ca94937f1cae032470f5049a09240028a0d4cf28cd56de684910f299e5422848d11b21224b940c68f83215e414cab98cc92b6e510c7909141299e549a8a0d4b703a2395c8a08f312696388c6978e8922363f646d98db1234e342488794cf2a11469e90f82710de241447d98fe52216542c8528edd1b56507c7a0800d202a469c4c58f60a283533ca335091a1b2401a9bfcdb31b6236ac5df937f1e813e0e829957329ee355ca5d8d2d1f06348c6338c91212252d2adbd5b721b23f92adbd2e5111e55cc697933f2432429ca5b50afa0a655cca7b8d571c4634bca679527296e319c17990d91fca5114a1192e5111e429c857550ba9ee355ca5d8e231a5e4cfca2292192a164a02885d4f71aae52ec7118d2f267e511490c84d9296d42bea5d8c8f292e42baacec3a52b3a35cc7d85053a236414cab994cf2215414e86c9006a59317247718abb1326414c96450af98ee31e414d510ba21653dca939467296e42bca9394b72216519c86b8e231a5e53dc7448d57297634b46e38d231b8656dc8a088e50f6e3424972934b29f24124a88888f221e3f9490f933f288a52f41388c910f124e0c80090a52abe4dd494081c9284e3b8c67f50afa846435c6648d572976388c6978d0925ca4d2ca88888f031a3f9497b937d2b724e74a22905d1d1a238464881c922ca4dd479083f1284e33fc72b510ba846342488586f104e2487c88794cf2a1144268a48e59221152f6a7b8d572976388c697933f288a4864a5e5109937a4422a5ec8af296d4b269649240a217442ca7b8d572976388c69794bd20a23f94a2284d9215e388c69790511fca4cfca5d8d57288a1e2494088af03923b8c873800d187240548a48e5929364b940c6911b1fb236cc6d88abb1326443479891a6a15f533c82e5109a212470a885d4cf21ad44364c98cc9221a3ecc4de910b22133b14884914caae7533cab990af1e42388c697950f20ba36a48f395171d1a3a0c74f942325ca4d2ca7c8e57221e487c13886f120a23f9499f9281190a0ee440d85cd284e519caab8cd5031a4e745178dc71b8621dc0fa8fcf2aba32e482494371982400479d924729de3d04217884b29fe529a642ce232a1e545c74f8d2f215e55cc7468e93284653e4887921f04e21bc48288fe5267e4a0488d8fd91f664b9451791e71cae4d2c82e8da91e42435cae08c391cb2321408084b31f3a509c65b94ef2265321686b8cf12a1e3354aab95709f3b16a43e68fb1280226f4a015517a15e55cca8791e720ba36a4a8b90af2ae6543c8f391411f3a508aa8bd467020212cc2d485cd284e435c7118d2f1b66371c6d88dc328463424972934b201e395c7ce8a2f228e32dc2cd8f311dca3cec8248f4120020034a8b90151fca46c499f8c850f9a4a027ced2e51cae06349e151e7a0ba36a47908e231a5e1f8429f86d721ae519ca138cc923ce3e749ee90d91fc94f76749911b1fb24f74a84910f243e09c43788fb5284636a4a5d8e8d21be00347de842b1d0633247118f531a5e4b940c6891d292e5274a1b81f5172e2b349ce9439249a3cc4784901727b61e9464891df1e5a45e479983892402331c7404f9da1b23f9499f93dd190a4a04a848ee328464b949a5818d283e4e7c9bd8f4103ea212ca1b8f631fb6525ca148c6b1f3a511474394a72bba35248828cf5278a026482751e79232526aab9d0af223655cc8d191e7200e3a6466894cf2bc2246429f8ceeabc355cc8d1949b215e55cc88d91e7200e533c08094672282578497b4cef99de519a8f3d1a31e42479c82d941d20a2246408082a50de2395c1388ccb2add55ce86c8fe4a15f42bca679573294a36b485794cf2a1e334474c954b1c4634bc6da8db122a2355c7128cd11d3236cc6d890d91fca468c7aa8d6f002640a48b88f61293e3cc4972818d27353d567aa949a9c4b519c86c8fe5234651146778e2520123df4429947916ce456cac14e2599a2519c86c8fe52346435c712943703ea513c0c692e5284545468a88d49280643647f25151a94a36b485794cf2a1e334474c954b1b8e370c71d8c3d00264bac8a8956727ea43647f253f5a346526a8a8d46722a2519c6688e992976388c8d193f51fca52fca86818d2b6e4df28a8ccef21b23f94a018eb52a9e456c9e2915106b2567c7e35573aaee3f94a869422aaef388c697933f2aee4a02677cdc71b86527c972818d26fa1edc67754a5a94a5784ab992e5299e543c65590af1d323a94a5d909b1a5e388c86a90dd288a323c9335573a15e533ca878e992ae5529672b94229adf362c7f54f55a2e2264c7aa8d6f0a65437671195771a5e4cfc94091a32a1e334474c90dd1b8e370caab859b294a33ba86ed37d2bc30634972942299df412480051e7a7ba) (ReplayFast.packedGroup 6 0x3f92abcd0d7167a0964a5d8e231a5e4cfca229281191e324cabc83e3250e40d2ac9ca4b2b2646fa86bd10b299e435a885d10b20b6527c6f08f831dda40ac7bb4f839f06527c8858d231aae54546918d57293e378482d910b1a9642bc6d28f071d7a34b477389c5201242c461e822d1eea49c493b8ff305ee1e94ac394cd05fa4f1c9038df5270e3adc72e84bd20995456a8a95871fee50747ae4d23a93e416c8858d4b215e34b46948d2329b23b9c4e290092162214c00992a9257a396417b8eb52b124f947a854d99f06527ca5d8e2329b254f4abb8fe525c2553caa352e19fee4b841af9333250154f67c194cf20b953667118f83280653647f2953d22593e0ea4f910b215e36946968d291f06527c857910b1b4a42e4adf954c9f073e0c4e292b1215e416c8858d4b1b4a32eca4f905b221608b47b58ec899771e948f752b1a8064ac47f28ff717c6553493a884a9f07527c82d934d2215527ea808e572845416e8859501215e348c1dc87e11cae436482d949f1fca468ca9c905d1f0632eca014ff79b8e3fda885d10b21b23f927fbcff7283a5432885d0af1b3653dc6ab95012976388c6978dc7267e52f4885944524323244a5b9109221651cc857950b1dce366ca7b90e7001a212c61c842b1ed6417c81e93031cb233ac55b92c92b3a542ca7b90e7001a4bd442590af1dce54046da8db127e2416c72b8de11356421c99c855b20563f529f8d50b29ee439c7b5842b19d6072455b93f11a5e417c8578d9b25924cfc90c94b728ce509ca4994bb1aae34bc71194451922223c9ba5493a5ca508aaced59d1bc226ac84393390ab6524c6b991fea8e7533c82e51099fee5074972934b1cae442482e888f283e00347de8d0728ce51cc1f69375284d51ce8578d9b1a0e519c6f0947326ea509aa80d0af2976388c697942321b2533c9728fe52a4e223ca8090d71ee6414c7b990af2a02366ca6790d721b23f944e295392aee44cc82e93ab299e540486b90d91fca42bc7b989c52a7244cc1dc957720ba352c6da8db12286554c18953aba8061e94adb8f592755414ea7b94bd296e542c88595111aae44cc5ea905d08563daca229467039233ac55b8c9126ea4fc4a134f73a15e54046cd94cf21ae43647f28db51b623dcc8298f73215e54046cd94cf21ae43647f28f352976388c6978dc71b86355c6ca9445187a004c11690cd1cb23de49758f6b0da256dc82e82cb2aee44cc77391711f02425c88c5053a806414c89983b922863da47f55119ab3a44641b693389ee742bca808d9b299e435c86c8fe51e6a53dca5e950b22165444899905d001a30e42158f6b20be40f49818e5919d63dcaa80d4cf2a4e43647f28e231a5e33c4a8094f7296e355c63381d1288a337486c8fe528de508c972888f299e549c9258d2d1a46476c8538e751f193dce55b92c92b39540667890d91fca533ca808f7328464b9419f90d91fca533ca5d8e231a5e444ca338c9b1aae51146478c93196e392ca538d051a02508c9a590af1b4a425c7a28f490b4e43647f294cf0cd65044854905d050e55daa53d4a7167a40d2725ccb7297643647f28d2f1c46326c6ab944519263244a67911328ce42bc6d2942325ca28bc2a3934b1a0a34047878e4b22be3d14a538f4928224174abb8ee7138a3db472d8fea9ee7526ca9c91a320ba3dcc85789c51dce3694a678d092a12443c90f82710de2508c9728a2f0fca43647f28cfd19f252ec88d8fd91c4634bc6ab944519224f84adb8ccf1f66003481e93591f123cc47868fcf03be0e247408e2a9ee7500ca94d0d91fca533c82954118b4e42bca0884e31ed62adc8e2804523fd32dea5d90d91fca34bc7118c9b1aae51146498c91299e444ca33950119e2508c9728a2f0a8e4d2c6828d01215e0ee4152915f284e333ca538877196e3f3c79d84031e624fec7748efd10e24654a9480072aee417c7b9905c9937533c88994672a0233c486c8fe528de34bc99f942325ca28bc48e9527269634146808d092496388c7a994bb1a5a348c80b8c9b193e45041529427199e21dc65b917919be3f3c79d8403159a4a5c79893fb1f1a275463594292966529ca949280a28352ec7118f531a5e43647f2901719323274a019141299e3424a84910f243e09c4378942325ca1f9467c90af22363f64aa890bd1e1a0bdcaef5551a976388c7a98d2f21b23f9480b8c9f1932326ca019141299e444ca3390af1b4a4cfca1192e52aee4a0482e951d2aa250dcaa6800d219a47bc05b92ab284d577e70c8fb2a22742bc6d290d91fca533c080911321b23f94a6795dea227500c8a0911320ba5594abb5501a15e369486c8fe5299e3c8439588d714ea44cca3394272a0255dc82e91132bbe500a7aecfe51eb933ae2fd84e328f156de8578d9b1dc2072486f4f779a9634b46948db51b622a7c7bb83130f4a35a2aefd0af0fee45c4aef8f5daaee41728b8d0af1b3604048b88f5d1fd53e0e7c190aea0a7355ca7b90af1a4654e48d18cbb20b956768578dc71b864b44ace91189f07366c4e29090a56352ec71192b129b136566a58d94a12307246a587a51c61531e6678f21054a531aaefd0af0202577aa9cce231a5e54e2a8ace231a5e52ec970928126764cfc1659514a21354347f29511a9ee442ca8590e720b9543e5ea92d0a283355c6a494f6aae7319c6c89426a497))) (q (ReplayFast.packedGroup 6 0x3f769378f631fb952de8528ebaa97b3ad48405409a006394a7f6cd9d2139349e7f68d26a15f42bca0453fda15e4ff2840d0af210154968579524a66f4cdc6934eb39d66349a7d2d0af1f49400e8579002a89342bca2452d7a15e4b5a6b2d0af1ac9428685790a0a09742bc825507ba15e41ea7a6d0af1e99510685794409b6f42bc6db548ba15e522aa41d0af290551ee857947aa5df42bc9774fc9a15e3f227fed0af1ff942568579094a4f742bc93d5227a15e489a7ebcfd71a4d3ab68578eaca4e742bc9395047a15e411a876d0af21d9544682f9432aa4f379c9e652e59f263f647e24e4792c24cb47fa86fb1c8d525675c811d2929533e9e39278a1b33ca460791cf070244fa86bca1d227d53de7a9950312c2508e7a9927f2b4e540a85aceb5216a38a278ecb5126853d966cf8d4b1ec93bce1f48e271d8a3bca6a9cfd91d7f4ef48744faf9d7e3ebaa46cde51df652327d7c84b1f5e353c6a99278a5eb4c0497a827f10ca1d7478e4f4fa15e522c42590e6a33f3d4c9824dc599963714a255585a96a3872a6ac35f29a94b168578d611abe4b129d0d3a11f6535e6a1a8e52a0fb178483e515d9cda0b2ca6451379d523e5a7e6cd091f99403e6939045201e44dc7eb4fffa15e342467290511f9a3ffa6a8d007267a3d4ca80930526e547c64c983cf020236a4904909d23e235044258c3924ea39646a88fb0a6774cfc940927f2676445c8ae4d7798ee31f46f44fff9ffe1bc28f8cda923e247146bb8d792b0a47b28f8c6d1110643348f84d2b906e52226c5d0af200547c6857948b0df616048f88d8b2b6952b6a568d26a85b540ca6d942d1a5546fe1ac8ef9237e1724441905f279a36348cf4d2b9a4234aca5a8f4e9fcf357c6ac8fe729b547f642281cf1a8e47f2a80d007217a4cf46b08d5f1ea657227adcf5b1fe937a69ed93051c5e405c9decd611abe57226c0d00726e5516e5fd93db222e4c14a2d4dc9a91e3eca6e2c18d208a522284cd0af1d6a51ec84c9400a753318ca8152d59b4e3eb2895d33d24fd4cae5fd9117260a43a272bceeb1dd249fc803933ca01f41146e0900ea22f35846af9116a913349c67291372912403a9a7d0d12a053c8e75080a1217539e604f94c8a53f2a0c1a3929eab5b367429a93391bbe06d49004da5980e0e34984511598c64452ab6cc892ad93e7e7738f9ea2973674173914aa0fb367483e513b9e1639ac89d4f95858e367c7ca4e479e0e3cd4723542b98ca50aa7c0cee71b4a3e02892d1252b594ed673c93b49aab35548578f22a78f354c9e34d479a8e4d3a78ecd471e3941b68368e572655403e836900f265549f672b8704a26f403c382512fa26e44ba86dcd9f21b533fe1f68cfeabbb3324aee557199aa55c27c7cd9b1f1d47e64ef91f8a92b3524a4a4e5d9e0e39726cacd9f1b2942466ce9090a05f3afc81755a79d6a569a809d01324f93d6e6d28f5a9de73b747794f658b023d92718cda91c61575e80995d6a9cf352ca7354a981a652a2868cccd21a1339e78d8ce6a85739bca1554339b523d029e9c50b27854ebe66d93ae9ef739bc7bd4f47879e3d1a6c8cc671b21568663395a09a0f369c683547d9b3651f2a1eccd128794e8666593a0a83f507c41b554d9b465532761cda31d8546ee63191baab833674ae0533ba6764f4a9f3cda327cd43a68749432a6774cec628535fa2564d7a982d12b26094ae695c92c11df24e8aae9d5d32381536ea6d8f52a26b35446a9914ca88f3ad426994469f9b3f3496a9134a55342f49b99051200d42f663a9051200e420a6a1cd431d7a3b9c6cd86771f12217c21a903d1f82275c7b68d03074a0f7485e90af25724aa483c8d431aa234e420493a924e64af46e28dc91b023bb491b93bd1bd24e8c2b58e44a17b3d446a78eb52579340e6a194011f62354495e50c59a8619dc77390c5086a40f44eb8d03218a40f44eb885f1dce352475a9401217a1e8c9e24d039a064af2836d06d1a4f349c857d0af2a02395ca1150afa15e53dc86b942321b2533c9728fe52a4e544444794bd296e0034a4d91632ae622240b490fca15f42bc8858d9b1ca23b9c4e28c6f28464b9419f8e512066533ca3390d91fca53e49a58d051a0242bc4e290d71b3652ec7118d2f2a52468ca01944520ba323c64995b7293a003481e92d104964fec696915898df526c48c8f9f18de2d9c5778dee9a5b42bc6cd954d001a40f47c48a5b18724bb44258d2d27c24f1c82f81c91b5e3b9c75e8dc71d6e41f476b8d7307923c049d292452671394672890d91fc93946728953929355276a4e842b2b6d394672890d9299e3d7299dd28118ee31f499d8d572665523e6cd8edb291d394648c90af1b3639442538ff920ce2f8caa6800d109610ac7b5905f1f7a458c95a8ab729e232043788271243e3fd482b9593123232043788271243e4d3472884a71ff242bc8338ff521ae366c5f1954d001a458ca78905704b23ef47708ebd0656421c9018d851b2e15146fe9140ab2749046ef95931a523f447cb8d571e6255e486c8fe4990324645f190af1b365534006916329e2320486b9067299e519ca138259228134a66968d291bd24e6493a4c81a15e419ca6794671232366c5f1954d001a458ca7894271ed62adc7de90cd20be3b847118d2f1aae1e9464091ef1b2e421c7e892411e62564c897957920a2) (q (ReplayFast.packedGroup 6 0x369c42f903d10ba55ce8ca91cf240a4ce47778df5299e0e047ee4da79fb231ac7ff8fe519ca3f342538ff9201e223c6938f812a06319c3538ccd26823fd4a878da31b4e400c836934703a242aa9a0cc6705e6429a6e5cc67127a372a6edc85f207a3f0442e8533232a473c90291b11bb64ce4a568df326815326a3c8bfb18d63bac9fb921f1a4e3ffc7f2933f243233947e684a7201e3d4ca6d9445267a357c9628fd9086a08447c0912929923bf477c8efb1f2e4904a56942b0d2655cc89954c999ca3f342538ff9201e465490294652482400c16a84d9299151e69fb8f7b18d63baca3c93f71ef631ac775921f19ca3f34253918d1f2e3adc6cd9359207a275c8d45479a26640e48ae8d9b25a15326a649336a6373394807833f19f633dc0078903241940e67758d2b1a0a340476a8ef91df646a47a294ad07ca3d2498786932ae70db4860515d90be40f442e8c59a32a481416a933898d72c6c60a94ac9ef733947e684a71ff2403c5ea95d3aa363fd28c6cce5201e0cfc67d8cf7001e16cc90653f79c6a3e9c69390471d123f0c70e93f721da4a2c73a8ce5201e3a949338e9b1d763a447e587f11d3246640ea8adb231a3e4c7ec8fcd094e366c880885f086a40f47bc907913ae004cae98f29074a1f340bc93371ef633947e684a7201e0cfc4478d2719f633dc6358c5922ba38449b98fc51f2e55cc1af90392a0613eca514f7b9ef63e4c7ec8d271d123394807888f191255cc7e2931b2a053dee840937307d231a416591d724aa3dec0a58abd054e3cac7cb94792a4e433aae9ce351f4e349c8238e891f8638743f895d323820fa4a5e53f7a7ee519469390471d124a2c73a918d1c6a3e9c7e18e1d1f263f647ff8fe5267e4864672900f031a4d3c8418fc50bc2337463492671e9a22ac6d48f41001a30e481e91491cb250bc77994d723313d367a68ccd248e3c5c711800d187210ac8a48e592b962b6c69a919922423f2c38e91d7229a052c4b48ec71d8a51e4a5691c31bc6062c80f55cb99ca3f34253900f111e3d447d88eb7074a1f3499b88af285645bc7cb89e32071388e672900f031a55349b391990e3a44847e553f79a4e411c7c98fd9267a3a249458ce5201e223c93f93f71c46411c7c98fd927ee31d49b98d27267a49fc744928b1cea463471a8fa71f863874672900f031a0aa46d495cb1f263f6463a955926e5572e8cc8e9f24ce42ec65a8cbd1e52572c9be8ec11e1a3cc478b929b1f964ae499b81232276303c8fb8f091a5e452472f92631a5633947e68d051a02052c1c08f49225e3d1404c92e6a4c7498c8e74d2f98723d0484f87092485388ea8295029907337493351918fe20b9c8c895c0a8cb34ac6828d010f1e1c24a6853e78fe22b6c0ea946527cd498e76391d8a5732004a198c390856397c8609195029625a41c092b8a537339480787e5055233f467c929aa7ef349c8238f931fb24cf493f8e351f4e3a247e18e1d251639d4672900f21063f1466e92671d3e46649ef8e351f4e349c8238e891f8638747c98fd92106355c99e927f251639d4672900f1f8a33749338e951f96120c74f919903aa368c6348fff1fca4cfc90c888f1e9a4fdc66691bb23ba3c5c4b99263198e320ca56896922954d3e8238f931fb238d47d38d271d123f0c70e8c7526e652ec6ce8d27208e3a24945950318c63e4c7ec8c7526e63394807888f1e82003461c8e5921320e949a79336a97722ac646ceb51a9236a47a0800d1872433472c8c8d23d54636672900f1d1a3b949338ea521d93c7e50e8f1e9c73349c8238f931fb24cf471a8fa725ae3f0c70e8ce51f9a129c8078b490ede223c67c8cfb1cd239c47368ebb26e63f147758e391dd634146808d2b19ca403c3b78fcd19f233ec7638efd1df23bec7a294ad1e92301c0ff869321823ca403083a5225e4cdc2ab92111c2e3c64784822126123f2c18688112b3138e68cb9195129e3ca41d287cd02f244bc99b8f970aae40e49088e1709f60adc64c8ca11c7246348b382ed1e56540c6cf94229e3f155c70b4fd79df652b293ec6290a1e52b2836cce520da49f46e08fd6a28b41145e19144a5bb41140c68cc926f5563e7ec9045031a563a828cffd267a1bc47ec958fa0a2563a93dc48307ea348438e8ed92116439c8a5800d109630e47028fbd229256b4acc927b1d8e377496e4d47814606d4a684fc99dbe052c8cb4d5f9ac2357c7e451639ac2357c75652779a8a350493b53018c0e36749b551c5a38a1b442e4930122c6417c6a38f1f128e4daa809cd1d1a3e48b2ab6c9371a9a55b277fcc49267a3d4c995512997f635846af91289abb4144822818d1fb2401c6ae8fb2a7ff41145e193feab4b347c68e94011f624dcc2f08d3b200e49d442f95a4a16b353449b90b4a12b3c8471091fd0c86286484a8eff2025573675a8ff917f6318c7fa82f3265a57349a555499dc6367475a8d591dda3af43978adb1c52393442f8435207a45a400692791e8255246f89012a69724dc6a68ff91ffa34849e293ad038653e490f8f97050e42647738ee3214a4662a7cd0ed208e575c8cc5045a08a5222a33cff9243e3fd47cb8bbf19cd40ce050918298df411c7c94d8d9b523d02902d1951bf6473a901d2031b1a4812728d0cd2217367cab950fd9cb23bcaab9c8ab12c235248f5549b9dd251f29eccee527b1) (ReplayFast.packedGroup 6 0x3e5c77e8b5b1e063f747d791cea5df4bbc1f2930f2072070a977d337231a3e5c6a792ef1b820f9498781c31ec649bc4eb92fd1dfa3c748e78ef50b16423a977d3c727af40bca5654eda8f232246ac8d5b1a4e3ffc7f28ce51f9a129c7fc8f5327fa4f6c99e8c7d29da2fec9eb92ef24e630e442f8fd91dd633947e684a71ff23ff43788fff1c32401c74c915d1ef757047d94e1999ca3f342538ff91ffa1bc480787e519f231ac6cd948f26ae3ecc786895f001638626c5c85d297953b673a8d271ea64cf4a3c8eb51dd64fdc7ff94ed1a4e3d4c99e94791dd63c3c74c94651b1553b68038c6b29da3dec8d489d7207a50d4a3d54ed98d6349c7a9933d1fb23ad46ac8d5b27ee33947e684a71ff23ff4378900f265a53b46ac8d5b1a4e5194aeb954d1ed6489aa76cfa51d4a499c7488fb3291e217c93987f128d1362e6938f53267a3f646448fff1fca4f6c6728fcd094e3fe47fe86f11b3a45747a08fb3001a4644a3d54799dd633947e684a71ff23ff43788fff1fca403c69394791b163d4ca6d9445267a33747ec90071d3232aca3292671d263ecc4de871d26ce0034a7691629b1751e477593f7243e33947e684a71ff2403c6c593bd222e17849d48e9926e63d0c6ca81c307ca2bf47f78d371f2e49bc987900b0b924c6c6aa932d1eca4fdc90f8ce51f9a129c7fc900f067e33ec67b918b1fea10bc9068e111e5604240ed9133227e1ab48db86dd238d3d967b290392a0650ac99b4e999ffe33947e684a71ff23f648038e99200540e6775903918b136566c593f71dd63d0c69b8afd2016070c7b1926f13ae43347f793bd0bc233947e684a71ff23adc78e8ff51dfa445c9de93f7243e33947e684a71ff2403c447951b265a3654a818c63248e4dd478b9057239647343c1902d24822e448dc4d4f9dfa0f9498781c3232a473c9028381267253266fa8fdc9e3b3bf41f2930f0386462c8ca91cf240a4ce46f98df51e3a3f747d7c58b2959462e413873d295934de57e900b03863d8c9378fef277a178488b93f7243e33947e684a71ff2403c4478d37034622acae98ff52a064cb4631924726ea3c5c21790571f2e3bf475b91cb239a1e0c816924123730e5c53b91b89e874ef42f09117243e33947e684a71ff23d0c80753a9a77a178488b8eeb27ee487c6728fcd094e3fe480790e7187239647a1cfb12386068c75b8ff51f2e10bc7a193a9248d574e6728fcd094e3fe480781a32ba5362ea3c8eeb19ca3f342538ff91ffa1bc469390e925523f6474c8d8b2316347468f92751096357a8c5d4791a4e33947e684a71ff23ff437892a9195643a47ec93f71ffe3f94807888f23163ebca818cd318ce5324a328eeb05ce353c17394651872417c8a48e5f297a37546ce8dcc9a9f36749b654c99f663a4c9338cdd1bd2329ca8991dca31743a46728fcd094e3fe47fe86f11dd64cb46f2958e9abf51946ce8f40a9bb32ac672900f24ce32f465a8bfb1f9a129c7fc818d111e4df49238fa91e623c5c790824929b93a666558ce5201e3a9474c9266aa27339480787e519fa33e464c9512994f339480787e519fa33e46538ca11c813ebea328eeb19ca3f342538ff91ffa1bc46d48f411872417c8a48e5f1f5e32ac6938fff1fca33948078e9324ce33748ae8de89f5f3ecca5e8dcd1df2375458192409b9b30e472f94651b5e374ca568dcd1f5d45767498ce5201e1f9467e8cf9164e257c7154de59b3a51946d782e726da30e482f91491cbe52f46ea8dd3295a37947d74dd59d8e3bec44594ad1baa3912a5ed19521823be40a59240a8f33bac9fb8ce51f9a129c7fc8ffd0de231aca3c932d1b3652f47ff8fe51a4e10d48ae94db2316357a8aecce51f9a129c9fb921f2ae63e5c81e885d086a41e442f8d9b18d63af4775900f067e33ec67b915d10ba275c6358eeb19ca403c6938ec71df23bec91f94ad0d262c3c8608f3b28ca0db470093371c8a4e847ec937321d25324705515da2ba46548e79205266e3ceca3293391dde37cc93b8d4f12d20e04a56913f1b4e4d0a6a7c9d719ca403c69394cf2742353c7ec922d24e653249b954bd9f024404a47947d26ae543ca56845d1fea3bec6f293832a064ef48748fd91f6652d46c58daf28ca3ebc9b654b59ffe3f94693934727fd4e0e6938fff1fca4cfc90c8ce51f9a129c7fc8ffd0de2403ca6d8fe7288a3a246b08f4f214a38749c194b49b4f2c4478b8e10a99350ac7a19502a74333947e684a71ff23ff4378900f17864e848015573a07a217442f8c6b1d7a3bac77e8eb72ae551e66358ebd1dd64fdc90f8ce51f9a129ca3c94c9222e4cac9af8da728f253249af8c6b1dd64fdc7ff8fe519ca3f342538ff9201e223c69394bd28f253249958fd9222e31ac77593f71ffe3f946728fcd094e3fe4807833f1a4e54b44819035167a3fd45ea8dcb207a275c42e91a91daa45748ca933728ca4eec8014dcb99ca3f342538ff91f02543ca818da309b2400aa5ed45b297a31ac77593f7243e33947e684a71ff2403c19f888f19f633dc2d99187206a19e45888f171fea44fc5ea8dcb1f82376c2998efb23621664a564dcb9f02543ca818cc504e6372aa5ed133297a31ac6828d011a563be477d8f45295a3d24349836d2182217481e949aa97b45747c0950318ce52f46358d9b2a1d52f67fa82f3214d369e7cb8efd1d6e))))) (q (q (q (ReplayFast.packedGroup 6 0x3ecaa80c00d28ca3b9498e543398c624f4aa252ef9d7e2fec9fb8ce51f9a129c80786bf0b9a50fa6afd4651dca52f46af530f9d7e2fec73a8c4d1896347c68e947927ee33947e684a71ff23ff43788fff1fca403c0c682a91a4e3424a1890e9202648bc74d8fd9207a4c3c80194651cf2401c74f9267196a32f466e8ec125c6564494d90bb1fea3ecc79495a29cf33b946358da31f593afe6938ebf28f23f5c73c92ef1cea33947e684a71ff23ff43788fff201e349c74d943319ba32249338e9f2a023efc8018fa51aa550ce9778e751d3650cc76f93f719ca3f342538ff9201e4faca8e8ff523164ae4a3294bd26394fae6938fff1fca37a476f8ce51f9a129c7fc8ffd265a45146f293ea9cf34bbc73a8ce51f9a129c7fc8ffd0de23ffc7f2900f1a4e3f647d98e9524ce337494d8de89d7f4cf47a993051d7d3f5e6938fff1fca4cfc9409305277a50c298ecd9d2639568e8c58edf232a568c7eb54bd9dbe30e482f8e5f29793a6e672900f1d4a3a6c93352b99a4e33947e684a71ff23ff49f5d0a51f4a4c14a0b5433a5de4fdc90f8fff1fca33947e684a71ff2403c19f82a91a4e33ec67b8f2921ee4cdc9a2943319ca4bbc87b9337268a3ca49fb921f1f9a129c7fc8ffd0de23ffc7f2900f0552349c7af8f9715e644fc87d918f143a3a7c6f4950118d63efc9f5948f2006217c7ec8e0aa8673fd435f88031f2e44fc8c383a11bd2287487d4fbf98d63b7ca328d9d2a3d4d167ff8fe51a4e027c0918de89ebf3394807833f19f633dc7af50f79e524fdc90f8ce51f9a129c7fc900f067e33ec67b88710b6a3e5c7af8ff4a5df3ffc7f28d271aee51e49fb921f267e48646728fcd094e3fe47fe86f1201e1dbc67c8cfb26764bbc89990f71bd231fc89282031dfe3f649a28fb31f7e294464f866f200650cc79489d51c2e44faa19cd2719ca3f342538ff91ffa1bc47ff900f031a50cca328edf1a4e31acaa692b9001a51ec8945433ab7a35427dfcd271ffe3f946bb933f243243dc6f48c7f224a3bfc7ec8ce51f9a129c7fc8ffd0de251e499d93451f663b7c7df8e9b1d3e400c6a894651b4631aca8f4fbf9a4e3ffc7f28d77267e486487b8de918fe449467294792676080c80782a923ed4d16672900f05523a54a899344a1ef349ca3c8fff1fca4cec6bb933f243233947e684a71ff23ff4378900f17860aa466e8c79224a3bfc7ec90f71a4e3ffc7f2947926763efca328ee51a4e3ffc7f28d77267e486463c91251dfe3f6466e9479267633947e684a71ff23ff4378900f196633149338e9f1d2a54047d98c6b2a3d3efea328ee51a4e3ffc7f28d77267e486463c91251dfe3f646448ce51f9a129c7fc8ffd0de2403c3f2818d111e33f467c95bd2a5654047df912918d650cc006903d26ae3c34a8f8fb31d2a512287bce9920063a6c5b09267215a32cc79493811e7643dc6358ee91b16523a87bd3451f65547e173951ea253349c7ff8fe5267e4864894942ca5df349ca3c8fff1fca4cec6bb93f7267e48646728fcd094e3fe47fe86f1201e1f940c68cfd19f24bbc87b8e7919ca3f3425393f7243e349ca3c8fff1fca4cec87b81331f2e3fe45b28ff5018a4bbc6bb933f243231fc89282031dfe55d47728ee91d3155d67ec8c8b1dfa33947e684a71ff2403c15495752316349c6728fcd094e3fe47fe86f1201e0aa4a32919510ba001ca3d905f2a9a4aa474f91f6aaeb400c74d91f69cf3516c63c8e79224a4cb477f95bd1fb25404774957519ca403c66e80c517863a6ca9b92670a2e53aaabad0031bca3ecc74a8c23289310a48d050f79a4e51e47ff8fe5267635dc99f921919ca403c15490f725de349ca3c8fff1fca4cec6bb93f7267e48646728fcd094e3fe47fe86f1201e0aa463c8e79013e449499690ad1dfe3a3474d8e951fb2400c6f28fb2a1ef37a463f8123224a080c87d4d8ba07a3f046c552ef9a4e51e47ff8fe5267635dc99f921919ca3f342538ff91ffa1bc4807818d05523ca4a76945b18f2027c89290ad2b7a3bfc7468e9b1d2a54047ec8c6b1b36400c7d994651f6a547aa76cf291a4e3ffc7f2933f2432339480782a918fe048c892820321f551e69fb921f1a4e3ffc7f2933f243233947e684a71ff2403c3b7833f19f233ec67b94791e5201841d287cd02f244fc99b8ff51f2e461c70883a1085e2feca2d8d77239551e677594791d6a53b498292ef21ee34cc8e150f79dd651e49778eb52351472e63f8557224a111470b557b9d6a22ac8d452ef99ca3f342538ff927ee4bbc996947929da4c145fd8d571dd6349c4eb81c3219a3d8cabd8ce51f9a129c7fc93f725de4cb4a3c94ed260a2fec75a921f201e068c4558ff52a06318c9238f17085e3e5c77e8b5b239555eeabd90f7266e3cc4a24927d231641b47fa86131f5e3ffc672900f111e349c7d590832aea401a87bcce51f9a129c7fc93f725de4cb477594792af64cdc1f2930f13ae40547f781c31a9a53b4982921f201e0cfc67d8cf7288e3aac87b92411f2e3cac9029187206a3bec33c8f17295a393c7fa4fafa216540a977d47929da4c145fd8eeb27ee33947e684a71ff2403cae994971fea50048c581c327ee51e4a76930517f6574c75a8eed1dd6487c6728fcd094e4bbc1f2930f0386275c9fb947929da4c145fd95d31d6a3bac90f8ce51f9a129cabd9337231a) (ReplayFast.packedGroup 6 0x2fec80782a91c8a394c86c8e9f217554de6728fcd094e3fe47fe900f0552349ca9b9003214a3f6475d908322762fec8c6872f19ca3f342538ff9265a349c684933d21063d4c93f9145215e04cc4b08f5f1eb544ee7298e9f227554de7ff8fe519ca403c5e18d272a6e53549f6543b86da0b5491f53d9a23a50249878eed1d7e2feca3c93f7243e33947e684a7201e0cfc67d8cf727b2391475e943b28f23afc5fd911d27b23914a0493f7243e33947e684a71a5634146808efd1df23bec7cb8f45295a3d244f292430d263afc5fd93f719ca3f342538ff9207a3f0442e90c11e523d7c7fa838d247950eea1d94791d7e2fec88e93d91c8a3af4a04930f1dda3c0c42f903d2a4e533c20f885d247e3ae48ca91970d2643dc4a794ad291a47d2781d3d9223a502475f947919ca3f342538ff91ffa403c0c68d27286a3a6499e908324fe451480190a51ca644847e5543ba86a217c81e94cf10ba3ae48ca8f9728763ca4708523d83fe48f2722ce7519ca3f342538ff91ffa349c74c933d210649fc74d90a51bca3f2a921d11d28123afca3c8ce51f9a129c7fc8ffd1a4e50d474c933d210649fc8a290a51bca3f2a9ecd11d28123afc5fd947927ee487c6728fcd094e3fe4807833f1a5634146808cfb19ee4f6481e8ec724860e044b4814b227e52b47a48f451bc6407c78b8e451e061de47cb8ff503b63842722cf17243e33947e684a71ff2403c19f8d2719f633dc996948f1c8a3a647fa933d16a249fc7cb89e91c21490e88e940927b23b1c81e90cd261e3afc5fd947927ee33947e684a71ff2403c4478d27232e194c72f9243223a50249ec8ec7232e001c9618653261e3afc5fd947927ee487c6728fcd094e3fe46d28d55207a3ca475c8ce51f9a349ca4783f510223a648eb933d151a49fc89f8fdd181e04748994d559aaa1afc7fa8e45265a0fd44088f0323ae52b469e81ff2611355675c903d19ca403c3b78fcd1a4e33e467d948f07ea204474c91d721063c24546913f1fba385c08e8557266d369688e940927b23b1c8cb8653207a4c3c75f93f71b4a3ca4a0491970ca649bc6aa8ce51f9a129c9fb921f1f2e0844805800725863afca3c8d3319ca3f3469381d51a7634fc74c91b3267a44fc4f4927e9a6720446728fcd1a4e475c6998a8d26b644fc74c89e9225536966728fcd094e487c7cb8bfb201e0cfc67d8cf71c22461c6d28f172876003c795926d2959490e9219527265a523c7228e991fea4cf48418f5324fe5414a818d490df6367c4b091eaaa4f134ca934e4599ca546c8074ec79d7e4fdc90f8ce51f9a129c6958d051a023b1c77e8ef91df63e5c7a294ad1e9225a403d8da51e52430400392c31c8a47647048d3d261136965fd8ce51f9a129c7fc8f5f1fea07fc6d253d99d7e0c349ec8ec71df23bec91f94ad029601ec4088e44a7b3217488e9409261e4fdc90f8ce51f9a129c807833f19f633dc8ca91971f923ca44b4923f295a378c9df8f2b013257468c38f96a8133afc5fd8e7528f24fdc6728fcd094e3fe4807818d1a4e49f4635918b20da3a647fa933d24fe3a6cae89408a23b3afca32911d1cf240f4006954ca23b4c3ca3c8ce51f9a129c7fc8ffd0de23ffc693911d261e3afc5fd8e7528f24fdc6728fcd094e3fe4807818d0552349c9ec8d5328ca3b949878ebf17f639d4a3c93f719ca3f342538ff91ffa1bc4807818d0552349c80a929b19ca3f342538ff91ffa1bc4ac790cd237e3c4486694651dca322475f8bfb1cea31346258c4928f24fdc7ff8fe519ca3f342538ff9201e06341548d271a123a7c9338cb526fa3cc46af8ebf17f633948078e751d3e499c0c68cb526fa3cc4a328ee5055242ec79494bd2639357e92993db262651d46af8f2921ee475499b8c7315be3c9ca818d491b523d04698884b18724ba49778ff523ea5474755932ca37f322469394791a0a34046958fff1fca4fb499f928128ca3afc5fd93f719ca403c44791bf1912349ca3c8fff1fca4fb499f92811d7e2fec672900f111e43dc99b94332a0636a479494651dca3afc5fd93f7243e33947e684a71ff2403c6a48d311e824bbc4258ff5292e3d7c919932ca37f46fca328ee51d7e2fec9fb921f19ca3f342538ff9201e35246d48d311abe3d047908f3124fa462c425906d1fea525c99695711d563304ac58f96a37f540c6318cd31f5250cc7909133237e36741738f451abe55b47a4918b1c42286454b92f8a5374cf48418f5324fe3a7c85d926725363ca465a8fb329ba4df4a818f311b5252f47a053d99fb24cf48418f5324fe3a7c85d92671e5232d465e937d248e3cc478b95911fea4f64866901529ba438ca8185a91a9236a49f553d9a8ca3b94006885d232a3be49ec923ea23b401c729933d210649fc88e90cd1bca54047d9511da8f2349c7ff9007267a49fc7a98e5328ca3b9475f8bfb19ca3f342538ff91ffa1bc46f28fb31f6a4c741fa8c392292447479490f7266e048c9fb921f19ca3f342538ff91ffa1bc480782a921f6408486b511d9dca519498e8c391cbe45246ce8ebf17f64fdc90f8ce51f9a129c7fc900f0ede223c67c8cfb2aea49f48c5906d1fea54747d58dd5265a540c88e8d4d1a620e041dc913f266e0fec78f5575a8ca3b94a5e931c9bcb3a5494d53eb92c247aa6a9cce51f9a129c7fc8ffd0de2403c0c695012242)) (q (ReplayFast.packedGroup 6 0x4c727dfd0a51b8a523c6a84dc59d063712654cedf28f239cc6388d271ffe3f9499f921919ca3f342538ff91ffa1bc4807818d2baa3bf46548bfb2676399ca2d8c7f224a56f48a28fbf1aa24ae442e80071d7a31ac6d18daf28ca40f482f92cb26da2b4ca4051d192d252b27dfcca928f231c46938fff1fca4cfc90c933b1cce516c63f912517f6575477e94ed1dbe33947e684a71ff23ff4378900f031a56f48a28d51257231aca329194995351e4aea8efd29da3b7c7418e731a4e3ffc7f2933f19ca3f342538ff91ffa403c5e1818d111e316c7348e6d1d7649fc9408fd71c664fb499e8ca9226604747df90a5206e29ac665950326f2352479d91d11f2a001c80391951e624bda654d4791d0633947e684a71ff23ff47df90a506be29ac6544fbfa9da51e47418fff19ca403c0c68fbf2aea401c798927d26fa3354836512f9a4e411c7448ebb1cd24a2aaeacce51f9a129c69395d4a9db51e46728fcd094e349ca768e6f2baa33941d2933700c253b4794947918e2349c7ff8fe5267e48647e684a7201e1dbc67c8cfb225e44fc7cb8e712396516a897cce5074a4cdc03094ed1e5251e47418fcd201e1dbc5e1888f1a4e33e467d921f1c6a3e9c8238e891f264a2c7e18fd918b639c470e8fc526e644bc2ab8ca31c2e32647358edf28ca4d3a735d0ed26ee40dc66895032b86394aaead5d51cd239ac5fd8f97243e5492aeacfff1fca33947e684a71a4e4cec75d8e712ba939be6388d271ffe3f9499f921919ca3f342538c791cda39bc8928f971dfe487c6378fd8abab575482354ed9e5251e47418d271ffe3f9499f8ce51f9a129c7fc900f0ede063467c8cfb02f221c435f8af3266e53b45fd8e691cda3aec93f928127da411c99e921f1fea3f6489f8ca30aae385c9088c991e320adc82b8ca920063afca328bfb1dbe3ce46958ce5201e223c98e82e705da1d7c82f8cff286647f436b95029d7f41b49e98fbf200d53b66728871266e05e4a3c8c711ffe3f946938fd71cd2399ca768de8995333948078bc319964dda651cce5201e1dbc67c8cfb194632a470b5479a8f23afc5fd8e75223a322c73c8e9107d233946f18e9b207a50ec99b843520f2217c75f911d28f22fec73a8c8b1cf23a4424190f703aa31aca0493f7243e3f34253900f067e33ec67b91d7229a2af425a8dfb070225a47629339227e52b46fa8df31fba4d0c6d38f969bc73a6c21a907910be3afc88e947917f639d46458e791d22120c87b81d518d650249fb921f19ca3f34253900f067e33ec67b8de31d7e51e45fd8e75223a322c73c83e91d21378e6c58f2923ae0a9c4b4814b295a4ce46f193cd1e564d0a74dcebf21ee31aca1a4e9199ca3f342538ff91ffa1bc47ff8fe5201e349c7488ce51f9a129c7fc8ffd201e349c74d9003214a3f647e58fc51d2a320a748cebb24fe4fb4852933d19ba3f649338e911f6539e687b94091d7e51946d18e79207a00347a050f799ca3f342538ff91ffa1bc487b958f1ffe43dc8038d271fca4cfc88e8d5728f23a4c7198e9f19ca403c0c68ebf17f6313473a8c8b189634249298e8b196a4df47988e4528ca502438e94bd26cd3a4e7ff90f7200e3f64a3c8ebf17f639d488e8c8b1c8a5194a048ce51f9a129c7fc8ffd0de2403c66e92671d263ecc76394791d7e2fec73a911d1916391487b8fd919ca3f342538ff91ffa1bc47ff9007201e33749338e931f661c742418c6928ca50249fb921f031a3cc493e918b20da3fd466a939d248e3c3498e8f17085e212c61c8f9724de3d8c8a48efd2b32475c762908e9d8f4c74a5ed40927ee487c6728fcd094e403c19f8cfb19ee00344258c39085652f47638e5f1e52465c7e48969258252b46f193cd203e3cae79580852ba143dea3c8ebf17f639d488e8c8b1c8a5194a0493f7243e33947e684a71ff23ff4378900f1a4e4cf47e2927f19ba31a49338e9f1d2a394c7d984830e3a4c744258c3921ee49bc7b19149231637547fa924707ea566478b842f23ae3b148478f96a1ef3afc5fd8c6928123394807800d109630e421594bd1d8e397c87b91971f924cdc4b492c1013e52b46f18c9724a9423e0c58381211d39166728fcd094e3fe48078d271d324cf47e2927f19ba3a6c93390031d3e394aa04d11d19163afc5fd8e7519ca403c6938e8d1dca3ba49338e9919ba3f1288ecebf17f651e488e94091dbe3ba47225409a23a502475f8bfb1cea4fdc90f8ce51f9a129c7fc900f123a06341548d2727b242bc74d90031f4a3f6484194351ca6436474f901524ce42ec65a8cbd1e524df476094dd1e2e5644a818ff50df6438c8d884b30a7e040478c905720da52a475950afa7b24474a048ebf28f2349c93f933d286a3a62987d5052a054f669ec8f3b223a4c3c64494791ffe3f946728fcd094e3fe47fe900f1786349c81e943b266e42bc89d930f19ca3f3425393f7243e51e475f8c89223a4f6479d903d28764cdca9b8f971d723bf442e885f28123bb45fd8e751ff2403c74d951d21b23fd475e86bf299e48148e7923f07025322857cebb27da5354852513ba61e33947e684a727ee487ca3c8ebf191244749ec8f3b207a50ec99b95371f2e217c7fc8eab26594366693911d19ca3f342538ff920063f6484194791ffa429475d93f7243e3afc9878c8927b23ceca1d93372a6e3e5c77e885d2812) (q (ReplayFast.packedGroup 6 0x52149b890029c7351e49af8bfb1cda39c4a418e8319ca3f34253900f031a349caea8f97243e411c71c8f931f96433c7ec91211f8a4dcca7c951327fd49f6a3c935f17f639c46728fcd094e34ac6828d0124fa38646f08e1924fa51e49af8bfb1ce239a4a418d2719ca3f342538ff9201e063477c8ddf207a35e490f8f97293249fc8288ee925a937867a28f491bc2386493e947926be2fec7368e6929063a0c6728fcd094e3fe47fe86f11ffe3f948078bc31a4e3bf4a4c912f27da49fc90f933d1fb23ecca898ca3232a3b9472b900319a24dc26f0cf97243e38e46bc90cf1f8236841958de1073a4802651d4791d06339480787e51f9a33f467c8f2915e644fc1108ca31c8135e693e935f29063394807818d208e3e4c7e591211af1377e6ef8ef91dde386493e947926be2fec7368e711cd2347ca418e731a4e3ffc7f2933f19ca3f34253900f031a4ed49df8e6f2baa3e5c775921f246e411c75e8fcb22424662737cef9013238cca4cceeb02f2465270ccd2b1a0a340445d894b29a14d7ea3c8fff1fca349c9af8e1920da52647368e671cde4cec0bc8efd1dd64814a3c8c71293239b49fe948319ca3f342538ff91ffa1bc46938eff19124d7c81e92732b1d5266a4c8d272a4a487c70c906d26be51e46728fcd094e39a47388fd71f2e3bac0bc8efd240a51e47348fd719ca3f342538d271ffe3f946f48c5b1d06520c7fc8ffd0de2467c7ec8fb32a264d7c81e947b1c5e322c6938fff1fca33947e684a71ff2403c0c6888f20a25514ab9520590ba465490288bb247d55ce7c0942c9c33520ca3c8ce51f9a129c7fc8ffd0de23864736919f1fb23eccac7935f28f238647348fd719ca3f342538e711a4e3ffc7f28e6d1bd2322ca92921f1f2e05e4ab98f811d7a3bf477594831d0639cc7fc8ffd2a26536c8ca885d0ca651eca679417285a36bca5a90a4a33f349c99e919f26e5536ea3c8e191cda3a0c672900f17863ceca3292b9288733649c04e19a90651e46388ce51f9a129c7fc8ffd0de23ffc7f28d2727fa3bfc7ec8fb31c323394807818d19aa510a70ccd511c3252647338e6f267605e4ab954999a4e51e463893fd1dfe3f64a418ce51f9a129c7fc8ffd0de23ecc7418fff1fca403c3f28cfd19f237a40058e4106f6468270cce1929164c14774948319ca3f342538ff91ffa1bc4693947918e24ff477f8fd91f664d7c7418fff1fca403c3f28cfd19f249cc6f4800b23423c346cd93569c3351e463893fd19ca349c9af8fff1fca403c447885f1c323224a4c4e1990be3ba4693947918e24ff477f8fd91ffe3f9470c8de8a4e751e463893fd19ca349c7ff8fe5201e223ca4ccc8f1cce325499d8f8122523334a4c548b9a4e33947e684a71ff23ff43788fe71ffe3f94a4592731ab6536a9fecd271ffe3f9499f921919ca3f342538ff927f94d7ea3c8e831a4e3ffc6728fcd094e3fe47fe86f1201e0634798927d18d641b49af8d50a90751e47418d271ffe33947e684a71ff23ff4378900f031a520c6548d511f7e3cc493e935f20d93efea418fbf29da3b7ca3c8e8318e2349c6828d011a563ffc7f2933f243233947e684a71ff2403c5e190c11e76519463f8efd240a3d247a282d511764cdc83694d518f239b472a912520063f6477f54d59ffe3f94672900f1786349c6f494d5257131fe69394831ffe3f94a3c8e6f1bd231fc638933f243233947e684a72a4a487c7cb8e71224a3bfc7fc8ffd0de232a46a88e83201e2f0c79d94652572334464e94dea1833efca768edf232a430477d91d0a6bf33549be53fda24a4ff49af4c9d993a4de2654d483195253b476f94791d063ffc7f28ce5201e2f0c6938c6b1ca2217c81e95731b1650ec7378f3b28ca4cdc6f492b906be4e0466c935b20d93946635948ea6b722ec4a59338a38343cc70e5483995253b476f94791ce61fc4a418c6b15b607548e0903f26b5520ea3c8bfb1ce232a43f894ed1dbe3a0c7398ce51f9a129c807818d2906487c7cb8e512b46334c9be8f311a9e470aad1cbfb1cda316c7418fff19ca3f342538ff9201e2f0c4478d27200e394c7e290372322400a728d47917f6520c7368ca929da3b7c7ff8d271ca233947e684a728f22fec738921f1f2e3bf47368fbf195253b476f8e831ff2403c0c695a328f232a43f894ed1dbe39cc672900f031a4bdc7988d4f2385568e8b194652b4646547fa927d27a641b2728d007267a4dcc7a98e512a05458e6728fcd094e3fe469390031f4a3f64a8193731ca355ec72889d6a90751e45fd8e6d195253b476f8d27208e4b5c7c98fd926e6520ca3c8bfb1cda411c7c98fd91a4e3f1462d8ca929da3b7c7418ce5201e2f0c4479037232243b2a41d5032af6275c866910a9f7f32a4a3c8e831a4e3ffc6728fcd094e3fe47fe86f1201e06347df8f3124fa31ac83694830fe2354466a937ca907001c7f78ca929da3b7ca3c8e7323853efe003905f1dbe3efca32931c9f7f51e40038d271f7e520c7368fef195253b476f8e7322c61fc48e15163800e3fbc42e8e831ce63ffc7f28ce51f9a129c7fc900f0ede2f0c6938cf919f6458ca3d8de9257254945358dff1996487c9bb942d217e32648e191a9009a0f3c89f8ff5200a25f470b4fbf90ba40f4a3c8ce51f9a129c7fc8ffd0de23ffc6938c491dfe2fec7ec8f931f7e001c82f8edf28ca) (ReplayFast.packedGroup 6 0x4ff469594791c3e3a747ff8fe519ca403c5e1818d0552349c99d8cd11a5651e470f8e9d1ffe3f94672900f1786349c09c8cd9270232749094cd1a0da33446938fff1fca4cec995928b18a24ff466b8fd9218a349c6958fff1fca4cec90f94791c3e3a746728fcd094e3fe47fe86f1201e2f0c15491451996516c7338b611c3642b49c093ff22663ca4270836b1e763ecc48c8ff51f2e3e3c3fb8ce72215335ea818cd71ffe3f94672900f111e349c8a2952b28b533468038e9919a2399c9cd937b28b6317464e90fb94a20bc487d521396c2516a885c53529593e6693e8ccb1d4a34aca3c8e1f1d3a33948078e7524ce39b47348e731ffe3f9421b8bc3031a349c67c8cf71f3241b409c95bb234a32748c18f311bd23f149f68f29200e3b9c56d910b2879431618384072959442e81e8fac9f333e647528d2b28f2387c74e8ce5201e39d49338e6d1ce239a462d8c511a4e3ffc7f2933f1f9a129c5e1888f22163f647c99047243e3e5c862921319ca3f342538ea51a5651e470f8e9d201e39d49338e7122163f647c99047243e3e5c7368e6918b639cc6938fff1fca4cfc5e1888f206e34aca3c8e1f1d3a3394807843719f233dc7739101207a50f47948287230615cc99b5037a7da38cc64e90370ae6540c8998961292943167528d2b28f2387c74e8ce5201e39d49338e6d1cd2316c7398fff1fca2f0c4478d27277a37a47eb8c9d206e3cec2b99503226627141438919218a3e7c6a58e5ca4272b6c909903727d950f64eb91a89f333a9469594791c3e3a74672900f1cea499c7368e711cd2316c7e684a71ff23ff43788fff1fca2f0c0c6888f1a4e442c7ec90071f264df4adc90471e623fd490f8f971f3233947e684a71d4a34aca3c8e1f1d3a403c73a92671ce2442c7ec8f93208e487c7cb8ff9031a3ffc80395b91fea4df47988e6d1cd2316c7f28bc3111e349ca1e8d2b28f2387c74e8ce5201e06347528e7524ce4df47988e6d1cd2316c7ff8fe51a4e14fc4b086fb21b606349be8f311d4a2f0c64e8f3b2bba331c9a850dba7da2a9c67394ad071a14d48d590db01e2365c71b543daa0640dc9f681a3154e50f47908bbf22de17bc99b543d99ca403c67394ad071a14d48d580f11fe6480c79d943c9f3337a47eb8c9d206e2a9c79d85732a0644cc29f83cf28ce52b429a958f24063b747cc839ca2173a9469594791c3e3a74672900f1cea499c7368e6918b639cc7e684a71786223c693933d1f8a467c9b9927f193a40dc2b9950329ee44cc455910b023a24dc009943f1cb229ac8238e2726ee544c7e5527d9a5651e470f8ce5201e49f47528e9d1c7249f46cd8d2b28f2387c74e8cc51a4e3ffc7f28ce5201e2f0c7a9933d1d323ba469594791c3e3a746628ce5201e2f0c6479381027236848364ee9a7b6327409c8da120d938e671c8ee91cea520a774cd9b1a5651e470f8e9d198a33947e684a71ff23ff43788fff201e06346938bfb1aa24e6c0648da120d938e66cd8d2b28f2387c74e8cc519ca3f342538ff91ffa1bc47ff900f031a349c71c8d9b1a5651e470f8e9d1ffe52246938ee91d4a34aca3c8e1f1d3a33948078e7524ce316c6628bc3111e327481b81392a0636b48364ee99f8a401c8a38da120d938e65fd8d51273603246d0906ca4fb33947e684a71ff2400c93e8d2b28f2387c7509489228e3684836527d9b36394a9afccdd290739b4933547999ca3f342538ff91ffa349ca3c8e7329064d7c5fd8e691ce249f43298e391dd2361c6c49465243e3e5c77e94cf1dca3baca5b54659dd238e46ce90ec9dd338e493e800720be51e49af8bfb1cd2520c6938ce51f9a129c7fc8ffd201e0634774946520a249fc7758f412006429492e8e52a8cb38e4a418ce51f9a129c7fc8ffd28ca400c8528e5322423f2a71cd27d10ba40f49af8e3918d650d271cd27d10ba4334a3c935f17f639b47348c5b29063a0c6938ce51f9a129c7fc8ffd0de2403c5e1818d111e38e2774d27d10ba40f49af8ee918d63eb271cd58f20a23f149b98f5324fe40dc7d7527da8f24d7c5fd8e6d1cd233947e684a71ff23ff4693927d20da38e4a32918b2886395c66c8cdb200642947d295031fb23aecae193729caf349ca3c935f17f639a47ff918b1cae38e4a328f3b1cda39c462d94831d0633947e684a71ff23ff48078bc3111e4e847ec933d1f8a49fc64e90ed214a487c7e58f9719464f0aa21ce3928ca3cec93e906d28f24d7c5fd8e6d29063a0c6728fcd094e3fe47fe86f11ffe403c5e18d27200e394c7e28fb32006544ca2153c3994e544c8ee9162a31738e4a328f3b24fa41b4a3c935f17f639b4a418e8319ca3f342538ff91ffa403c5e18d2719aa4e847ec8fc522423f2c8528c9d993a4e02890cce5201e063489053a19c72519479d9483274138e693e906d28f24d7c5fd8e711d0633947e684a71ff2403c0c68e391e6231ac8c593c31ca63e4c823921f1fea3e5c77e8e3918d649f4836947926be2fec7368e6929063a0c6728fcd094e3fe47fe86f11ffe403c0c6888f1a4e4f4c8038e531cae4cf47e293731f663d4c93f8fab1dda328ca818dd32af652b40e193c7205d38e693e906d28f24d7c5fd8e6d1cd2520c7418ce51f9a129c7fc8ffd0de23ffc7f2900f1786349c71c8efd293244bc9f6927f243e4cf47ec8fb31946544c8ca8ee51dd2)))) (q (q (ReplayFast.packedGroup 6 0x34ac8018fd91f4a4cac73a900f24ce33747e292b921da487ca3c8e1f086e0cfc4478cf919f633dc78d91af1e522a9c4c991831f2e4cdc79d918d230e391c59095432a0546be74e8cdd19ca3f342538ff920063f646938fc5197a32d47d2932b201e223c9238f17235e3c8429f8fa92a0546be74e8cdd2572068c6728fcd094e3fe48018fd91a4e3f1499e8e2f1f4a4cac93e900f111e46bc29980f1202a3d9c7f98fd11f5e2d9c577923e9f5f4cdca198faea9473394807888f1e4214fc5df9503266e24f4a514ec1a61e41b46728fcd094e3fe46958e9d20063f646938fa5265639d4807926719ba3f1499e8e2f257232f4876921f24fa51e470f82a926763fd47608ce51f9a129c7fc8e9d20063f646938fa5265639d4807926719ba3f14154904b21753b067298f231d8244cc85d8f17177e3ca41b590e31f2e0ea407890151d7204747f9929f1fa237c45b39338a67734aca3c8e1f19ca403c15484e121754c3e6728fcd094e3fe46938d2b1d3a3e948018fd9265639d4807926719ba3ff485290ed28f2387c21b8cf919ee4c3c6728fcd094e3fe46958e9d20063f646938fc5267a38bc95c8fa5265643b4a3c8e1f201e10dc0c6888f19f233dc99d91851e524f4c6938ce51f9a129c7fc8d2b1d3a400c7ec933d1c5e51e470f8cf9201e10dc67b92b926764614794927d291256940d18fff1e1e3b9c81f950eab4b451c72953d39fea4f4c7d595a4a61f3aec66c8ff51db6394c82591850806460a76dd479228e5222825cce51f9a129c7fc8e9d20063f646938cdd1f8a3ff4852904b1db637947e5504b9d3a4ae42f58ce51f9a43b490f8d2b28f2387c120913f12f2129c05091331e523fe48018fd91a4e3f147d2932b24fa403c4478fad1f82412c080930e99b334aca3c8e1f19ca403c21b8cf919ee13845c99184ab4b394c7739162a07f40fcad2533b9d3a43b46728fcd094e3fe4695900324fa51e470f900f086e349c67c8cf70192100c5c98e5323063fd456d8ee71e5242844eb94009d3b34aca3c8e1f1a4e3ffc7f2933f19ca3f342538ff9201e10dc5e18cf919ee3a7499d8e89208e33646658d2726763d4c99e8d2b28f2387c74e8fff19ca403c0c694a11e6243149be9006a94349f499d94a12266349c74490471a5651e470f8e9d1d4a3ffc7f2933f19ca3f342538ff9201e2f0c1548e991a4e4cec7a9933d19ca34aca3c8e1f1d3a49f47ff900f086e063467c8cf7242e49f499d94a12266349c7449047243e3d4c99e8fd91a5651e470f8e9d1ffe33947e684a71ff2403c21b8cf919ee4a2c93e933b294244cc6938e89208e34aca3c8e1f1d3a33947e684a7201e2f0c78d8993177e3e649c08e731a4e3a24823921f1ea64cf47ec8d2b28f2387c74e8ce51f9a129c7fc8ffd0de23ffc7f2900f0ede2f0c67c8cfb191e4f6c64e90bf2a26326479d82f11c2e3ecc7e8913f1dba0134a60839ca7034e0479d8fd10d6e2a84a45902917f6068c8d58e71071a519ca56528b9fea2394300900723063b9c79d928b1fa2246444489ab20ae4cb49bb88152b42217c81e948b13ae2fec56d8f6d287d485e8c291a5242e3cec79494a12266349c7449047243e3d4c99e8fd91a5651e470f8e9d19ca3f342538ff91dce4a2c7e8891911122efc4d590571fea4cb42b693771f2e205475b95a110be40f4a458adb2879485e9be90069d334a0474c921724ce39d45fd948b0d6e408c85684e127023fd479d8bbf1fa13a66693933b1ea64cf469594791c3e3a747ff8fe519ca403c5e1818d0552401c74c8c711cd2399c9fe93db2736327410190fa99b341b409c8cd9234a4e0464e8f311726408c9ed8ff52502323c7cc50239ffe3f946939022a42f349c7a9933d1fb233947e684a71ff23ff43788fff1fca403c3f28cfd19f239a47338bfb27b6522c90b885f1b9156866728fcd094e3fe47fe86f1201e1f9467e8cf926ae523c7868e2b1f654dde6938f53267a3f646728fcd094e3fe47fe86f11fce34aca3c8e1f1d3a3ffc7f2933f2432403c5e1888f26ee568453593ff27b6405c7d98d6118ee51b48e0528b873a1adc7e08fad29153e66693933b1ea64cf469594791c3e3a74752927d19ca403c9338e991cea543c5fd948b10bd52866938d2b28f2387c74e8fff1fca33948078bc30ae6332c9c08c9d29414cee665933b1f322fec982928b222e34aca3c8e1f1d3a49f46728fcd094e3fe47fe86f11ffe3f9480784371786349c67c8cf7217a3e645fd9305222e34146808d2b1ffe3f946938c51277644cc81d8d2b28f2387c74e8f992656480c99d8bfb260a4a2c88b8fff1fca349c9a3912912323f6493e8d2b28f2387c6728fcd094e3fe47fe86f11ffe3f94807818d1a4e3f441ce8fef1f823e048038e99273639cc64788e528b63fd4a898993079e3ecc76e91a898a334aca3c8e1f1d3a33948078bc327023e649958c5127fa49f47ff8dc526563f649458c5127fa431469594791c3e15cc8998f3b19ca3f342538ff91ffa1bc4807888f27fe3ecca478fc1073a3f4479089191356540c9968c670d4e42aa6e2d0071b8a3a6285ed06d027246949c08c9d23063cc40648b9327764d1ca2d8f29217a3fd489991291dce27147c08101086a40f47bc89d70026340c8f652039ffe3394807818d1e6243149cd90069fa33f449018ddd22154cee7cc932b18a2) (q (ReplayFast.packedGroup 6 0x3f342538ff91ffa1bc4807888f265a550c755951310963dea65fcca117f639d4672900f24ce32d465f8c63248e32246ab95cd225e487c6268c4b24fa34aca3c8e1f1a023ffc7f28fcd094e3fe4154888f2912349c6849253190e4fb498b883b23aa47dc79484e1014209041b58ff5272a44cc89f8f97272625e475c91651912312c6268d0924a24c94631857d130633947e684a7201e151c80e905723f20b3a8b2d1651e4207440a48c3320da415c6d5941f09164712650cbfb1cea33948079267196a32246ab95cd225e487c6318c4d1896312493e8d2b28f2387c7e684a71ff23ff43788fff1fca0aa44478d271a12328464c9253251e4fb4989870f288251d48ee916f231e445483a8f1113063c8479480a106d63fd489f958f20ae44cc7cb8ee11b464284245811d0da24852650cce5201e223c693933d1f8a49fc3378ca0a88349f478a8d2b28f2387c672900f086e34146808cf919ee26e456f91852306100c8f04c999932328665091dca25f318c73a8f071a5651e470f8ce5201e0aa44478d27208e44bca208f931d463f649338fc51afa32d47f6d1dd194247da83fceb524fa3b8c6d7907703860f94726907f1ed64ce47f68df10132533c6c793c4ab9b49f47718c8917f6318c69594791c3e33947e684a71ff2403c0c6888f2912349cae6942929f23a848a38cd32b724df48368f311b56507c84e800d18723ef472c8fd121323c847d48fc51fb23e4c823921f2a463fd2a7ccce5201e2fecae694291d6a49f46448c631f9a129c44794f9199a516493e8ee319ca3f342538ff91ffa1bc47ff900f0fca349c67c88e1162a058c7e28fd9200e51a49f38f092bbd51668ee91651e420f9c0e882f3226641b4a2c954920aa466408e943f208d53e693e8d9d1e2a3ffcaeb900729f232246938fc51a9a3ad493e8bfb19ca3f342538ff9201e223c6958d051a02487c7cb8b5b1f223e1c7fa8d471f573eac83655cda4fa32245fd8c631ffe33947e684a71ff2349c96e95cd02c63f147ec90071f26575c9969046ab9b2fec631927d25ba33347718f1519ca3f342538ff9201e223c8ee916507ce44ccaa49199208e4cb4ae681a31da14b76666927d1b3a34aca3c8e1f19ca403c0c6888f29123a848a392dd26fa41b44708f31283e459484e8f21001a3ef47e8527d9a5651e470f8ce51f9a129c7fc8ffd201e06344478d2724fa3a748769003214a3e9490f8fd9267a4cac7608e6d18b639c473492b91c5e3f147cb8ebb29ee349c6728fcd094e3fe47fe8e9d214a34ac7d290031fb24cac7608e691d7643b490f8e711f2e4cf47368e2f257239cc93e94791c3e403c0c6915d22660a1c08e942328022b6c0d18e531a723fd2a00d27d19ca3f342538ff91a4e3a747d290031fb24cf47608e73265639a473692b91c5e3ff48528ebb21da487c7388f9722ba44cc143811d28463f1462d8e83201e223ca00927d19ca3f342538ff91a4e3a747d290031fb24cf47608e73265639a473692b91c5e3ff48528ebb21da487c7388f9722ba44cc143811d28463f14741900f031a223c4eb903d2202550c6668d911ca6544c881937b20ae3f2c7fa8f0d0fe254c2a00ce2728023f2c7738ca72a26394c66991dca9ef4cb45ad94f721a233348998d211f224e7c7fa4d2197f6318c4478eb51a42355c6448d591dda466475e872f1b363b9c56d94691a86552471487f11a7a43b442f8435207a3f048b489d724f250044c990b5212a3ea49724d3999a656e2a11d503284622ac6a48d39278a070c7d8515d9a4e33947e684a71ff23ff474e90a51a563e948018fd926563b047348ebb21da487c7388f971cda3f1495c94791c3e403c0c6888f22ba349c6728fcd094e3fe47fe8e9d214a3e948018fd926563b047348ebb1cda3f1499e8e2f25723a0c807888f24223a746728fcd094e3fe46938fa520063f649958ec11cda4ae47fe90a51cd23aec56d8ee71ce649f43f881d51f1240f44eb8f50a4233f2c65395132422570ca81515d9ca650cc9cf915d1fea3f2c5538edd22c5484658591669d8333947e684a71ff234ac74e900328f2387c7608ea11ca63ff48528e971f96349c7d28fd9242231d484193bd1d4651b475d52119a5633947e684a71ff23ff474e90a528f2387c7608e971f96349c7518ebb20063a847298e8d1fb24cf493e92b91c5e2b6c3f881d51c523ad481e89d71ea13b066728fcd094e3fe46938e9d1f4a400c7ec932b1cea3ff485290ed201e06349338cb519ba3f147608f31242234aca3c8e1f19f23394807843719ee3b0479891851e523f342538ff91a4e3a747d290031fb24cac73a9267196a43b40c6934b26fa3d7c7fa52119d764cec7fa930f26fa394a7afce53261f07a401594ac9d83349c6728fcd094e3fe474e90031fb23e949958e75201e499c7fe90a521da3b0475d930f1fea4d2c74e90ed19ca3f342538ff9261e3fd46938ffd214a3b0475d8d2b20063f647d2932b1cea403c9338cdd1f8a32f490f94791c3e10dc3b78cf919f633dc79491851ebe3e5c14381b9266e44fc2ab921103ce491a9a5cd2719ca3f342538ff91a563a748018fd9267a33747178eb51f8a4ae465e8cb51f4a4cac87694791c3e403c0c6888f2b72546c9238e53265a10bc773934b22c64cdc4f18fa8a61f349c6728fcd094e3fe47fe8e9d214a3b0475d930f20da) (ReplayFast.packedGroup 6 0x4eb2982cd272b7a573493e954519ca403c71a95131e9e34ac7ff8fcd094e3fe47fe86f128f2387c7508d511b463a5c771843719f24c148748fd91f663ed417b8fc32a8a3a0c672900f2b9a38d4a89951b1a4e34ac7ff8fcd094e3fe47fe86f128f2387c7508d511d2e3ecc17b927d1f6a487c4478c6326ea415cade932d1b463af473f8e751dc636bc8ed8d411a8a49f46d18ebd1b5e10d46e78fe314323cfa8edd357218a41b41f891db198e437c93b884a9f8738747e19135061a41e4961903d08564d5c8bb931d1e624cdc79d878d21a54eb65ad93ac9c6b349c71a8fa725ae5722a89d27d1a4e57346958fff19ca3f342538ff91ffa1bc4a3c8e1f2a8a3a846a88da31d2e56f47fa930f17aa543c42f8e0b1fb24f847d95545a6be5512a51d27d2912507ca518fd0a6bf39d4672935f201d551663195cd19ca3f342538ff91ffa1bc47ff8fe51a4e37a48cf8fd92a8a544c7d995cd1a4e549463195bd24fa33947e684a71ff23ff43788fff201e223cae0800d207a4b746a882f7291e3b0c8628fab1fe95516ae68d271ffe3f946f48ce5201e223caa255bdab9a34aca3c8e1f1ffe3f94672900f0552223c6938fd71d4656f473a8c631cd2499c65a8cdd1bd219bc7f655bd9a5651e470f95cd1fae3a8c7ff8fe51a4e35dc93e8ce51f9a129c7fc8ffd0de2403c21b87e519fa33e467b93fd1dfe3f647c9904718ea56f46a88da3298610a48d08e411e1a3c4c7bc949128aa4d5aa61d5cd1fae49f46938d2b1ffe33947e684a71ff23ff43788fe51aee4ff4ade8d511b4631d477f8fd91f26411ca3c8e1f1d46403c21b8cf919ee3ecc7da82f71ef2523ca4894559e623fd427091849ef349f469395cd1ffe33947e684a71ff23ff43788fd72b7a35446d18c751ef25152adecce5201e0634ade4c759a4e3bfc7ec8d2b28f2387c751927d19ca3f342538ff91ffa1bc47ff900f0fca33f467c8ed91dc23ecc8038a0328915736ae6927d1ffe31d4a6192e31e164dcc62494c317f6318c96e4c49a0f6401a785d4c32b9a31d497185e124fa3b8c7858bfb18c639d46268c4b189234aca3c8e1f19ca3f342538ff91ffa1bc4807876f111e33e46848cfb19ba39b492392671e2e3a8474b8ded1ca646647d990470e3a487c8c88d2b28f2387c66e8bfb1cea33948078e6d24ce3a846f69199208e487ca61927d2b9a31d49718fcd094e3fe4a148fdb2ba63e5ca9f8ff4a3234cb48738d9d09ea464484583f5229600344258c391e523cb41c58e051f7a4bec8a48e5925da44fc99c93a31c923bcc70b8de72b5a375c0d1938520da1c1c7fa88951b0610bc9d791fb25ea3e5c33591329bdb530cae68c7525c641ec93e52e397f639d46268c4b1a3e347493e8d2b28f2387c6728fcd094e3fe47fe86f1201e349c684901321d24b8c81e8fd919ba39b49338ea11d2e4aa47d98da31bd9530e63a95cd17f631346258d1f1a3a3ffc7f28ce5201e349c68494c318ea2fec9f693131a5651e470f8ea317f639d4672900f1cd2499c66e95cd26e63f646db8fcd094e3fe463a928f2a363fd490f888f1b22415c0ab8c4b189a34249289325203a50a47cb8c871076340456f9133272605a4601849b24fa339480785471a5634146808d9d205644448e28d4720d94fb663a8bfb1cea34aca3c8e1f19ca3f342538ff91ffa1bc47ff8fe5201e349c75d927f27da411c99e8cdd1cda3f649338e8d1d423a5c8038fb309ea120c93e871d03aa368c90f8bfb18c651e46728fcd094e3fe4807888f1a4e359486f914b1fea003461c842b26ea40f497691df20ae3eb41cb8b9d1c91530e971943129864a3e6258c4d1a1234aca3c8e1f1d4639d4672900f1cd2499c66e928f0e1e494c98b91bb05524c4ca2091d509c20dac9ca5313989a312c6848d2b28f2387c7518e7519ca403c734926719ba494c9898ccd18c631243f282a9111e33f467c91dd28ea2c544708e2a98eb57345fd8d271ffe3f9499f8ce5201e223c63a912f257a2fec672900f111e50ca95ed1332b9a322c68f8d1d257a10ac6b49176a25f54147195177a4fa3b8c6ce91771e8249062fd924098c334aca3c8e1f19ca403c1548c60ab9b2fec6448d572b9a44bc90f8c6324fa33947e684a71ff23ff43788fff1fca403c4478d27197e3a0c73495d524fe4fb499e8fd91ef6550c7ec8f7b18c649f46728fcd094e3fe47fe86f11d56212c35b8fa924fa3ffc6728fcd094e3fe4807888f2912329ca89916723ba07441798cd320da3fd4803941f1a0d3ea6ae08fb2aa8733346c895431f52440c82b95131e4207447fa815705da3ecc83695c10ebe417c8fe4cbf97f632246ab95cd225e487c631927d1a5651e470f8ce51f9a129c7fc8ffd0de23ffc8078d27248e32fc7508ea31d2e49fc99e8fd9200e3ecc650927d17f633947e684a71ff2403c693951b1fea0b9c6b24ca1a65a3ed4ae08d6510963fd4755842f1f2d32fe5fd8c6319ca403c9238e7524ce32d44478cbf1f5232846448d572b9a44bc93e8fcd094e3fe47fe86f11a4e5414868954324fe44cca898c9f267a3f648fb8fb30a66417cae051f79e423c5c90f8d2b28f2387c6728fcd094e3fe480784370ede33e467d8cf723ee3c845fd8c631ffe33947e684a71ff2403c794920b1fea438ca6e930f200d47de8c28e171e62092489f8ff50bfa438a7bdd27d19ca))) (q (ReplayFast.packedGroup 6 0x5612a77cd2b28f2349c7ff94ef206644a48c194791a5653bc8948ebb24fa387c6728fcd094e3fe47fe86f11ffe403c517833f1a4e3a248698e53200e35447c98bfb1156411c90f8961199e49f46d48d4b212238c48f590e90c0e214c61e94472581333e9968ccf19e23aa48ba8f9717263adc7fa907d20fe43a28c1d27f267a401c730ce111a4e3ffc7f2933f2502540c7eb927d2ab24f7ca1850d3a4fa384469390d31d12271493e94791a5653bc70f8ce51f9a129c7fc8ffd0de2403c21b8cf919ee3e4c8238e6123063a5c9f08fb2a1a73f64877cc5321dd3a26a3c8d2b29de44a4708927d1c3e33947e684a71ff23ff43788fff201e10dc6938cf919ee540c7a98e89267a411c7ec90071cc2460c8698e9717263ecc7fa8bd527c1398693e8da3243e3b8c69594791c3e33947e684a71ff21e3452e8ff51cc23e5a894cd2b28f2387c672900f086e33e467b8ea10192469275dd4791a5653bc8198e111c3e33947e684a71ff23ff43788fff201e0634693872b0c263aec894927d28f234aca7790330e56184c75d8ee31b3a1ea47908f2f1e6a33947e684a71ff2349c867927d1dc636746728fcd094e3fe46938d4b2bb6549493e8d4b2bb63b8c6ce8d2b28f2387c6728fcd094e3fe47fe86f11a0a34046938f4724120f3c70082e708ba42c471d8f49187a3d14a2390e91aba4aa2a92cff52a4a420445589611a62569c6468e3110a6134c70092c0a19f433c996932f20ae411c1e780b71f2647b47ec8c3d045a3dac98890e71c16427c7a09173210237d4ad35129aa063a24823932d1fea44a475a81a317aa56ec6a851299a4e3844a818f53267a49f469594791c3e3ffc7f29129285a51147a7907b18fb4d7c75090069d6b349c70895031ea64cf46728fcd094e3fe47fe86f11fce49f469594791c3e3ffc7f2933f2432356c6448eb527b631f48798e1d2bae39347414ebb9c2249f469594791c3e349c7ff8fe5267e33947e684a71ff23ff43788fd725023aec93f9503208e4cf49968ff51a961bec89c95b11d07401c6aec0c91ab940ce69594791c3e3394807843719f233dc75190329c2338447418d271ffe3f94ae68d772a8a4ff477f8fd919ca3f342538ff91ffa1bc480787e5031a223c67e8cf9199a1a9ca258d511b5e3ecc61191a10016516c64a8c8f23b938466938d2b1ffe3f94ae68d772a8a4ff477f8fd919ca3f342538ff91ffa1bc4a3c8e1f1c223a5c7d98f291b5e3542708d27d1a4e57347ff8ce51f9a129c7fc8ffd0de238447948d511b463f946bb954527fa3bfc7ec8f93208e487cade8ee3201e0cfc3f2888f19fa33e467d8cf719661a9c6d78fb3184646847158f090016197c789945b227e437c6328c39214e477472c83e7192644cc1ee8fb123862f5475b8ff51f2e11b48c34dafa4fa368c6938fff1fca57346bb954527fa3bfc7ec8f93208e56f47718daf19ca3f342538ff91ffa1bc4807888f1e224f847da82f72b822f540068c391fea40f497d91492682523c89a932d1d5a35146a08f3f260e3744a564cb399ca403c6598cb524cd3ca66958fff1fca349cae68d772a8a4ff4a3c8e1f19ca403c0c68ea1289538466958d271ffe3f94ae68d772a8a4ff477f8fd91f26411c90f94791c3e33947e684a7201e0cfc0c68cfb19ee38446958d271ffe3f94ae68d772a8a4ff477f8fd91f26411c90f927d2b7a3b8ca3c8e1f19ca3f342538ff91ffa1bc47948d391a4e34ac7ff8fe52b9a35dcaa293fd1dfe56f4a3c8e1f19ca403c0c68c6317aa401c750944a98c7349c7ff8fe52b9a35dcaa293fd1dfe56f493e947919ca403c0c6948918c63cec4eb81c3207a3ef4a4592d1200e32ac933914719a64e6c65e8cdd20da3cc4a2d8dab29453cee6318f291a56349c7ff8fe52b9a35dcaa293fd1dfe3f647c99047243e49f4ade8ee328f2387c6728fcd094e3fe47fe86f1201e1f9467e8cf920ee3ec47cb8f090c3a44fc0268fb31846468269ccff50f1a1804010856d226644fc7cb8eb71a7235446d18f3b1d2e3ecc02691c307ca3fbc7b5954d213e490279dcd271a563ffc7f295cd1aee55149fe8eff1fb249f4ade8ee328f2387c6728fcd094e3fe47fe86f1201e10dc3f28cfd19f233dc8d28f3b213a30e472c91c31e1201347d98c23234138467088f972a1e349c7ff8fe52b9a35dcaa293fd1dfe3f647c9904724fa56f47718ce51f9a129c7fc8da31e0e49f46d18d271a563ffc7f295cd1aee55149fe8eff1fb256f47718daf28f2387c6728fcd094e3fe47fe86f1201e10dc67c8cf7278e49f46d195bd1dc645fc17b95c11e624f3a8bfcd2b1ffe3f9469395cd1aee55149fe8eff1fb23e4c823921f28f2387c6728fcd094e403c21b810519f2434c8bf8f3b1e420dfc1f8905720da1d7c8628f8ea78f3ecc74b918523063cc479d909d001a212c81e93c728fa4f5a783ce611fe9543e8038ea1289539869878bd51cc2543a69ccd2b28f2387c672900f031a34e2a25cccd28954b4693e8da3261e4b42631cf291a56349c7ff8fe52b9a35dcaa293fd1dfe3f647c99047243e49f4ade8ee328f2387c6728fcd094e3fe47fe86f11d423a5c6a88fb31b464c3c968903d13ae41dc7d88f97009a187489f5545ab9a38d490f95451d06318cade8f0719ca3f342538ff9201e349c92395132a3610bc9968f971d6e4c149c1947b1a9a) (q (ReplayFast.packedGroup 6 0x387c7468ea1291243bc836941f1b56403c3f28cfd19f24dac7898b271c553d06a44927d21de41b4a0f8dab1e81401e7348f229d1b522493e90ef20da507c6d58fff1d1a401c7708d8d21de41b4862927d1dc235dc6d58d27207a3eb4a3d4d8d801a3d02746cd771aae522493e90ef20da507c6d58e1119ca3f342538ff91ffa1bc480787e51a4e33f467c933d21063d4ca818e8d297649fc6c68d771912467c5fd8d27267a52ec93f8e8d1aae420c734933b1c223d4ca81927d19ca3f342538ff91f7a52b47fa90472ab246626c6c00d1b1a55349b58ed91ca63c4c7d986491c8152ee6bb927d1c22349c99e8f532a0632248cf948921de41b4a0f8ee329753a366bb927d1c22349c99e8f532a0632248cf948921de41b4a0f8d2b28f2387c7468ea3297649fa6bbd48924fa43bc836941f1b56384469594791c3e33947e684a71ff23ff43788fff1a4e35dc7ab90c5288a540cada8e8d1d423a8c74b8e53200e4aa47d9933d1e8249fc61c88ab21f956d670894452a0656d47ab8f311aee2fec6268c4b1a3e3474a44927d21de41b4a0f8dab1e2a34aca3c8e1f1a0a34047ff8fe519ca3f342538ff9201e10dc6938cf91a1233dc9af91a5230a4dcc4e98fd923c23e4c16c9047190e3fd464584e1245e56bca1850fda29243f2a22d0ef20da3d5c8628d7717f634aca3c8e1f1ffe3f946938f5318fa51127abcd7717f6522493e90ef20da507c6d58e111a5651e470f8fff1fca349c7ab8d77291249f4877906d283e36ac6728fcd094e3fe469395b5210256d46bb8bfb24fa34aca3c8e1f19ca3f342538ff9201e06349ef8e6d1d424d7c9b98fd9273e3fd46db5081a102404c7fa903d1f7a3f4448c93371f7233547364f57aa063d4ca22933d26be3a3475090071f5a3d5caa655b59aee49f4877906d1b5614fc37d94ad073a3d9cada4e6d9aee2fec877906d24fa34aca3c8e1f19ca3f342538ff91ffa1bc47ff900f1a4e394c80392a9267a4dcc7368c6926be3a8c74b927f24f63eca6bbcd271ffe3f946728d771fce38d49fe936d1a4e3ffc7f28d771c6a4ff477f8fe7291249f4877906d283e36ac48c905f073a3f44a8f927d21de41b46d59489283e0e747e88d271dfe34aca3c8e1f1d423324901551fa18a401a9b6d33726da417c1ce536d9a56349c77f8fd91f26411ca44927d21de41b4a0f8dab28f2387c6728fcd094e3fe47fe86f11ffe403c3f28cfd19f252b47fa8cd5200e3b84862936d21de41b4862927d1dc2349c77f8fd92912507c6d58d2b28f2387c6728fcd094e3fe47fe86f1201e1f9467e8cf9207a547c7c093571f6639847868e9728914db6a8f800d1f664db474b8c231e2638aaa56d48924fa43bc836941f1b5614fc7e888e913ea52b282fcfff1fca349c6bb8e3527fa522493e90ef20da507c6d5905f258a3d0484e8c75286138d67f38d2b1ffe3f94693948924fa43bc836941f1b5651e470f8ce51f9a129c7fc8ffd0de2403c0c68e351fae38d47f3948924fa43bc836941f1b563ffc6728fcd094e3fe4693909d001a212c81e8e0b1bd2349ca44927d21de41b4a0f8dab213a00347de8e351fce34aca3c8e1f19ca3f342538ff91ffa1bc47ff900f031a24648f88fd11fea43149cf8d509bd34cdc6f4948924fa43bc836941f1b56427461c8e59001a4334771921f1a5651e470f8ce51f9a129c7fc900f067e0f3ca739077226e4cb26f4cff519aa401c8628f809faf3f5c7518e6926be32cc9b98de91fb24cec7fa853f1bca4d146304de5a266379493e90ef20da36ac77090c50fee4b049ac4de59aa24df46f28f311f663f4476c95110739335669594791c3e3a84672900f086e33e467b88e50f1a4612877cd2b28f2387c6728fcd094e3fe47fe86f11ffe403c0c68d2721de3354a778da3228e43bc69594791c3e33947e684a71ff23ff43788fff201e063469395bb200e354499e937317f622ac93f8ea326bd53be6d194ef2266534493e91471b52347468f8bfb1c664274006884b1872433493a8e5927a217847d88a6d211533566a88ea119aa03249cd4e339c66368c8778d2b28f2387c7ff8ea31db64d7c6c04e339b4643bc69594791c3e349c7ff8fe5267e49fc7198c7d98fa4cf26d1d27d228e36a4a77913321de34aca3c8e1f19ca3f342538ff91ffa1bc47ff900f031a349c6448d491b463dacadd90071aa24cf46988f5324fe0ee45fd8e691b3a4fe4822888f1f8a5414a818c5312c235248f791990202411c7fa951b26593dae8a38d4929de44cca68927d1b5230f41168f6b1e823b2c9e2835926024ce26d1d4ef2266534493e91471b52349c771909d001a52eca3d54d1a4fa34ac6828d0109c653428a3d0ef1c2234aca3c8e1f1a4e3ffca4495031ea64cf48038ea1228d43be6958d271c2249f48778fd91f26411c6d18ee129de44cca3c8e1f19ca3f342538ff92582427c0068cd929de44cc84f800d219a4b046938e1124fa43bc7ec8f93208e487c6d18ce51f9a129c7fc900f145e44047a78fe7138a3e046708d431e624cb48f68cf1298d33667308ea319b23fd498790a126b21fdc7f3509fa4fa368c7708d2b1a0a3404aa6909f29a317eca6852c1886a40f4006927d1b463b84aa6909f0bf64b027f3cfe71c223ffc7f28d5b1ac250b27f3cd2719ca3f342538ff91ffa1bc470895031fce3ffc7f2933f2432) (ReplayFast.packedGroup 3 0x33946939489201e34ac154818d28f2387c93e8e1121de41b46d5941f1aee32246ab8e8d1d424cf469594791c3e3a347508d771912522493e90ef20da507c6d58e111a4e3ffc7f2933f19ca3f342538ff91ffa1bc4807818d05523f647c990471e82003461c8fbd28f639645fd8cc91e1e3ecc9cf937d1fea3cc4a568fd12a062efc0c493db266e50fc75c8e27200e4a0299ed33d233e420ca5d8f5317f649fca818e691a9232cc791937d22663cc448c91071fa1389e0d18e269e1f3a347878ce51f9a129c7fc8ffd0de23c44ac74f419fb233947e684a71ff23ff43788d2b24fa3d0476c8fb328f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4040000000000040080010000000000080440000000040400800400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4040000000000040080010000000000080440000000040400800400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have b23 : plus l z d 23 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 23 = true ↔ _s 22 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j8.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun a => (j5.mp) (eq.mp a))
  have b57 : plus l z d 57 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 57 = true ↔ _s 56 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j12.mpr trivial)
  have b80 : plus l z d 80 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ _s 15 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j10.mp) (eq.mp a))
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
    exact Bool.eq_false_iff.mpr (fun a => (j6.mp) (eq.mp a))
  have b117 : plus l z d 117 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 117 = true ↔ _s 52 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 52 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j11.mp) (eq.mp a))
  have b121 : plus l z d 121 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 121 = true ↔ _s 56 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j9.mp) (eq.mp a))
  exact peel_all [8,34,47,58,66,102,106,115,160,175,186,234,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b23,b29,b33,b51,b53,b57,b80,b87,b93,b117,b121]) rfl
