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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 472235418401)) (leaf 105015105871919)) (.fork (.fork (leaf 4538769) (leaf 55040553)) (leaf 118211393167559))) (.fork (.fork (.fork (leaf 4309257) (leaf 1148880900271092483464258715728)) (leaf 443509318355)) (.fork (leaf 134706081079523) (leaf 46732801155093)))) (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 4407683)) (leaf 4407759)) (.fork (.fork (leaf 4571573) (leaf 836910939368709853920291733522)) (leaf 40134926016521))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 46574649350)) (leaf 931005867666333555936184696888)) (.fork (leaf 135801968418967) (leaf 451160662759))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211063) (leaf 141304358969585)) (leaf 86322065793051)) (.fork (.fork (leaf 4424177) (leaf 53331750412305)) (leaf 55433817))) (.fork (.fork (.fork (leaf 42817151055) (leaf 443375084243)) (leaf 4260161)) (.fork (leaf 66527500738601) (leaf 931005867666333557036501631032)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 478275953455)) (leaf 4391267)) (.fork (.fork (leaf 4522423) (leaf 53332287348761)) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 4538831)) (leaf 4456953)) (.fork (leaf 101716972740661) (leaf 4440549))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 120, 40] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 75, 123] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 226)) (leaf 69827243729007)) (.fork (.fork (leaf 4424109) (leaf 53025075)) (leaf 87421577486363))) (.fork (.fork (.fork (leaf 673) (leaf 40266702889)) (leaf 114912455172233)) (.fork (leaf 68727060930605) (leaf 66528306044981)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 135805324288227)) (leaf 29140078370853)) (.fork (.fork (leaf 124802288099427) (leaf 4276569)) (leaf 58384727))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 469148033815)) (leaf 53332689952847)) (.fork (leaf 58399683) (leaf 1129071441200555326253214793800))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 96210421899279)) (leaf 615)) (.fork (.fork (leaf 4489697) (leaf 22541666164741)) (leaf 4506063))) (.fork (.fork (.fork (leaf 4227393) (leaf 5218508)) (leaf 53330676293649)) (.fork (leaf 4506093) (leaf 442032743119)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 861672761804897222335639683100)) (leaf 98416693764227)) (.fork (.fork (leaf 64328477483107) (leaf 585)) (leaf 4506087))) (.fork (.fork (.fork (leaf 450892194535) (leaf 30239724216359)) (leaf 70926889394241)) (.fork (leaf 4555177) (leaf 62127843418185))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(endC h 42 true (by decide))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (dblC h 37 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 3 (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 47782756376)) (leaf 871577492225609516479488393248)) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 97318389293101)) (leaf 4456945))) (.fork (.fork (.fork (leaf 4489629) (leaf 4358523)) (leaf 69827243532351)) (.fork (leaf 911196409186092210184164016208) (leaf 70927023825007)))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 54712833)) (leaf 62129453998121)) (.fork (.fork (leaf 141304224751841) (leaf 135805726941411)) (leaf 132507191861423))) (.fork (.fork (.fork (leaf 132507057856721) (leaf 43435608825863)) (leaf 136905372803301)) (.fork (leaf 123709622509721) (leaf 64328208916533))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 460154348287)) (leaf 72019286728707)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 43433863536647)) (leaf 851768033450220264447797690392))) (.fork (.fork (.fork (leaf 4424193) (leaf 4522453)) (leaf 4358525)) (.fork (leaf 4588017) (leaf 70926889590897)))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 70925010280481)) (leaf 58384717)) (.fork (.fork (leaf 40133852274697) (leaf 871577492225609516479219892256)) (leaf 123709890961617))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 1124114240803434059977488121926)) (leaf 452368769771)) (.fork (leaf 46734143692805) (leaf 57252663))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(incC true 19 38 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 64, 16] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 67, 35] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 69825498701903)) (leaf 68727329169461)) (.fork (.fork (leaf 135805190037703) (leaf 1010224360840251973481320742936)) (leaf 132505178595473))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 66526963769429)) (leaf 955748349207967563039883952259)) (.fork (leaf 136905775308983) (leaf 4571545)))) (.fork (.fork (.fork (.fork (leaf 123709890961569) (leaf 141303956250849)) (leaf 569)) (.fork (.fork (leaf 58203051) (leaf 56515293)) (leaf 5021748))) (.fork (.fork (.fork (leaf 476933612333) (leaf 4555241)) (leaf 30238650343447)) (.fork (leaf 458543538941) (leaf 4505999))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 42951385169)) (leaf 141304358772929)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 464584073995)) (leaf 4522391))) (.fork (.fork (.fork (leaf 65426915254295) (leaf 1267728283084220674327277469824)) (leaf 4358529)) (.fork (leaf 136905641238745) (leaf 44535388872717)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 466060649233)) (leaf 57088803)) (.fork (.fork (leaf 44) (leaf 4456849)) (leaf 40133315338245))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 34636696870927)) (leaf 53331750412365)) (.fork (leaf 57729259741193) (leaf 55810695))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(monoC true 21 6 (by decide))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [44, 59, 11] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 6] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(incC true 23 47 7 (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 99513654517813)) (leaf 48933703852101)) (.fork (.fork (leaf 138003407790235) (leaf 58384737)) (leaf 31339772813337))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 58384753)) (leaf 4538785)) (.fork (leaf 53332689936415) (leaf 4374825)))) (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 29139004497941)) (leaf 4301323)) (.fork (.fork (leaf 53330676293661) (leaf 34637770743847)) (leaf 99513654550581))) (.fork (.fork (.fork (leaf 435992208065) (leaf 58384671)) (leaf 105015105904687)) (.fork (leaf 68727597867061) (leaf 4456873))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 85218258280459)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 4555261)) (leaf 4391281))) (.fork (.fork (.fork (leaf 470893077275) (leaf 76424849481731)) (leaf 58384685)) (.fork (leaf 641) (leaf 37933755179011)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 85214097530899)) (leaf 137997233119347)) (.fork (.fork (leaf 55528894341157) (leaf 48933166964745)) (leaf 1010224360840251973481186525208))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 53332287348821)) (leaf 95115071070253)) (.fork (leaf 56908557) (leaf 767577834835439091427274178582))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(endC h 14 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 44, 4] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 50467438656)) (leaf 635)) (.fork (.fork (leaf 69827243728991) (leaf 141304358904033)) (leaf 46440415236))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 911196409186092210183895384112)) (leaf 106114751766673)) (.fork (leaf 4325729) (leaf 757673105447744466510940487698)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 92919001391241)) (leaf 57645927)) (.fork (.fork (leaf 70926621024345) (leaf 51129505521691)) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 54352341) (leaf 136903762043093)) (leaf 4596271)) (.fork (leaf 70927023611969) (leaf 463107498759))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 455858856691)) (leaf 822053845287203943693542785036)) (.fork (.fork (leaf 4276601) (leaf 18144022454287)) (leaf 61027123585039))) (.fork (.fork (.fork (leaf 4358521) (leaf 4489713)) (leaf 469282267927)) (.fork (leaf 4522431) (leaf 134702322573365)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 4506059)) (leaf 52822711)) (.fork (.fork (leaf 4243795) (leaf 4489665)) (leaf 53746059))) (.fork (.fork (.fork (leaf 122) (leaf 4571571)) (leaf 136901614280857)) (.fork (leaf 47830836371463) (leaf 96210421866511))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [64, 52, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 132506252353681)) (leaf 473846227747)) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 23641312026627)) (leaf 67626341195803))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 4588003)) (leaf 43432789811215)) (.fork (leaf 66526426865689) (leaf 42414448713)))) (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 72019286777859)) (leaf 457066963705)) (.fork (.fork (leaf 4473321) (leaf 437468783299)) (leaf 990414902064898750246649135120))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 767577834835439091427274276902)) (leaf 653)) (.fork (leaf 114912857825423) (leaf 97318524526737))))) (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 1143923699357457876775989264462)) (leaf 4309317)) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 69827109511223)) (leaf 812149115899509319876720771140))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 66528037642341)) (leaf 629)) (.fork (leaf 99509359501333) (leaf 106115288703145)))) (.fork (.fork (.fork (.fork (leaf 38118957065) (leaf 926053502751125314043747418166)) (leaf 95111849811981)) (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 53975463)) (leaf 66528440164439))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 4571575)) (leaf 4424093)) (.fork (leaf 4497955) (leaf 5014111))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩,(incC true 28 56 10 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 51, 43, 27, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 911196409186092210184164016176)) (leaf 123709622493385)) (.fork (.fork (leaf 31339772813353) (leaf 69823216607263)) (leaf 4407803))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 88520954912905)) (leaf 120407194820635)) (.fork (leaf 4489725) (leaf 133)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 4522393)) (leaf 4587977)) (.fork (.fork (leaf 4276505) (leaf 123709085573321)) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 2163392811492445440261135065858036871672676356)) (leaf 990414901474535384244131266576)) (.fork (leaf 53959077) (leaf 95119232573485))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 13745036271621)) (leaf 1010224360840251973481320841240)) (.fork (.fork (leaf 51407077454) (leaf 54843921)) (leaf 827006209390692394298373619726))) (.fork (.fork (.fork (leaf 4325757) (leaf 4211019)) (leaf 140200686117039)) (.fork (leaf 1158785629363652716749034520660) (leaf 4243813)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 55531042054213)) (leaf 70926620958785)) (.fork (.fork (leaf 4522451) (leaf 4555257)) (leaf 4440451))) (.fork (.fork (.fork (leaf 4391269) (leaf 1109271653573455062323789299776)) (leaf 846815668756404478836625424406)) (.fork (leaf 138003407855771) (leaf 66528440148023))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 4440499)) (leaf 70926889525345)) (.fork (.fork (leaf 40132468775) (leaf 1247920940039705221737177874552)) (leaf 1084509830362490931463398277174))) (.fork (.fork (.fork (leaf 69825498701911) (leaf 4473337)) (leaf 53331750412361)) (.fork (leaf 14844279480323) (leaf 4358465)))) (.fork (.fork (.fork (.fork (leaf 4276549) (leaf 4489709)) (leaf 99517413531813)) (.fork (.fork (leaf 767577834835412069279418597398) (leaf 130304812884013)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 4227369)) (leaf 127005875314855)) (.fork (leaf 110511187435657) (leaf 139105066262651))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 136905775325399)) (leaf 4309265)) (.fork (.fork (leaf 132503030849709) (leaf 58039191)) (leaf 767577834835439091427274276886))) (.fork (.fork (.fork (leaf 53598585) (leaf 140204444672215)) (leaf 4276521)) (.fork (leaf 1005271995260933923337441165334) (leaf 127005875364007)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 48934106603545)) (leaf 4210987)) (.fork (.fork (leaf 1183538385630951721292142985310) (leaf 70926889590881)) (leaf 57730333745161))) (.fork (.fork (.fork (leaf 43756789853) (leaf 127005338443943)) (leaf 250)) (.fork (leaf 4210975) (leaf 69825364353055))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 79, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [44, 52, 4] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 70926889607277)) (leaf 52883652708)) (.fork (.fork (leaf 96210421899303) (leaf 12644987756547)) (leaf 14844816416771))) (.fork (.fork (.fork (leaf 141302345490649) (leaf 52642485)) (leaf 4530727)) (.fork (leaf 1208302022488926717672722595944) (leaf 1228113899115955196763739390064)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 42280214599)) (leaf 138005018599603)) (.fork (.fork (leaf 70927023349823) (leaf 99517815234611)) (leaf 4325717))) (.fork (.fork (.fork (leaf 56367819) (leaf 141304224686305)) (leaf 861672762837928402911926845468)) (.fork (leaf 96218744217647) (leaf 817101480593356630685620125706))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 66527500738633)) (leaf 434515632827)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 99509896421429)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 54696447) (leaf 140202833862863)) (leaf 822024830477183337389646970892)) (.fork (leaf 464449839883) (leaf 57826173)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 762606125262424593148619816980)) (leaf 134702322458677)) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 56924943)) (leaf 43085619283))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 123708011454617)) (leaf 132506789159081)) (.fork (leaf 140204713140347) (leaf 125906229502117))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 128] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 100, 84, 52] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 54893079)) (leaf 35738356211759)) (.fork (.fork (leaf 136905372803241) (leaf 125908377215173)) (leaf 40133315338247))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 50064736314)) (leaf 62129454227497)) (.fork (leaf 57105189) (leaf 128108608643239)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 137997233135739)) (leaf 136905372803303)) (.fork (.fork (leaf 4227457) (leaf 633)) (leaf 57731139264581))) (.fork (.fork (.fork (leaf 4407727) (leaf 42334217674757)) (leaf 101717107974313)) (.fork (leaf 4538777) (leaf 470624609051))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 679)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 56548065) (leaf 66524279119897)) (leaf 35737416605713))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 48932092846089)) (leaf 454248047345)) (.fork (leaf 22541129293829) (leaf 136904835899593)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 95118293082253)) (leaf 4227413)) (.fork (.fork (leaf 4530727) (leaf 33538661785629)) (leaf 62128917192783))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 136904835915945)) (leaf 18144022437905)) (.fork (leaf 141303419248849) (leaf 1010224359954776731096469012504))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [4, 28, 44] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [104, 112, 120, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 432904823479)) (leaf 1228113899115955198964373258352)) (.fork (.fork (leaf 17043571204103) (leaf 4366867)) (leaf 72018749874179))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 70926621089889)) (leaf 4292939)) (.fork (leaf 4235779) (leaf 4227345)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 4374811)) (leaf 4497955)) (.fork (.fork (leaf 96214716899367) (leaf 4407695)) (leaf 467805692693))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 461630923525)) (leaf 64328209031237)) (.fork (leaf 70925010214945) (leaf 4260217))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 53614971)) (leaf 68726792233005)) (.fork (.fork (leaf 4243837) (leaf 4374849)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 4374829) (leaf 107212249784323)) (leaf 4473241)) (.fork (leaf 130303739076653) (leaf 466194883345)))) (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 1109252612881106658073752371264)) (leaf 66526426865737)) (.fork (.fork (leaf 140204578660475) (leaf 140204577906811)) (leaf 4555265))) (.fork (.fork (.fork (leaf 47832447049751) (leaf 56875785)) (leaf 473980461859)) (.fork (leaf 4325725) (leaf 43354087511))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [40, 64, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 140203907735759)) (leaf 458812007165)) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 4342101)) (leaf 53582199))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 841863304062557166928214507588)) (leaf 4440573)) (.fork (leaf 53008689) (leaf 141304224768245)))) (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 4292929)) (leaf 141304358985975)) (.fork (.fork (leaf 822053845287203943693542834188) (leaf 70927023824991)) (leaf 52228882915351))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 4440571)) (leaf 70927023743073)) (.fork (leaf 4506031) (leaf 437737251523))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 48933703852041)) (leaf 54532587)) (.fork (.fork (leaf 123709622493337) (leaf 66528037642313)) (leaf 57269049))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 846815668756377456688769843222)) (leaf 4522491)) (.fork (leaf 128106594902153) (leaf 66526963769431)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 55974555)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 106113677861009) (leaf 458677773053)) (leaf 4342113))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 96211495673871)) (leaf 4555235)) (.fork (leaf 4227429) (leaf 4334095))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩,(incC true 18 37 8 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 4] (by decide)) (by decide +kernel))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 452637237995)) (leaf 123710025162959)) (.fork (.fork (leaf 4587973) (leaf 86322064891931)) (leaf 4522465))) (.fork (.fork (.fork (leaf 4506029) (leaf 57072417)) (leaf 99509896388659)) (.fork (leaf 443643552467) (leaf 18143888236557)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 67627683438643)) (leaf 4407731)) (.fork (.fork (leaf 1242966761957119472988094644342) (leaf 132507057823917)) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 16084304263614980227)) (leaf 131407143362735)) (.fork (leaf 16079734143533146123) (leaf 792339658304644129070137147424))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 1084492905179650891422031331382)) (leaf 39033266823171)) (.fork (.fork (leaf 58384665) (leaf 140203907735783)) (leaf 15976151900248694787))) (.fork (.fork (.fork (leaf 58384681) (leaf 97318390276241)) (leaf 141304224555201)) (.fork (leaf 4358441) (leaf 134702322065461)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 140203773255855)) (leaf 911196408632676376074215096368)) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 55531042086981)) (leaf 138005152948451))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 141303956119769)) (leaf 671)) (.fork (leaf 55530505150469) (leaf 54628696190))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 90] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 1247918824308831417896466317432)) (leaf 139105067245805)) (.fork (.fork (leaf 35738356211743) (leaf 69825364418639)) (leaf 1129071441495734758279361364040))) (.fork (.fork (.fork (leaf 460020114175) (leaf 134702859460661)) (leaf 639)) (.fork (leaf 35737416622125) (leaf 110512261177481)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 1158785629216065251710269030484)) (leaf 645)) (.fork (.fork (leaf 461496689413) (leaf 4292941)) (leaf 4276563))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 67627817787491)) (leaf 53942691)) (.fork (leaf 62127843385361) (leaf 136904298930389))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 136905775440055)) (leaf 4522421)) (.fork (.fork (leaf 7194383321030331514884) (leaf 123705863938201)) (leaf 56351433))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 55630449)) (leaf 4424157)) (.fork (leaf 4432411) (leaf 44025258081)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 57809787)) (leaf 70926889607285)) (.fork (.fork (leaf 464852542219) (leaf 473711993635)) (leaf 4235779))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 649)) (leaf 53332287332425)) (.fork (leaf 58384761) (leaf 54319569))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 118] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(monoC true 9 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025212121) (leaf 467671458581)) (leaf 1129071441495703231432567619656)) (.fork (.fork (leaf 53565813) (leaf 123710025113807)) (leaf 1119161876109595754168954421316))) (.fork (.fork (.fork (leaf 455724622579) (leaf 45099130993)) (leaf 133605897429091)) (.fork (leaf 4211071) (leaf 1188499817268455153417690808416)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 931005867666333557035696324664)) (leaf 464718308107)) (.fork (.fork (leaf 4473239) (leaf 7129)) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 123709622460577)) (leaf 1148876064014398190837610709072)) (.fork (leaf 99517816021045) (leaf 4227453))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 68725987057749)) (leaf 5014110)) (.fork (.fork (leaf 453979579121) (leaf 132506252353737)) (leaf 123705863905425))) (.fork (.fork (.fork (leaf 4588005) (leaf 87421577420827)) (leaf 985462536780692576485103419406)) (.fork (leaf 52212482138) (leaf 1193447346517305449837751713954)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 990405230067978467210733617168)) (leaf 45501833335)) (.fork (.fork (leaf 50601672770) (leaf 58384767)) (leaf 4473289))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 46734412161093)) (leaf 4473301)) (.fork (leaf 51132727140365) (leaf 139104933028021))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 57, 113, 121] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 104, 80] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 72, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 6] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 22541666230281)) (leaf 4432411)) (.fork (.fork (leaf 134702591025205) (leaf 137996964618331)) (leaf 455590388467))) (.fork (.fork (.fork (leaf 99516876496949) (leaf 51133264076869)) (leaf 1143928535060736335292688089166)) (.fork (leaf 99516339658901) (leaf 47245819920)))) (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 4424137)) (leaf 53331750395977)) (.fork (.fork (leaf 623) (leaf 58384705)) (leaf 4522419))) (.fork (.fork (.fork (leaf 42145980485) (leaf 4538849)) (leaf 62128917192777)) (.fork (leaf 631) (leaf 95110776053773))))) (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 26941189365801)) (leaf 56531679)) (.fork (.fork (leaf 22541129293831) (leaf 140204310323383)) (leaf 41877512257))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 62127843434573)) (leaf 4588001)) (.fork (leaf 53823291506) (leaf 62128917192721)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 7147429601283)) (leaf 54876693)) (.fork (.fork (leaf 647) (leaf 1262776220732490710621275799678)) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 53331750395921)) (leaf 1049843277800734667185996464168)) (.fork (leaf 4522457) (leaf 55417431))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 4243797)) (leaf 31338296188937)) (.fork (.fork (leaf 846815668756404478286534066198) (leaf 4260209)) (leaf 463241732871))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 139103322218709)) (leaf 439079592649)) (.fork (leaf 57729796874249) (leaf 4243789)))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 100617327796375)) (leaf 827006209981051255601953816590)) (.fork (.fork (leaf 42686259806) (leaf 141303419248833)) (leaf 172))) (.fork (.fork (.fork (leaf 4456857) (leaf 106115691323567)) (leaf 653673446877058986333161201670)) (.fork (leaf 11545476112387) (leaf 62129856700463))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 945862961526514563876414799934)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 54663675) (leaf 53332555702301)) (leaf 62128917192781))) (.fork (.fork (.fork (leaf 4563499) (leaf 66524279136309)) (leaf 67627683438675)) (.fork (leaf 120406926319643) (leaf 926053502972490749277473914934)))) (.fork (.fork (.fork (.fork (leaf 132507192058063) (leaf 39058595863)) (leaf 55253571)) (.fork (.fork (leaf 127008828317795) (leaf 138003542139035)) (leaf 55777923))) (.fork (.fork (.fork (leaf 4424185) (leaf 139104664461493)) (leaf 85218258313243)) (.fork (leaf 841863304062539150880236142612) (leaf 1242968575345848894931856703606))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 28] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 52, 4] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [87, 88, 95, 96] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12, 20, 36, 68] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 51, 27, 123] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 133606166782051)) (leaf 665)) (.fork (.fork (leaf 70926889525313) (leaf 68727732084829)) (leaf 470758843163))) (.fork (.fork (.fork (leaf 467537224469) (leaf 124807791796355)) (leaf 127008023060679)) (.fork (leaf 4571549) (leaf 4440517)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 4309289)) (leaf 54494462076)) (.fork (.fork (leaf 62125695672361) (leaf 4292877)) (leaf 1109271653573446052925511303232))) (.fork (.fork (.fork (leaf 57285435) (leaf 454113813233)) (leaf 55958169)) (.fork (leaf 18143888236565) (leaf 1228113899115955198964373520496))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309261) (leaf 4292961)) (leaf 134705007239381)) (.fork (.fork (leaf 120407060602907) (leaf 643)) (leaf 141304224751809))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 69827243663455)) (leaf 51944013910)) (.fork (leaf 88521223381137) (leaf 4407751)))) (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 43891023967)) (leaf 98)) (.fork (.fork (leaf 575) (leaf 657)) (leaf 96217938927759))) (.fork (.fork (.fork (leaf 4571523) (leaf 15971647750865510403)) (leaf 599)) (.fork (leaf 55073325) (leaf 141304224751857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(incC true 15 31 6 (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 4972590)) (leaf 4342093)) (.fork (.fork (leaf 55614063) (leaf 106115557138605)) (leaf 4301323))) (.fork (.fork (.fork (leaf 4538837) (leaf 4522495)) (leaf 136904835801289)) (.fork (leaf 58022805) (leaf 56498907)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 136904298930391)) (leaf 99509627953173)) (.fork (.fork (leaf 141304358985951) (leaf 4260113)) (leaf 4227441))) (.fork (.fork (.fork (leaf 131404458746027) (leaf 4424089)) (leaf 1109271653573455062324326301760)) (.fork (leaf 136901614297269) (leaf 132506252353743))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 66524816023605)) (leaf 35737416605737)) (.fork (.fork (leaf 4292909) (leaf 47380054034)) (leaf 55827081))) (.fork (.fork (.fork (leaf 4489723) (leaf 119311307448473)) (leaf 66527500640329)) (.fork (leaf 58384693) (leaf 121506840682651)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 47830836387863)) (leaf 105015105675311)) (.fork (.fork (leaf 4276565) (leaf 4506065)) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 70926084202601)) (leaf 140204444672231)) (.fork (leaf 101716973494325) (leaf 4473271))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(monoC true 21 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30238650327047) (leaf 4505987)) (leaf 136905372803273)) (.fork (.fork (leaf 4374815) (leaf 72018481422339)) (leaf 123710025162911))) (.fork (.fork (.fork (leaf 52828443) (leaf 26)) (leaf 58006419)) (.fork (leaf 139103322218653) (leaf 58384695)))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 4211043)) (leaf 105015105904807)) (.fork (.fork (leaf 4358513) (leaf 1158785629363652716749034913876)) (leaf 1168690358751333830316596461656))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 72019286745091)) (leaf 96214716899343)) (.fork (leaf 1228113899115946189564484649072) (leaf 58384765))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 62129722662957)) (leaf 4424161)) (.fork (.fork (leaf 4325683) (leaf 61027123585063)) (leaf 822053845287149898848545570828))) (.fork (.fork (.fork (leaf 40133852209159) (leaf 4489645)) (leaf 130304007577645)) (.fork (leaf 31339638497305) (leaf 131403384971311)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 16084238292916330507)) (leaf 48934106603603)) (.fork (.fork (leaf 136905641205941) (leaf 136904835899561)) (leaf 460288582399))) (.fork (.fork (.fork (leaf 53926305) (leaf 140204578889967)) (leaf 4596271)) (.fork (leaf 4424129) (leaf 53188935))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 27] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 116008879808643)) (leaf 35737953558581)) (.fork (.fork (leaf 48930482233353) (leaf 62125695688749)) (leaf 792339655980340863884071403552))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 4440477)) (leaf 53332555767885)) (.fork (leaf 45636067449) (leaf 136903762043081)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 53385567)) (leaf 40134925950981)) (.fork (.fork (leaf 44535388905489) (leaf 1129071441495734758279226654792)) (leaf 452771472107))) (.fork (.fork (.fork (leaf 4587983) (leaf 4292891)) (leaf 52231030431771)) (.fork (leaf 70926621089897) (leaf 4342033))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 43433863553039)) (leaf 132507192074449)) (.fork (.fork (leaf 136905775554777) (leaf 4506057)) (leaf 70927023808625))) (.fork (.fork (.fork (leaf 136905775456473) (leaf 22541666164743)) (leaf 39035280089091)) (.fork (leaf 4325697) (leaf 39192829977)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 51132727140421)) (leaf 35736342749201)) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 4276581)) (leaf 69827109511255))) (.fork (.fork (.fork (leaf 4571561) (leaf 577)) (leaf 871577492225609516479488393296)) (.fork (leaf 4555201) (leaf 66527500509225))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4211027)) (leaf 1059748007188411278803332268172)) (.fork (.fork (leaf 44964896879) (leaf 4440501)) (leaf 136903762026697))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 85222151577731)) (leaf 1084509830362490931464203714614)) (.fork (leaf 141304358969569) (leaf 4522461)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 4555259)) (leaf 4456887)) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 66528305913909)) (leaf 55024167))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 53221707)) (leaf 111610833232003)) (.fork (leaf 931005867408065628105368862776) (leaf 1267728283084220669928156954752))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 62127843434569)) (leaf 24740152582149)) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 138005287166179)) (leaf 4506089))) (.fork (.fork (.fork (leaf 4243787) (leaf 53286355050)) (leaf 4210999)) (.fork (leaf 136904298930329) (leaf 871577492225609515379708264480)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 1030033819615609698665949691936)) (leaf 4440531)) (.fork (.fork (leaf 140203907735727) (leaf 30239724199943)) (leaf 4522493))) (.fork (.fork (.fork (leaf 48453926946) (leaf 70925010313249)) (leaf 96218475782191)) (.fork (leaf 4424105) (leaf 123709890896033))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 64, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 104, 80] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 4538781)) (leaf 80823433846787)) (.fork (.fork (leaf 140202833862871) (leaf 443777786579)) (leaf 4268551))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 56154801)) (leaf 45631544647683)) (.fork (leaf 96214716899371) (leaf 70922862583841)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 1188499817268455151218130681952)) (leaf 132507192058031)) (.fork (.fork (leaf 132506789404841) (leaf 931005867666333557036501762104)) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 4260159)) (leaf 55056939)) (.fork (leaf 4211023) (leaf 4243757))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 132504104607917)) (leaf 139100905971885)) (.fork (.fork (leaf 47834058006599) (leaf 737863646672391243276268879882)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 51809779796) (leaf 1218209169838954549289179250796)) (leaf 1188499817268446144018875940960)) (.fork (leaf 70927023825015) (leaf 55530236715013)))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 133605898084451)) (leaf 56171187)) (.fork (.fork (leaf 70926889607261) (leaf 4473257)) (leaf 18144022454295))) (.fork (.fork (.fork (leaf 49796268086) (leaf 64328745918563)) (leaf 139105067180253)) (.fork (leaf 4342047) (leaf 827006209981051255601953849358))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 38521659407)) (leaf 85214231748619)) (.fork (.fork (leaf 4325685) (leaf 1049843277800703140339202981928)) (leaf 5218380))) (.fork (.fork (.fork (leaf 601) (leaf 1049828770395719859609753681960)) (leaf 136905775440087)) (.fork (leaf 1079557465668652625655670014100) (leaf 133606032564323)))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 56695539)) (leaf 58186665)) (.fork (.fork (leaf 53205321) (leaf 141304224768237)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 1178595087991454503742496931932) (leaf 70926084087889)) (leaf 58383297)) (.fork (leaf 437334549187) (leaf 4522489))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 70926084087873)) (leaf 80814775779332)) (.fork (.fork (leaf 67626206978075) (leaf 4268551)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 4506097) (leaf 57990033)) (leaf 4391289)) (.fork (leaf 25840603750407) (leaf 478410187567)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 70927023743041)) (leaf 132505178546321)) (.fork (.fork (leaf 53795217) (leaf 85218258296859)) (leaf 1208304440598833875863278518376))) (.fork (.fork (.fork (leaf 4407775) (leaf 58219437)) (leaf 841863303177095435342177665044)) (.fork (leaf 88521223397517) (leaf 41743278143))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 126, 46] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [40, 48, 56, 64] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩,(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 124808731320451)) (leaf 135801968320663)) (.fork (.fork (leaf 4440533) (leaf 53332287234073)) (leaf 125909315919971))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 35736342749209)) (leaf 40134925950983)) (.fork (leaf 56187573) (leaf 141303956119745)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 4440541)) (leaf 123705863938193)) (.fork (.fork (leaf 444985893593) (leaf 119311441666201)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 62126769446957)) (leaf 99513654485013)) (.fork (leaf 53332287348809) (leaf 139104127590573))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 53689057392)) (leaf 4309361)) (.fork (.fork (leaf 123709085573265) (leaf 4465183)) (leaf 96218744414255))) (.fork (.fork (.fork (leaf 4260137) (leaf 438945358537)) (leaf 141303419347153)) (.fork (leaf 29138736029701) (leaf 18143619719177)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 708149458509379421723259224078)) (leaf 53332690001951)) (.fork (.fork (leaf 137997233119323) (leaf 47832447000599)) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 58384741) (leaf 40134926082057)) (leaf 56138415)) (.fork (leaf 4243835) (leaf 476665144109))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [83, 75, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 128, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 4243755)) (leaf 141302345244833)) (.fork (.fork (leaf 136901614280873) (leaf 117110136348821)) (leaf 106114751766697))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 802244385921482852506127581188)) (leaf 4407783)) (.fork (leaf 131403384741935) (leaf 4227341)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 58384687)) (leaf 4407703)) (.fork (.fork (leaf 4210971) (leaf 110512261243017)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 625)) (leaf 53332287299617)) (.fork (leaf 1188499817268455153417153937504) (leaf 13745036271623))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 34638307647519)) (leaf 1119166712108040132263515553860)) (.fork (.fork (leaf 4374801) (leaf 53762445)) (leaf 4243739))) (.fork (.fork (.fork (leaf 132506789224649) (leaf 127007486189767)) (leaf 663578176264681548157429039108)) (.fork (leaf 132503030833297) (leaf 55990941)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 441898509007)) (leaf 140204578857083)) (.fork (.fork (leaf 34636696870935) (leaf 4587999)) (leaf 475322802985))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 457335431929)) (leaf 911196409186092209084383756336)) (.fork (leaf 935920755438411884356153589818) (leaf 56335047))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 2, 98] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(endC h 22 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 6 [5, 8, 2, 14, 38, 70] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 53328528793617)) (leaf 106114751783085)) (.fork (.fork (leaf 53332690051161) (leaf 46173003905)) (leaf 65426915254343))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 136904835670185)) (leaf 4440557)) (.fork (leaf 53332690018391) (leaf 140200551833775)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 128107668971721)) (leaf 52229017165851)) (.fork (.fork (leaf 4391295) (leaf 54499815)) (leaf 8246941245443))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 673482905652448238364382052364)) (leaf 42336097181701)) (.fork (leaf 655) (leaf 58384657))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 4555249)) (leaf 4424169)) (.fork (.fork (leaf 1119166711812874212685653246020) (leaf 125909316690019)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 123709622460617)) (leaf 461765157637)) (.fork (leaf 4588027) (leaf 4456897)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 881482221023039860632889884708)) (leaf 123710025179351)) (.fork (.fork (leaf 95115071037453) (leaf 841863304062557166928214392852)) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 4571585) (leaf 4325653)) (leaf 4440493)) (.fork (leaf 593) (leaf 29140078338053))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [44, 35, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [104, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 108, 112] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 683387635040034771392100712452)) (leaf 101716973658265)) (.fork (.fork (leaf 57056031) (leaf 138005018534011)) (leaf 4260129))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 139105067032699)) (leaf 4587989)) (.fork (leaf 53330676293663) (leaf 1158778375661147563935220793428)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 127008962797667)) (leaf 4325759)) (.fork (.fork (leaf 469013799703) (leaf 18143619751945)) (leaf 51132458688525))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 4292989)) (leaf 85214231765019)) (.fork (leaf 141303956250817) (leaf 70925010083873))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 1208304440340565946931072008296)) (leaf 114912858284177)) (.fork (.fork (leaf 107211712913411) (leaf 119311441272983)) (leaf 1064700371882249584611865968782))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 1257824460501553204927940493436)) (leaf 1158785629363639204299945443412)) (.fork (leaf 439213826761) (leaf 140204578693311)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 101717107974297)) (leaf 128104447402121)) (.fork (.fork (leaf 57662313) (leaf 106115288703129)) (leaf 681))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 70927023808609)) (leaf 4571537)) (.fork (leaf 48856629288) (leaf 822053845287203942044074016780))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57729259986953) (leaf 134702322327605)) (leaf 437603017411)) (.fork (.fork (leaf 53017886822) (leaf 1208304440598833875863278780520)) (leaf 54680061))) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 131403384938543)) (leaf 136904298930377)) (.fork (leaf 1143928535577249675705230868558) (leaf 128107668906121)))) (.fork (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 53332555735117)) (leaf 68725718556749)) (.fork (.fork (leaf 100617059377319) (leaf 87421711769627)) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 53332287299657)) (leaf 56892171)) (.fork (leaf 132506789388457) (leaf 4456929))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 70925010329689)) (leaf 66526426767385)) (.fork (.fork (leaf 130303739125805) (leaf 120406926254107)) (leaf 136904835915977))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 67626072694811)) (leaf 123709622509769)) (.fork (leaf 137997098901619) (leaf 4587979)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 88521223397525)) (leaf 4522397)) (.fork (.fork (leaf 58384725) (leaf 4407779)) (leaf 106113677893785))) (.fork (.fork (.fork (leaf 139105067229307) (leaf 4563499)) (leaf 1143928535577245169356555534414)) (.fork (leaf 4506001) (leaf 132506789404873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 52, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(incC true 4 8 4 (by decide +kernel))⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 68] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 41 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325663) (leaf 58384719)) (leaf 4424149)) (.fork (.fork (leaf 44535523156041) (leaf 5021876)) (leaf 44535523156043))) (.fork (.fork (.fork (leaf 4227425) (leaf 53332690001999)) (leaf 35737953542169)) (.fork (leaf 4407767) (leaf 53401953)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 4391293)) (leaf 53778831)) (.fork (.fork (leaf 106115691372719) (leaf 1228113899115955198962762645616)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 4325659) (leaf 822053844696854088489839919116)) (leaf 926053502972486242928262037558)) (.fork (leaf 4473335) (leaf 51129237069837))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 4465183)) (leaf 69825364418591)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 57629541)) (leaf 54335955))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 1084509830141125496230477217846)) (leaf 436126442177)) (.fork (leaf 4456905) (leaf 35738221977645)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 99517816152117)) (leaf 124808194449539)) (.fork (.fork (leaf 99515801968661) (leaf 4243805)) (leaf 57731139051561))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 85221748859011)) (leaf 4210991)) (.fork (leaf 130) (leaf 4456911))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 3 (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 51, 43, 27, 123] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 131404458745903)) (leaf 69826572574767)) (.fork (.fork (leaf 4227361) (leaf 66528440164409)) (leaf 4506085))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 35738356146207)) (leaf 46843117578)) (.fork (leaf 693292364427837485998026178580) (leaf 54483429)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 53331750363153)) (leaf 46732801122309)) (.fork (.fork (leaf 457201197817) (leaf 105015105872015)) (leaf 950815326183454877938036244544))) (.fork (.fork (.fork (leaf 4571543) (leaf 445120127705)) (leaf 4391251)) (.fork (leaf 583) (leaf 51272843340))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 123709622395033)) (leaf 54303183)) (.fork (.fork (leaf 42334217707533) (leaf 137997098901595)) (leaf 472369652513))) (.fork (.fork (.fork (leaf 55450203) (leaf 14844950634499)) (leaf 445254361817)) (.fork (leaf 95117218521101) (leaf 4424081)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 451026428647)) (leaf 69823350956063)) (.fork (leaf 51132995575877) (leaf 56711925))) (.fork (.fork (.fork (leaf 4506083) (leaf 990414902064898750246649167888)) (leaf 69827243728959)) (.fork (leaf 121506572230797) (leaf 123708011454621))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 44, 28] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56, 48, 32, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 5 (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11542494ceb996622a420788fd0d920054673c3d90ae9328e6518c9f157a010c2fa833306860ac40d88747194d33a64ad86ff0b5e338462e8c5b18ae184c2548ce9193e2af46518c5d18b60ac40d88cdd0e8e0df465384bd06860f242fa84f1059e05246734ce98666010c20c82cf068605245cc8cbf884a32fc1174ce78ad208ba670c92d18b63382672c28f045d338e4968ce1934208ba66ecc9f157a2f0c5df82b103621d1c6524cdf968a337c5a18c01180a337434b4cdf980629ca66ecb050ec20a1c66dca570c1a2a6266ccc9d124a2d1c5a28071088e260429f8a73106a10bc4cd846499af2c641324cd58c9a184c2548b99008610641678343029231642b4822e99a727ac34382e4960b28845828aff1602260429f809309d12c1664e8925021620d40498981160a14fa668cc9f157a0ac40d887471955333e6638ccf0b3a295c30688d7195a2a641438093180a14fa667ccc711ae2d04666cc010d2d331e374823d199722ac1438a211992332c5808b05198d332e665830d0f9622ac1c3828714e6024c5f4853e9997042c2748925193a2bfc4c04cc996062c1c663cc9d1302331641a892499872da453d4cc1866610642544cbf8ad220f265ec25f105132ee496864d134220f465a4cb988ca14fa65bc19309e21ad42b48cb5884a314c1174cb3943e32ba658c6b1195f1f6423e4cad995a2cfc6018a72995b300434b4cab98fa3204654c49317761fb2653cbbd178232962498c7b0fd9328e5228ca1938e327e55e83a0993b1ce43144c9b8e9e171264cc1b70b89325e4e585c4992b0acc2e24c93891a1712648c5fb0b89323e20e85c4991b011c2e24c8b950e1712644c70d0b89321e13885c4990b171450781e89907171417a81e89903171426b81e898ff171448781e898fb17140f781e898f717141f281e898f31714252882098ef1714067882098eb171452d882098e71714376882098e31e9c3514c6f80d61a8a636caad0d4531ae118882098d32a444104c678e2a2082632c8a11041318e180882098c303ec4104c5f8efa208262ec82111f6134a62dc82105c6134a62cc8211026134a62bc82114ee134a62ac8210e0e134a629c821111e134a628c5c5041203ca627c5c507f203ca626c5c5003a03ca625c5c515c603ca624c821104e0f7a623c82109be0f7a622c82101f20f7a621c82112260f7a620ca330d4530fe1ab86a2987b21ec3514c3b8a521a8a61cc14d0d4530de4b686a2986b185c3514c33848a1a8a618c7990d4530be21b86a2985b01843514c2b88361a8a614c6a3008a0bc2613c6a3150a0bc2612c6a306ea0bc2611c6a30a960bc2610c6a302de0bc260fc6a304de0bc260ec6a30f720bc260dc3ff01e5306601080f2982f1dcc0794c15878e03ca609c8ef01e530460798a6f1215303e07983631215303607985391215302e079897d1215302607986211215301e07982531215301607984411215300e079806d121530060798aaf12152ffe079882b07bd2ff607984e107bd2fee07980fd07bd2fe6079891b07bd2fde46a86a297eb0f7c2cd80f297e70f7c0e480f297e30f7c4ef80f297df0f7c33b80f297db0f7c4ba800097d70f7c127800097d30f7c21d800097cf14440f44be5826a07a25f1c95303d12f862ff81e897bf08a40f44bdd884207a25edca8d03d12f6638881e897af0dec0f44bd5810207a25e9ca1303d12f4617d81e8979f20940f44bcd89ba07a25e5c1e915ea17125e4c1e90f0a17125e3c3d703d12f160f48a030b892f0e0f482e70b892f060f484c90b892efe0f48a7f0b892ef60f4836f0b892eee0f488950b892ee60f488ad09a52ede0f4856309a52ed60f4818d09a52ece0f4899d09a52ec623a82f0975f02841784bad8d860bc25d5c32105e12ea642582f0974f16d42694ba593f6134a5d1c69509a52e8617084d2973f134c29e8820973b134c31388209737096c2694b9989a60a844104b9783d2053c4854b9583d225bc4854b9383d218644854b9183d2091c4854b8f95aa0bc25c6c19b05e12e2e4d382f0971319541784b8785260bc25c2c47305e12e0e51582f097031af41784b7f863a0bc25bec84305e12dee178807f0d452de61788a110d452dde35382f096eb0bc417b86a296e70bc426c86a296e30bc407a86a296df0bc42e486a296db0bc40f886a296d70bc43c186a296d30bc407586a296cf12841784b658b56242a5b1c9f112152d86346890a96bf0b5c4854b5d896e242a5adc0df12152d66534890a96af1bec4854b558f3e242a5a9caa912152d46396890a969f0e4c4854b4d9216027c0794b4b921628b40794b498d82242a5a3c90b109203ca5a2c90b023603ca5a1c90b0bc603ca5a0c90b080e03ca59fc90b005a03ca59ec90b158e03ca59dc90b119203ca59cc90b0b1e03ca59bc90b0a76000259ac90b02ba0002599c90b12fe0002598c90b0c4a0002597c2f106fe1a8a596c18105e12cae4ca82f0965309fc1784b2788b60bc2592c0010112242a591c0011432242a590c0010d5a242a58fc001060a242a58ec56b00012c6e2368000963302640004b17944a000258ac6b700012c4e012800096231d240004b0f87460002586c8c300012c2e000894907bd2c26000889907bd2c1e000898b07bd2c16000863507bd2c0e000845107bd2c06000807d07bd2bfe0008a0b07bd) (ReplayFast.packedGroup 6 0x204274ac57710a13a4e3f688c10fcd3a465d98bb700093a3e0708e8d82c60f825ffcda917fd38267048cc69d170f6437e4e79978231fc64184930fda39e44ad4e89910e27d45cc8cb517823a242d78a7106fa31fc64184930fda256c46087950fce297c4a388dc996b083c3e8828f022632d2744cca70a161d942548b991976184c4ad4ca78b0e121c33288c1194d3a1e2858ca5890e19944608ca49cef368c3d24dcd9b9a0d0c63e895b0c2639dc2494e859002219a741c32d0ec13a060bd80830aee0afc27d8756989f321462783429cff15dc27d4e7d8eae395273dc2d514d539e66e386131cef1994254850b0ec939d63ca87d09ce712a43094e079c0e2802738cd75129d32e66a28cb89cdf100c18f4e6d82ca01dc4df4cb19b2e32c2735cdad025d39a65388ab099672f7c5f38cb188c61f2465881531965399e6d682229ccb2b94731c31519a3064c71cce39059e328e0218ca319a20cca730c65d027a13ec72fc7570fe1397624f83b9065a391e723865e9cb71d5c2218e598cba13ea72bce210df9338e67188f10099395615f80829943106465080be9ca727bc43b4e519ace0bb2727c5a90e6139365458d5b0e1d392e40a88909c93295c2ce8501137e391e03b891502ca20b42dd84c29c8b130c0b280769c87100c0ca4c4f98fe124c660c95b193e33043094e099c120a9a5ffcbff1892313c63b81f29c8335546ac8c2a9c7f044c4fa4e3d8fba03a43178ab69c7720f42d74e398292256a71bc403079538d634b8e2b122938ce08984249c6336ec2764e2f8d3638b653c82630e7e11fc6634e2b9b8a14043ee8ab70c5e03a450080ff0f8608cc301864109c620b41e985bb102a130c4488165089a01dc0d4865f14760cb401f8761093e295c0a2860d195a266c6648a7315320a1c6fe82fc9c5324ec4664e27975a181a712c5a903d5388e6f387769c430f644b44e1f8a4a051a70ecd4503c9386e14f8e19922a07ec41688fe9c27384c57f898109d2333c28087dd156e18bc0748a0101fe245270bcbc908a938564948b6f0621384e64e89250216333c28087dd156e18bc0748a0101fe2452708cdd714e5383e6a1820c9c1b1f7448a8ab701fe18bc50080e89be3366c6208af107de299c16a85f7001a37c2705cd2d1b220d4c3158d231021382655b862f01d22804703c0ff122937866f08afa9c0b37e44b44e039b7626943488a9e997335b44834cc9961232e46644e019a5a0c3c4238448995b1c7c217860d14ae1d846564dff92c232ba6fecbeb160937ee4f782009bf30f6457d4df7841a24ac53387af0af537d63bf8df3880612026f8c8f50b1230aa6f7c607195d37b64f783ea9bd716a42e74de9906632ba6f3c85f044d37963d7898314ce27bc49583eb041a35443494de38dfa37861ec80149bbf0fbc292800c9bbb2bec6edc3d915d1336e5f68beb14e62c24664853f08ca32b44cd87611bb21c7a59dca9914e52ce659c8b3b0d2e29cc3b08cda9bb3295c3064dd795320a1a663c1db1282072c6634dd598ae316c212822f1342044a6e9c4930686327c6e8c3330831373e6e387ec997f315c62d8cbe9b9b0ac419984190952184c4ad4dcb8a1619942494dc98466030c466893b0fae2ac453885af0c9a338427883c9097a110c32e84fb0eae1fc409e82fc9b8f2af43a34c9f993e06c2650cca10169371646b8cc69997259c6654dc38e7226e2657c2a3195d37060568a369b7f1b3c1954dbd90aa13f26ddc121127936e62f6821a9b6f104c01c4db595a61d726d9c3b711a536c62cc81c49b5f277433a4dad85861fd26d5c49d019536a652986e49b4f0d244384da58a3a05026d1c42900a9368654a87189b3f0e0c4524d9d8ab2060a6cdc9970c85366614187c69b2f11840474d95820e24826c9c5d3040936461fb80189b1f2b843b54d8d877e238a6c5c9eb0d0d362616988069b0f12c406c4d85839e32ca6c1c9e31965360633d8cb29aff0b2c6594d7d8ffa32ca6bdc7390c7935e639c82769aef1ce422b4d75996611ec3514d73996602a43514c41988232ca6b8c5e9196535be10b8cb29adb103c6594d6b806a32ca6b4cacf1965359e3ac8cb29acb0ecc6594d63919e32ca6b0c5951965357e0e08cb29abb0c1c6594d5b996620bc6584d59996613946584d579966040c6584d55996624746584d539966080c6584d5199660fcc6584d4f9966005c6584d4d99661da46584d4b99660ef46584d499966237c6584d4799661f943514d45996612143514d43942e32ca6a0c6a9196534fe1818cb29a7b1ce429883de9a771e446584d39886232c269bc05b196134d654d8cb09a671c846584d31871232c2697ccb100760bc25c7cb8f196134b6658875f05e134ae52a8cb09a531b9c6584d27869632c2692c8731961348e28f8cb09a43050c6584d1f92c632c268ec6091961346e11c8cb09a3310ac6584d1799661db46584d1599660f046584d1391ca32c2688ccb10b4e32ca687ccb10d1232ca686ccb1101232ca685ccb3096632c2684ccb101b632ca683ccb114ca32ca682ccb106b232ca681ccb10a5a32ca680ccb1154a32ca67fccb105920bc267eccb10fee0bc25b3cb67196133ee65882df196533e625f8cb099ef1c046584cf586ce32c2679c889196133c637185930bce1f5c14e893b02f623344b98499010533be43482fc99db)) (q (ReplayFast.packedGroup 6 0x76c65a8f490a16375474d85af0dfe110c32e84fb0eae1fc47a64cb59dba030c466893b0fae2ac47448cb517963b4c65589151866320c1be8a711b9216bc3208e991d3620b4400850b0b76219c65284c302ca01dc0ed865f065a2cec6e486411cba0514656899b1a6e34bc5d48a710b5e338467f8b9d185e30b45bc8f3f1e82333c4148501042626fc1e78d210a2a330c5a88b0700e233225a8cd21185a2de45a88cd700e2111c6e14cc3961a2c4447b83cd0ef22bac19a8a47091213142a0827319852d466178b79130a059c2a28b51066a291c24484c50f762234661cb77198604c412f4e89978a3a2265acedd0186233449d87d71562320c7698cb506fa29c465d85ae96772c245858b41199a2c14306828718062cea66fca470f762dda5a8c9850a8a0cd42448297111a097c0398b5b16a22d22713c6330a8932d676e80c3119a24ec3eb8ab1110e27d44ad8c8106863d242858add14be1e5465a4cc39066330c6578e2716ed3b7648a82330c8220b42dd84c302ca01dc32f81db065a30bc6168c3318622de46418bcb1dba337c414850b194e3d24652837d12b63bac77482330c8239740a28cad133633245398e09079e34845b38d2d1c262c143e182871e8a01443018a990e061b8c17e860d1e9e164c62d85e7014e1ccc1b289f519ca1e54400886704262eac0398541148e1eec7a3853f06aa2c1472e81451e8a1c0c64e892508ca20d4121898099bf24541198641105a16ec261816500ee197c641832d1c26337c3e1837d00a2180c37182fd0b26179c053873306ca37544fa4f599b2e19127abc88715613d563eb893a9ea72d9c1324f519a5a34840398f4f89d63332650cca1068538a606187d71c513d3666f8915065a197c03b8165098616ec4168641027a0bf27a5cda5188a311c1974f49977e2f0c6524f239b2a3c8a7a3cb1f16462dda7a2c0570abe0624664842f14e53d0e32684f10792039412a81a5064e00cc339895d10d21fc417e875719c213ec2d7865d0dfe110a7a0cdc91326384c0ed4f3f821613a4492898115fe327279ecdbf1162141c7904f3b973237366e68f399982373a79bcb83121205b467f851504ca0ad42764ca7994e32aa79ac7cd08893cce301827c99bb142c5c88b95177e2f0c66e8ca50dae0bbc05f8d3503d93916722865e9d3f24fc78b4ccd94ae1d846664cbf997e3a7c6704f31975610140874f2f9882366c47a4dd1978a33746e883429e5b08cc3204f2b9c26076a794c07b1a1a22f2654cc8318fe327e1588c9f1b8e32a2793c52507dd3c966f089069e4722a465c4f21899a354c5024f1f9b3634b45ae8b650c553c766ca88a906a63c5278bcd9b1a5a3c5a78dccd71e33298412e4e0b81a220a45bf893f1c153c5e4938d230c553c566a289071bc2334a71bce3709013c4e7838de319a537ee1f58dfb19a53c466c78b17067d37fe4198dfe9e1f264c4144f0d9dda05ea785c2b10dad3c26620869302be23d2783cc43188a0942782c35d15de317a781c1a914753c066cd8c4111ea105c2d94e5b87b22412677c37d1cca09540d28327006619cc4ae8cef0fe233a472d4cc198f632042498cc106853bfe2228efd8f9a0daa710ce2112093bee73d88b8997f317465f83429df3366c6208579013a0b6c2d98a9f1def387c0064dc58a02371434b4ea199ce2ba2751c1bd1d4532de5cc8cb699ab33547504e798c660bca642c95b190a184c73c84a89d132ef47444ef59ace39b62618e6d079d3bce3f8813c9de3100c0634e79990639e2777cd4112e61b2273cce7917762ef43f683431b8e313e20c82b1066539e673c8c4e9d3724b44d087d1045e31644ad83431d361e52776cd3915ed3396672820e9dcb161c7724ee997d63ba2775cbed1dd33ac47094ee78a16121c772c665118232a26eac95b18ba316c10787650952184c6ea4e33934238ca6eacdd506862b741178a5f1dc71e541474ee18a0609e276fc7d702393b7611989931c253b6e19a8009178d3b6649685ae9bd3181c6f44ed79b36279447a4ed5988631143d04eb580f23ad2769ccab0952184c4ad4ed19b560f8a767cb99196e0f2437f84bd0b5e0df473c8cba9d9b36ac57b4e99925a3a643e84ecb8b5207da764c55510513ad66168d450d22179475a805e9d8f33842d74e619cc20bf2762cdbd0fc53b0e32e885104f139ce739895a9d83245441685ba9d7f02fc2498c9f0dad3af632e84fb01862b343df4ebb8a161fb446084869957161c15883330eca10642858343090e19944608caa9d4313c4668864d084a31547504e9d9b9a193427883c90dfe12f42d7837d125a3a743e84e399b5e3a92748cdab1d2138be2e88e2e9c5b07847164e639cc6008a651cca30cfd331e1538cc6996f38e465b4e659cca0b72668ccd10d693ae671c85689d6f0d0c433841910013ad670282ec994b161c6524e939d26251a6eacb991ba932fe71c8b99197d392652f8add06853826119864109c60f4c40a8891089a15fc7048e49065a1f0c306860305fa37f46eb8cda9d67000c29287869d630bf4757c6030f853ab671586969d570f642fe4ea991723a9e29280029cab1d5c2978e549d4b36d43ad8bdb04313a8e4ab80669d430d0c4ad8e9f883239ca74ecc7f190a124c1a1895b0cca1e542858e9b95ba297a730c4431cc13a663ca895a9d2f233424c4cf199e2) (q (ReplayFast.packedGroup 6 0x3d847b28f2b0466264c3208dd50a1635cc6008b4b1bfa0a1c5f68beb1776124c48a8665105a161c2dd8a831412130c0b281db00ee3974715865f028a1a5c1968f450d5e336c7b18a990e06148c5fb8961195e20cc705820d1d5a2ce47074ead9a7e05ec408810d022a10427b2c7ed1b8e39043328bb109253d1e62e8dc71c8219942498bbd17563ada65ecf2b0f8601443718c071ebe0df44ad8c9f066632fc2d78a7115621f5c49d83b11b8232f46d88f610f7d32f665e8dc11e561f0c02886e30b26179c0538733180e3d7c1be836512b6327c19989f51baa142c2438c5b18ae33943ca8c5d1e8e3d9460c8c1718ba301c643863906ba05446e08cbd0f3625c46b58f2b0f86014437185930bce029c3998f5f06fa0d944ad8c9f066632fc478804d0b5e29c455887d71276233406182330c8212641d8829d13ea37542858c5b19ca1e5420f89b3180237f41438bed17d62eec5e08493068624543328419105a161c40085bb1412219c261816503b601dc72e8e2b0cbe051434b832d1e8a1abc66d8a990a461efc3318f630bd600dc3818daf017620447ad86c902f60e147564f478fda371c46086650f16124c5de8d2f0686106425488010c26219c5d58e171a6e109408989a1045d33b66248c4302f6350c6c0854e9ecb3cac3e180510dc6301c7af837d12b6327c1998cbf0b5e29c455887d712760ec43df8cbd1b823cac3e180510dc6164c2f380a70e66301c7af837d06ca256c64f8333197e23c402685af14e22ac43eb893b119a030c14e89f51baa142c2438c5d190e18e41ae841f0bb231246218f650fda371c46086650f16124c6978bb11e8e33b2720c4871892310c6e388c10cca1e2c2498d2f1c2e3d1e68b8d3902f6350c2a74f65846619046ea850b12b6316c67287951ae630045a58dfd050e31745f68beb17762f042498343122a199420c882d0b0e20042dd8a0910ce130c331816503b601dc72e8e2b0cbe051434b832d1e8a1abc66d8f630bd600dc54c8703017636442918bf71ec932f66e08f2b0f86014437185930bce029c3998c071ebe0df41b2895b193e0ccc65f88f1009a16bc5388ab10fae24ec46680c30466190424c83b1053a27d46ea86d70a163174643863906ba107c44185d91ae630045a58dfd050e2fb45f58cbd180e3174643863906ba15746d881871832306c60b8db11b823cac3e180510dc6164c2f380a70e66301c7af837d06ca256c64f8333197e23c402685af14e22ac43eb893b119a030c1198641076204744fa8dd50dae142c62e8c87131a299c3ef863906ba054420f83cb0442300479f8ccf1bfa0a1c6248c47188a310c5f68beb1b562584657883318661efc7a384930cca161c6e38a0915fa1fb448a882d0b76130c0b281db00ee140472e8e2b0cbe1f7434b832d156e28e43578cdb0c5e2a6407485231c8236bc2f58411090604346784e41913a354c6c08249017e3cbc2c4883f09e6386c7208a590ace218c0ac8ee0997b1efc7b08cbd1e561f0c02886e30b26179c0538733180e3d7c1be836513ea37542858dc70cca3d1c2494cbd8fda2eec24989150cca20b42c385bb1412130c0b281db00ee3974715865f028a1a5c1968f450d5e336c54c85231ec61c0c5fb8cbd1b2204347b24cbd9b82312462180370822369c6d78cbd1c9a05ea7b2c20d1a7e20427b1c837138600da7b0cf2b0f86014437185930bce029c3998c071ebe0df41b2895b193e0ccc65f88f1009a16bc5388ab10fae24ec46680c30466190414e89f51baa142c62e8c870c720d7420f85d91ae630045a58dfd1892310c5f68beb0de622bc295849302f619947268d430b0e371c6d78a090fda24540ed8e5d1c56051434b8f450d5e2b446c88837041a2fdc3814ead8bba020a65ecdc1188a310c65e85dd1262020c05f80a30c3932f66228c430bd6104424189c3021a020c1288703070a20427a3cf2b0f8601443718c071ebe0df44ad8c9f066632fc2d78a7115621f5c49d83b10f7e258465788331b82233406182331326164c2f380a70e660d9447889f51baa1b5c285848718022fb45f58bbb1a5e2ec43f689151b8e23043328a830f163d1c67688291a1a2dfc65e81db00e62d6c7564f5f98022efc2498f2b0f86014437185930bce029c3998bc3122a1fb47af8dc713ea19942858dd49ebf301c6028c03110e0d94558837d0fae2d0c0ed893b0d2e23340618e2a9ebb311c6228da50bdd3d6e6d58c49188605546c0889c99ab2fdc6038c05180635146c58cd509162afc47e877f15e20d7453388810c7217dc69e8c2b18ba322c6434cd59e4a13cc4198961195d32de2788cb719aa256a792cd951a8a362c79288fc9e8f3704697838f154602fc0268d310de6385a7a7cc3f1b1600544b48699062e017a774c6ab07a537365e28bc3177e3732775cd97133132ee5f88bf30c9d2d466c7829a998734b40918b7f04bd3d060ed85010b3a295c66586ef1021338621f84ec995b2dfc69688c7087e20e412f8efd9dfa119a716c0ff1c5932966df8d111a162aea74cce53040137266978bc90ea234c46764cab8faa35445184f4d97561d444ac85d69d37364402c4f498fba2adc31780e9140203fc3208993105a20a42dd8d211cd932d65cb8b91175a16dc2b24ed39532191a744c1ad175a0a3276ecedd0186233449d87d71562221c4fa8e891da6) (ReplayFast.packedGroup 6 0x3754285895b18b633943ca8c011e7e333c6fe828718ba2fb45f58dc70cca124c5de8343122a106441684a90b76184c261816503b601dc2808e5d1c56197c0a28697065a3d1466d8a990a463d1c7208dc1005637ba720cdd50a16371c33284931a5a39047b08bb10f7d39066ea850b1b8e19942498c5b18ae312462187bf176239045e984af02f633b472680bf1b5e10e46928581010608bc4328e329e8f31746e3866509262ef41a18419100234b46248c4310ce084c5d58f611e8e2f4c3df84af02f633b472680bf1b5e10e46928581149a020a71ac7ed17820d0c48a8419105a20042dd84c302ca076c03b85011cba38ac32f81450d2e0cb47a284ff19b62a642918e35122a3cac4c988291b82231c0dd8def10cd38d671a8d151e92348c6928811017e3d4469280bf116234947b280be9ea334fc52e835b10ce1b245c588a9089213ac3814e35998620cc4b08cae9b933cfc667850103b5382669a83190b013b5e6db8a2e9d3f35cc68a8e9f0e4e02fc6948d1f1a560f3c0fd8811186a0a7c76b4e9f9a2a1ffc6cd8d731e1a268c0ec4def817e37bc60b8c1912c232bc4198b7f1d3e20441ad8d711b0e1b226f7c7bf19da3d946f78a5d094e20443818b891d3e20cc4b08cae9bdf37bc6d7835b116620442a9892719ee23cc19f4def9b6a1cf42bd8a3d1b4e206413c87030a3213ac5c48b29136d3d96320882d0fba2adc31780e911fe34546908f491a4634646a28c39042a170c40881fb06b634fc52e8f21084e11e27b0cdb10212385c69c817a997b3cac3e180510dc6164c2f380a70e66301c7af837d06ca27d46ea850b1dca1e2c541895b193e0ccc65f85af14e22ac43eb893b119a030c119899311e21b5c62d8ce50f2a3174643863906ba0f2c6b98c0117da2fac0268cbd1ec236c460b8f651bde3824603895b1e561f0c02886e30b26179c05387331ebe0df41b289f51baa142c64f8333197e16bc5388ab10fae24ec46680c304663b943208dfd17da2fac6e48f45028a39740ed4dc99bde31746b98c07190e18e41ae83cb12b6316c79587c300a21b8c2c985e7014e1ccc7af837d06ca27d467287951baa142c64f86d7066632fc2d78a7115621f5c49d88cd018608cc4c988f1009a32f47b08c171eca306c1d88c0117da2fac5418a090f16372424986651b8e1fb45e083430832200443381db1c6a3cfc66785011b62030c11986411bfa0a1c5f68b3f14e6245454c86af1cba3d4429188371c1630ec3814f519b6200dc33187be9c1320a46968e091e5608cc4c9882912b6316c672879518ba2fb45f58bc10686245420c880110ce2e2c0ed8e2b0d2e13fc7004e098fda371c3328493177a0d0c48a84191002219c5d58b8b03b6385c7158d0d0d2e0c3c0394ee59dca121a6e4cd9b182e36c46b98bbb177a1fb41a18dc70832199440088671756372405f8d6b1e1a268c0ec4def98ba35cc6038c870c720d741e5895b18b63cac3e180510dc6164c2f380a70e663d7c1be836513ea33943ca8dd50a16327c36b8333197e16bc5388ab10fae24ec46680c30466264c478804d197a3d8460b8f65183636c4320848707b6300479f8ccf1bfa0a1c5f68beb1bde3cac06182331326190479f8ccf1bfa0a1c5f68beb0b0e371c5418a090fda245441685bb098605940ed80770a0239747158e090cbe051434b832d1e8a336c54c860d0a463d447054def8cca124c5dd87ed122a23044168a83141216ec261816503b601dc2808e5d1c56382432f81450d2e0cb47a28b3f1682336c54c860d0a463d446f78f0d1ace35a41e7881112d63c626f7c9151a5e36c4414830f1bde1c0c7568b7f106625846574ead8c8220b43ee8ab70c5e03a447f80731e92348c68c881103f60abc7914def861e2e24224893f16ca20cc7b18dee9ea32de461c8c3f187a0f3c3818f511051382e3578e0b1e1a35a46b58811017e043404d84109c171abc79580c30466264c3e18051093220a4696830f09fe112420880370f5a2e246d789af1b4e3d2438180830e3a3c4a786cd9b0d253d967b28f0d0bc22b147054f0d892619946e387ed139e0ea47054f65993e0ccc7b24e0b905202fc61e8d6b0d253d8679587c300a21b8c2c985e7014e1ccc6038f5f06fa0d944ad8c9f066632fc478804d13ea37542858c5b19ca1e5462e8f611eca3d8465e8f2b0f86014437185930bce029c3998c071ebe0df41b2895b193e0ccc65f88f1009a16bc5388ab10fae24ec46680c30466264c32083b1053a27d46ea86d70a163174643863906ba107c1e58d731bfa0a1c5f68beb0f7e382c7958233132619046ea850b090e35cc6008dfd050e2fb45f58dc71182199417784930de617845628915105202fc4168c3d1ad633b42dd86931b56130c06886ef02ca076c03b8e5d1c56197c0a28697065a3d1459f8b4119b61c0c54c85231022045467b8f0d00221e5c12e4e0b8fda2eec4e783a90926245405f88290cca20b46b58ced187a161c2dd86930a5628242618d9101a21bbc0b281db00ee397432f8145065a3d1466d87031532270c2918ea5022a20427b2cf651782163475b4f658fda371c3328493177a101475b4f619e561f0c02886e30b26179c0538733180e3d7c1be836512b6327c1998cbf11e201342d78a7115621f5c49d88cd01860ec414e89f51baa142c62e8c870c720d7420f85d90f7e)))) (q (q (ReplayFast.packedGroup 6 0xfec7ba502393123dd2810c9ab1691407e0cf8b48a03b24cc678501b82e6321a80cc377190d405e2a68c86a02b030409c50139232317a808c45d1ab9403e4a58c2aa01b237452f500b841e27d2804c8cd0185401e24f8144998f2adc66350038abe400a802c99b2007119464e50019b161bf425a8015094e16e27a7cdbb1e9d3c4e6d08f129d6b365475a4df1985e37c278dcd951e353d8e6da8f629d4736847514f499a6a3d226cbcd971a4608742d886449e6336ec7984f4d9b763d32777cd8f1ddd3bb66d58eec9b5b36b44a64fff9b5a17e27fecdab00093fee6dd8a9e9ff336ec3c94ff79b761c927facdbb08693fce6da80749fe336d41cb4fef9b4a0cba7f6cda50a053fae6d288589fd3362c4ff4fe79b161a627f2cd8b11f93f8e5bd897a9fc336dc3634fdf965e155a7eeccfb101d3f6e6db83249fb336bc3284fd79b5e065a7eacd9712bd3f4e6cb86049fa336fc2c04fcf9b56153a7e6cd7304193f2e6df881c9f9336ac44e4fc79b5605da7e2cdab06f13f0e6da873c9f8336d445d4fbf9b1e11e27decd8f01493eee6da857a9f7336b408b4fb79b4210f27dacda115553ece6d082509f6336840334faf9b1e1b227d6cda10c393eae6df8aba9f53365c1424fa79b2e06127d2cdc10d7d3e8e6df869e9f4336fc0774f9f9b22236a7cecdaf0d153e6e6da8ad09f33363c19f4f979b6a08627cacdb50bd53e4e6da84109f2336ac0f64f8f9b7e0e6a7c6cdbf0e813e2e6d284a29f1336ec0874f879b76175a7c2cdc112e13e0e6da875a9f0336d401b4f7f9b4e16f27becda10cb13dee6dd88389ef32e7447b4f779b1626da7bacb4d11cd3dce5e588629ee3369c4804f6f9b4a19e27b6cda50ff5351e6a380869ed736843d04f699b76017a7b3cd870b453b866c581de99e32f2c5614ced9a5a33b2786cc411e19330e6cd8cc299bb36ac66e4f539b2a3d4a76acda11da93c1e6d08f069e13366c7844cb39b2e32ca65ccd95197139366d58e4c9e4336fc7904cab9b1e32aa70bcd2f1c2d3ca66df8f289c1f36ac4868d110b8d38566dd8e149e4730dc7914e9d9d9e3a726eacdd5088d2ce66208d691e193ab66dd838a9ebf316c62b8f5f1b0e1b2278ccda514a2264410f86789e372d9c6938f1a9c1705ec4da893a9d8b21147624f658a4a19827a8c9fd08d13d266d589fd09ea2bda719cbc91aea089c2fe885f07b21ddc19c8f0d1846253a676cd9b00e60a943154f619b6e213a7adcd411eb53336664860d199a0cb40ed4ec598ba316c7624def9b2e21b2720cd970a353d1e61f8d8b08d60c5c34c4dc7987e2ba4620838f01a23c326edcddb12093ade5748e0987b21fca728c40d057d3c5e49f8b7f1e2d3396148831b193d3d162a9893b0f521f5a657cc03180a334c789877f1d3f34f42018880967736940934f3f861a3cfa781c815112211347814e2b8066375e1938ca9834a32de12a8e659cca03941e48cb7066632a42788dd70c9938be71789149cbb0f2425e4cdb8e6638d60538cbd8bce2c2e2c98cef8dc633127a1c17f1d5f3abc7a18dcd19dd375e6e6837c9d5f32147a14cc580a21f0c7954e139c261f0c3018bed05f9333e66781da9c27384c0ed4ca78eca329c2854beb97d63abc6624beb97d60bf2667cf3f0a02333a662ce1303b532766628c9c9d9f2ef45e28ece9dcb3b946eb8b0b16093b965848a731bab375477280f3135a0f7a772cee51216232c0794ee58002274c1ef4dd59baa3b94000866d07bd3b9648583ad01e5375607981a107bd3d7e6db835b10fe213a65fcdbf05d533266fe828717da2fac38f8a99133633245394c9f92b6327c1998cbf0b5e3cac3e180510dc6164c2f380a70e6637f41438c5d180e321c31c835d1ebe0df41b289f51baa142c36b8a7115621f5c14e893b119a030c24c82330c823b9465e8e35122a20b42dd84c302ca01dc32f81db065a336c54c8e5d0a4608cc3208915105a16ec261816500ee197c0ed832d18022fac5f68e2b0d2e2cec6e489bf0ffe0f740b683cb1ae63a7c6178dc1167e3c346b38d69079e20444b58a6104b93a7e1198641122a20b42dd84c302ca01dc6e489bf0ffe366c1e5877f1ae637f45f68beb1d3e2a8c61e8f0d13f2359c6b48811079e32bc7a28145093e0ee448a882d0b76130c0b280770cbe0cb40ed4caf8ffe361c65784f310061c0c5fb88fc995f20cc4b08cae9d3f37243ff8d9b079635cc74f8d6b0e4e3c344d181d89d3f0f2c1198641105a16ec261816500ee26fc3ee8ab70c5e03a447f8e9f12b6316c672879508ee107c1ed80bf1ca21ffc1e589b31b1e34fc6b48961195e20cc6178f2f053e10040fd8e0908ee0f6c62d8c571a8a365465c85c3152e3b5a704c3cf13c22df47a987eb1b0e020c43f86c89ca320447288c5d1892310c7048d35063216043a080bd176a3ada704c17b021239346a1854f1b5e10e468b85810fd6020a728c3cf1a8a30d46c38e5118b6315c6248c431b6e28bc704817b021210e47264e35997a3cac3e180510dc6164c2f380a70e66301c7af837d06ca27d46ea850b1dca1e2c1ee8a8304da1edc4ad8c9f066632fc2d78a7115621f5c49d88cd018608cc4c9864109320ec408e829d00de1b5c62d8ce50f2a3174643863906ba078c225841f07b626cc6008f3f199e37f41438bed17d620a46968e351e5608cc4c988290c82) (q (ReplayFast.packedGroup 6 0x35cc6b78d451a7e2d447d78a4f06e24434451904aa2d32f0c5df91679e163afc8b2cc7b1b9d458e27c884719423a128b0ceaf1d8239145a18dd91e7f3004741515f8dde30046658ee9168a2d0c601915f1c8a3b0475780d11e06456479f515f96863a0a5f4cf3f17d21c0c38f818897d32fa4582515d9dd23c0a8adc6411d8145668699050a2af359c87251559802434c8288d3f16a23ebc8a9ca4f221945460c78b75133d453e6b38c2d055e0a7c8728ddd1e5d45365a18ccca2972d1c5a28dd51b8709746e1514997862efc2c38e86a28f451c5a18c011d05451e5a28dd9228b30146018e111609450e61a8e6d199d37de5a58d731bed400e038853f130229cc38182c710ea1e348014de59b3631046f24dc380e2370a675cc371b1e33aa78acc371b2a3c52802c0710a7e2604539842f20094506038853f13021c0c02b90029e3b30dc6b68f1ca27f34b46cd84150c553be66dd8c331df1380e6378c331c053de667f87cd001e3de289ecb1f0f9a014c7ef513b99fe18cc5758f789ce32f240b18a491ce13f8e29283611fc544e663c85cb13d203527e6cb4b0b960c4c7e6513798f2100c25680d4a26b340436e80630e5144ce67f863b0ef23de25b4cb690c76205c53d51319792217c2868e70a25f217c29b8fe2a25b31e442f880501a944ae5a5885f12563f32894ccff03f23de2893ccff079a3de2892ccff03ce3de2891cd0104961ca27eecb3113ee3f72890cb1f0e2e3f7a88fcbc9067239c288ecbc9016e39c288dcbc90db639c288cc8851fc5445e63c868301a944565a5883b1f99444e5a581111f9944465a584ef1f993cf624a88b31e7932d63f08b2b1969443e5fd8d8d068944365fd8d8d0275442e63a8dbd0559442663a8dbd035d441e6228d9f13a1335e5b38d9519ad38065c58d9b1c0131366d98c4d019944166ce89169cef2e5c73b5103976a36f43b15101972236c447050ff972236c42d250fd976a36f42cf50fb9b3202ba87ccd2d1b361eb287bcd2d1b3601ca87acd2d1b361122879cd2d1b36097a878cd2d1b3618aa877cd9b188216ca876cd9b188227e2875cd9904b143a66d98c4d0589439e6c48bf10af943966a28d95120d38766ca8e1ca1c735146ca8a06a1c336546a282ec98a336546a285c2989736c462581869b47311c6d18c5105b136a66d48b371501437e038853f13021c7c8024d7b9b3a310c6bd4d779b3a310c6bb4d799b3a310c6bc4c9d9302288464e4d47973a149431f8d46a1bb2e7442f87c11a8d436e5ce817d1a8d3d0e48a81fb1e861aac3c04e2d922a38b40fd4ee9922a3d0c7744e4b879e392c226857e998f0f3c66380e90c5d3a0e0ed8e830d2d37166e281da9e073c0c0ed50d983b60cb41dc50d783b614042ce4c4f989e0d0a668c425009a20f44784e5d884a0df46688e5ca1ab10940268cd10ee938ee71d84249c7f38fc2124e3586fa154c71a8a7100dd398e1be804d1cc612f2717c37d09e23972734ce6906f9336e66d836506f93a560bd8279196e3a52779c17b04f22c2c4da811c997b32f414e817a9cff05ec65b8e7e995332a436582789dbf09e476f8b0a9baf0bf43df8dd7081a3bca715c2fd010638ac4eb813c9e670bf44148f331c5d397e17e8e5f0279434e01f86969d273a4c2494f0b9e1602fa732ce650c46154a868c7a90aa539463df80831bae3942662c7bf010633145668498a19f1efc56680c299df33bc1d887be9d2f020c74b8cc49dc7256c771822e9947256c4338ca30c2539d673a895aa19b26841174eb99d7208ba865c04d09e21dd2764c04d125a23c2757ceaf1d9143263e68458a18f1f3408050c58f9a119a861c7cd00b943063e68892a17f18cc13450bd8c662a8285dc6330d3942e63198084a16f18cc15c4c8782c6226c6434c5f82c6173462f50b582c61bd2859c16315f142c60b189b0a15f14943708138a15b14940ff8c5e985714940968c2a9a7b14944058d3ca157149432d50a98a4a2bca853c52511d14296292804aa14714941c650a18a4a1ec26aec3d90116357284fc3d901ba34f284ec3d9073d426e1ec8298a1330f6415e4b7781ce05d45bb4b4981ce22d45a4509781ce29d284ac0e70e11424e0738256978f28d44888bc69c2f28d42a88e16a12328d42b8508f946a0a2a846ca3502d1422e51a8704a11328d41b650878b960a046ae50858b96074c69e50838b9606fa840c5cb13b133c6201802919e141fe2018639190d41f62018517027141ee20181c6a0f3100c3a950778806125a83ac40315693dce36e833d1ee52e6e36e888b173541ce36e83c51ee941c636e8297169141be36e8040a0db1b741dd506b8dba25e2834c6dd1035419e36e855aa0cb1b742ef50638c760f9c5e34d138c76006c68950618c76195c5a4505f8c7609d470b505d8c762b7a82dc63b1045416631d82e8a0af18ec39150558c76056a829c811058e0d3a828c811093e148a665c81114ae332a769ca730e0610bc0c44f3f94e61c0c7698f3ea09f217c4c68c86a09b217c0098c5ea097217c50d8d5ca093217c2fb8c2aa08f217c37c8d3ca08b217c453504390be136a820c85f0e2540fe15b8f72a07b123c7b9503b913e385a81cc98f1c2d40de0bc8e16a06b1ef470b50338f16385a818c0f7178d40be2608b9aa05b081c689502b86e6344a814c54916ed409e00f8f74a04b) (ReplayFast.packedGroup 6 0x30965a08b3f17da3ee459391378f2e40127dccb81027e3dda8cbd1fb18b6315c8cb4e6f883e39bc09990b31d56143c6b98bed1ad63ee41988945193e194c88f8c25226d3ee66b58fb9197e32548ffc653193d3b268fd8c5b219a3b228fecb8709223e1a8fdcf2b1eae336c7aa918a9f9f31246218d851f9d34166918d93055e386410e85b11f4e34147cc5137a10e340489b51f9a2562bc47f24ee381a60972805d00b18b63b8a8fbce591212402473e8ec3026e077470a912500d234dc79d51f5855e31428f9cf431c8a451a7dccc49188a3ee28f8cc0b1812411a8f7cc531c7547b68ae8b451686451460090d2a3d73b3c660864ca3d3373432651e7970e2e2c8e18e6ca3cb01c46ea9084a3c71bcc2f09032a3a73e8c6c08e7f23a6333a8f0ce6d199d47667d191791b023c3c73f8e5ea397001c7658ccf1cda470c6b5917898c33684630835112d238946678e5b1e421e7473f8e5f0c823b048e58e6c98c33fdc3d9881923ba3184613878698c33ba472590d9200e3c84630814b05a2375464e914116123b4a8eecd6f138a47541ed8e2520f241f400391dca22735bc62851df9c5e19348e88e5d16f639cc65381dd1d9e47348eb8d37224a04dc6518c4f1776373c75c8a6d10ca32842f986df1b6e473c6148c2319d2477c6d886f31cc60c6c5818ee91b0e1bc406991131c9643646308f210f0e001c70f8ff710322fa48288d3f23b1477e5958e2f23a239740ee864d1ce6329c2688b7b239a3b3c8ef8b2b1c5e474472e81dd0c9a39cc65384d116f634dc892832308d1477e6e98c6f08d21f8465151dd9e7a441a8e5cd6f23a936ae82891d994ba3f32630c35b0f3a332c73f90d723a7397c8ad8e6ca22735bc8708e251bf20d440038ff71e423e8c4de8d5b2225475e7398ca712122dec6e98f3b18de37fc6518b830fc204dc67051cf9c5e19347398ca705de473476789fd239e374c2578d3923b63b3c71791cd0c9a39cc4fe91cf1ba612bc65382ef23ae38bc8e68ecf0c9a39cc62789fd239e374c5dd8dcf16f612bc6538d392066474c75c85f31b8231846748daf1e42309c3c351d79dda33dc8eb8d531c5e4734767864d1ce6313c4fe91cf1ba62eec6e78b7b095e329c69c903323a6474475c85f31cba468c09b8ca314da1b7c6e08c611846368477491d9001a1e1c8bc8f211b563abc2f08e6306b63cf48a290d91c9627148ea83db1bf241e483e91cb0f66441a6d5c9fd16f63b3c71791cd0c9a39cc8e78dd3095e329c69c903323a631846278bbb1b9e3ae42f98dc123b21e1c790871b23ae356c6d584d118523b0472290d9200e45141ad8e631896120c2348b29180a300c8888b0506a63b4a8edcb3716623ff28eccce9184d45e62bc90ee984f30146018d3ca3af38bc8e68ecf0c9a39cc62789fd239e374c5dd8dcf16f612bc6538d392066474c8e88eb90be639748d18137194629b436f8dc118c20bbc7748ce923ae36bc7078eed166e33dc6138d6f1ae2392c86c9144984f3e8c3c3800703c6428c61351d79c5e4734767864d1ce6313c4fe91cf1ba62eec6e78b7b095e329c69c903323a6474475c85f31cba468c09b8ca314da37fc36f8dc118c213445418c231dd2475c6b78d711ad6392c79090d90f0e401c70f8ff71b4e11a458f8b291656333c73691c30bc2398c40c9141160e2fa46ec90511e2e45e28ebce2f0c9a2dec7398ca713fa474472e91a3026e328c76791cd239e374c2578d392066474c6e08c4f1776373c63082ef19d23e843c3800703c6428c7828a6d184e1b147765145a0a245128eac9c518a1309e6138c25184633ec682908717fa44e474f87370e8a32ea8e8cc531d71474e7678e2f239a193473991cf1ba6474c6508c6d23a1474e7678b7b1c5e39743268eb91a7639cc62c8ca71942219489251d18ea2328a630ce2f0c9a39cc6538b7b1b6e31848d18e5ca39f38bc3268e73194e2dec6388c6f1cba328c09b91a2a39b316475c51cb92d238bc3268e73194e3b3c6118b7b1a2e31cc6478c632036446472e81dd224a36dc4328ff7108232828e4cd151ad2358c8e18f4316fe471e20a90f2a38b3fdc65151c39d5e3b028e0cc231ada22a46148cd31e2a0abc8c351bf9f42388475651bd9a6a3e328ddcc330d223da28dcc8c704263ce28dbce971eaa301c7344e8198023712585cb0b0bce1f5c14e811d02f609e4498852b106217aa65bccb703fa1dec74051b5a1ca3aa45a851b39c9239d28c7cd39231d46c67058e96a35f1abc7c951ad9d523eba8d5cbad205146a65818b0721bd336e6038cdaa34f256489251a595062ec437985612066343487b51a39a7644928d0cf551dbe33bc10f8e96a33f33c48cec44b1f81466e0598fe8a33310148194ee78b0e3b9a8cbcb99232b433471f51939b962f046e751919d72432a8c7cffd1dda132c6d4518d9c0e38f28c5d0091c8d46265418587212e372c785802b1a6240ea8c3c01519ce1dfc83b91859a7e3004749cb5122a645d2806ce75229345245e28bc3177e40347248c7d19023a4a8c1cb4322f546068288c0121a545fe5cb8b9122a2433a8becb9117263e5c3c78f94a2f7332c8bccc011d0545de5a18c011b89391e1198eb10c82391c8a651759a7e3eba8b9ce85189e45968b28dd2a2e31904723516fa2ba2d0c8698ccb20a23a0c664916d9c8a397c8ad516b9802))) (q (ReplayFast.packedGroup 6 0x2cfc5a0923916522c9c6f49005127e04fc91d90f4a47b48f462e8e73189e329c54187b7171248fc5948f77248233345b190f50bc20ea479c523da41a39a47aa9009046619047608e45199a490c5948ceea45b3b1c8cb8ec9245a2ca4925923d1bfd48b66c78c071bd2491c91e524f9e1e470c8b082331c8a40246668f551cd23b1c7398ca70f6e493c916813f1bfd48b67bb8b29219d48a69028c0719d2110c72c8c01243a37fc914922b200e436472291c324422a0c90f51639cf63eb2919cc071b9a3b04320823320123d54734920d245e2f8c5418ee91e06300466490f71a4641448699231246549867958cc9229a4364666905124c2453467484431cb236bc7958115144e026c8b1925f236e39f476382331ce63c3c6538d2316fe48bc5418a091bd248b487c516396822cfc8fd900b1e56372462e8c491886458c7958e73194e2a0c9318e73194e2a0c0b68b41167e33a42218e591b9231146248c43201239f47aa8e0b1cd239344a88e7b24aa148438e8fad1b6e3c6c73691c31e2e48ca92ad0091ce6329c4848e59188a310c7838fb7098e113c6db8dff24aa433a931c2331e1e3c5c6ff51639d8e465c7349201236e39247aa8e4d201225441198e7b0c823c3c7608d2324ae49646db8f1b1cda24dc2f28f0b22c6161c54190f6a4c33b249068e731cd2329c7aa8a83201208cc7878f171bfd49767648e73194e2a0c8fd8c5b18ae2e2c67690f704263cec75c8cd0a4bf33a42218f2b18ba3124621925f1d8e39cc92d8ca124ba49641af8de71c9a382c80482331e1e2dfc6ff525fa29a3cac7348f55201208cc7878b7f1bfd49766e489370816479c651525b98b6315c9085259988a310c7db85211f59495e0b68e27248a223487b525599463b0c929cbad24a31e8c718524f970237fa926c6f10c2a4012925cb891c8a2f8c3db8f77162a39149258e4517c613446038ce9088639648048f551cd23364588917ea49708cc3208ec0a4933a3c87052479c8a33a42218e591e56491c7aa8e69219e391a923d009046619047604be3a3f6402c8a49220a47b31748fd900b1c922e248a68ccd167e2d0491e813f127e491487a816106d6150444690651e6a42f47dc8b7516d62c9c12e8b190c2a2c5c108907317c608dc19b8edb20be34e46988fd8a48b161c2f083a91d0d490e7398ca70f6e3ee46ff524198ba39cc6278ca7150637345c48e451d82190411990091eaa39a491790f5234a33046e781231bfd48fe7398ca719d2110c72c8cc91bb237a491e8e831c8a3b0432090cf046548f654187b717122fb459f8b411f7224fc09f8b2721ea401491dc86f162e408a91cce73194e1edc7dc8dfea46f374c65087d31afa085489892358b823e82916d22f1d8e316c62b84ff16ca3e04379922ca46748bc7638a09150637a462d8c5721ea13fc5b28f810de63cec75c8e3aa45f3b1c62d8c57245d48c69108a8316fe301c62d8c57127e3b0487a8641046640247aa8e691d8e4834917c5e1075248b679d8eb91c7548ae9148dff1802301c67484431cb248747958dfd244a3c3c8e182331c8a40246668f55184a39a43db8ec7194e39ca914cc01180e33a42218e59243a489c664905120a643646fe8e45244a470a913cad91dd23c0a90fcc011e2e434c7748f02a44b332491290d91c8a48843db92230c823b02912d00720a237fc60392251a4637fc5bf8c0719d2110c72c87b715063094878921b139a19047bb921f046548966538e731d8e39a47aa90090466190490d8f171dfe3092911cdff180e33a42218e59180208cc8678ee916523c0c7dc90d2a443301c6538e731d823b1c3208e299cd238a4119521f9652433a90ed1fb201633245a1915d22c245bc8a490d30f6e401c6fe8b89243a2c9c3cb8cd8a43b3ddc43c8b1519b1486e6008cc91bb23a0c7608e44a4332d0459f8bed0de218548024dfd97da37f48a0ced316062c1c5849140a42b2fb46fe90d9199a401c59f8b411da621e43cb9004a40f43647608e44a40b304c60b8c0717da37f43ff86ef01a248146e68e73194e1edc9039215241a39a47aa9009046619047608e4521b233348038b3f1da630946ff5217973239be75c8cd0a42b39cc65387b70eca37346038ce91b5e31745f68c49188637f408a8ac10136484c65092151c9a360473790d11eaa402411986411d82391486c8ccd200e2cfc7698c251bfd48567398115194e1edc6038ce908862fb46fe8e0b201208cc3208ec11c8a43646669007167e3b4c6128dfea427301c62d8c491886315c5cc8bbd17823ae48b38e3b240238d464acc951c99481e664905121b23914760864104663ba47818c0121a62b648298c0719d2110c90352119732483e75c8e3aa41b316c8c852079bfa2fb459f8ed31cb2481c59490cea4170c243d18f8aa41339ec6c38f06a40f39cc65387b71f7237fa902cc0719d2110c72c8c0119923b1c7649197240a31748fd900b1c92301c67484431cb230046d78f2b1892310c72692071c8e45bc8048ac101363d548b48c9521a1481e6d78c43189239346038cc91cd23d5480482330c823b0472290d9199a401c8288ac1013638d464a8dfd167e2fb47698c5d23f6402c7248f0b0b0e1edc6128dfea40b480408a916f20a239a486c8f551c8a480e8048f2d1d81480667484431e5632f4705918ba31639a264acd811cdd) (q (ReplayFast.packedGroup 6 0x210416d8cb91d4e407294ccec71ce6329c5418a5d1b563914760864104664a6465e8ec7190a33a42218e591ce6329c5418c5d24b6313c5c4921319424a4c8674cbd9bfa32f46ff52999d8e39cc6538a8325022b6494c900720a6487c6ff52999b3648aa949cda720123d546da8c8519d2110c72c8c45188606b41558129194639f4761840b0a5e3eb407088831ca637cc949527b9eaa3b1c7398ca7150609b46428ce90886317492d8c4f25022b64297856f087232848688e0b1a4a484c5c48dfd200e414c8698ff391e633dc7cc52139a4a33b487b8dcf0056330265ed28115b2401c90f9052a47f2cfc5a0927c9b57436494a8daa9c5339a4933cec124b33d5492c8640a2df1bfc2218e5920123d549418ec91386433a92cd009046536ae8038dfca44f394c7fd525f988a310c6c38fb2a52f39f41194ebd81663b82902d20523f63cac62d8c57180e305c75e8bc51732465c92d8eb91cd239cc7aa8ca720122a0c11986411d82391486c9007252e129c1a980d119a23c3c4d781c324be46da75ecc071e56332475e8ec7244e3af47638c5d23f6402c7248c171802301c9028dab094e0d4c76489af0386496467484431cb247ec805914922de2a0c691926721ed496673491b71eaa4024119864124b23b047225227a44e4a5c0688f0f22c238a264acd2320a149660e190090466190492c8ca715063b04722925ea4b336bc8fd900b1992312462190d924be414454181150136161c9008f0b1c9a254473d8cef24b2198c2058e849d7b301c67484431cb2305c9028daf1e56332462e8c49188637347398ebd1ce6329c5418c01180e48146648dab094e0d4c64a82330c823b0472290d9199a414478b8dfe9d7b489c94b84a706a6034478791c30466391480490d91eaa4144734920d135e045404d8e7d1d7a382c65086631c9a328c91f8950992b37348048f551cd248340e18e73194e2a0c9408cc9192a329c5418d2321ee2dfc6ff4c95a0a2434c9278dfea4bf366c6d78cc921b2414469181150136497c87b5227a00e43647228daf18ba301c6008c171826489c77491c31e061ffc37790d320a62d0c7608641046640247aa8e691d8e496c9068e73022a2b0404d8c9519414a5e9028dab252e37f2901d19724b64a0c7aa9202a52f36bc8fd8f2b1992316c62b8c1718264a5c6e68e73197a1d945cc925b1d724a0c7aa9009046619047878ec10ffe1bbc7228cd121b2414408a8ac10136484a65ecc13182e301c7958cc9197a39cc6e68c0719d2110c72c90091eaa39a486790091eaa301c67484431cb2305c6d38daf199231746248c430556270c0948e7d241a3b0c52e87ff2412470c4a8862d1c8a393486c8e0b20a20c644628ca11fe6434265ec2330c823c3c76087ff0dde391486c9051197a49ec7398daf18ba0454560809b19423254677527ba41a4a0c7aa8ceea52f301c7958ec7252e3b1c6038ce9088633248048f551cd245843ff8ec913863af294bc2331c8e3c3c73487ff1eaa3b244e18cee992b301c67484431892310c7aa8e0b192a434265ece731b9a369c6d78c5d188a312462181ad0556270c651920d250646dc90489510f0e393465e8319118a328471a8d6b071e102c7d68f211f420d7c4a28d7d209d36ae6d59281200e30048698b4321b2391494b92311bfd3ad654b8eb4a52f4a0480390d91c8a2f8c5418ad914ba414c90f8dfe9b5737f49028da71b5e3cac6648c451886301c60b8c13182a36ac6038ce9088639646008dfd240a369c6d790091eaa361c4268e7d1e0e03844418e531be6433c0d689c302523b0c9498ec91d8e2974734928b22dd36ae1198e470c8236ac9028ec71ce63b046538e451506333494a8a5d252e48326d5ce691eaa36ac6e48ec11c8a333494a8cef035a0aac65191b71b0e4a147368d6d187249ea6d5cec11c8a43646668b3f1682361c42691b71f6612e467789c31d924a246d54ff399ca10b47f952979386070c9278de8a52b33345a08b3f21b233249449050a52731146239283194648343488e031fde4a464b28c9ea51f46e487b528d9ab63e82945cb47168a4a2643c92878f2e0972942cb41167e2fb4121835520094a0e6e68c851cd14a067748f02a4ff39a47aa527d8c2a1bc412e527b8bca49ca89bc879226d49e63488feca4ef1634202893522cd49d649a8f86a4e7311462192491f6d49c63d18f88a4df47ec8058ca7229239cc7608ec70c8208cc8048f551cd231fc6418ee6a4db2eb4718526b895e49a669c9032a4cf2dfc6ff52658a1e3f2292acbb12065498e4b58a6104b9490687b8b851d8239b291fce7b0816496291dcc8318fe48f66279163a2c6374a916cebf1e16458e5dd8dce9e372df478d524f96fe24fc87a52299b9e372a902d1fb201631746038c01182e481491484a706a6498472291c317c628249278e4524662dfc6ff524f9d8e465c7648e49249e33a42218e591b5e47ec8058c5d188a312462190091eaa39a45c98b911ba245bc7c08115144e026c42392011cfa45a47428e4d098e102c8b18950a49f08cc3208ec0a45348146038ce9088639647958cc9245229749278ee91e06300486c8e452386434c5a192311bfd493e8038dfd249e363c9168c01180e373491e8e73194e2a0c6e68b89180e47ec5f68c5b18ae2e6475c8e3b19a239a47aa9009046619047608e45199a) (ReplayFast.packedGroup 6 0x37047638c8519d2110c62e925b1ce6313c379852b1982374c7058dcf1b0a3f3c2c68133194631bc738521586a6499a65ecf9b1f061abc65e5227a44e2702933d267242a3a3c6fe87ff0dde4a7c77f8e4522de08cc3208ec0a53f499c3778c07242a3a3c6fe9205253e48747228be314124aac7348b269dff3a3c66490d9199a414459f8b41226d2c9e7aa900904661904760521d9d1e332486c8ccd20a22cfc5a09136a4cf300490a8e8f1bfa4a046648c0724ce487490a8b271d1e37f452e8eff1d8219048b782329dff39149568f5519dd499e94a8e452546434c90d90510c8208cc8048f55251639a294accc921b233348288b3f168244da90ecc01242a458437f84431cb2301c90e8c07164e48549028a5d252a2f8c9588a091d9245f47349266a43b48747348f55201208cc320921b254639146d552959c8a4ab47aa8cee964f300490a8e8f1bfa2c9c15581ad1386369c94a92b11d924a046648c0714ba4a8c869921b20a2190411990091eaa4a2c73452959d1e39148a691b71c8a33346e4929514ba361c9428ec91cda3bfc65152a3980e4a8a77fcd6d18724ad2593cb27201208cc3208ec1242a3a3c6fe8eff1992391486c8ccd0dde2cfc5a0913720a12c9e90a8e8f1bfa3bfc94f920523f6402c62e8f5525064ab48cb8e451c9249bc50492ab180e39a2955cb9317223e5a94fce8f253e4a0c3ff8ec8a53f3d5480482330c8233247608e4521b233343778b3f16824a7a77fd2151d1e37f4594920522c23bfc95591fb2016317494191971c924ab4722926f141245f46038e68a5573d5480482330c824aac7aa9009046619047608e4524723332955d197255e3b047224effa42a3a3c6fe8b29242a3bfc72292b11d924aac90a86ff0886396452e921d180e39a2955cf55201208cc3208ec09dff48547478ccd1dfe490c6fe4eff9d92297491552af98ba47ec8058e491652333495792451bfe3ee477f924ea55f2ca43db8fb91bfd4ab68a68c071cd145867958cc91e1e458411990091eaa301c73452b1a50649647604e8fa502401c86c8c071802391486992a3968638a294ccf43185e0e3c10a90ef1bba47d290acc01242a483494c8ec7190a33a422192a31d1e270c9588e4521b233348038cc9167e2d0495686ef255e08cc3208ec11c8a436489b90509d1f4a647638c8519d2110c72c928115b237f480390d921a6391476091c30c821bbc1199053219e3b1c6fe900721b23914760864104662d0459f8da7190a33a42218e591dd2311462186630906328c73e8c3d1b0e498c7258d670bca3a3a951d215241a4a647638c8519d2110c72c8e73194e1edc902928115b24a8c80390d921a6391459f8b411d82470c32086ef0466414c955923f1cfa2c9c7228ec10c8208cc8048b2925424a92593cde91f722c9c94352ab9d8e391476086410466321467484431cb2433c763925b1c8a3b04320823320122d0459f8c8519d2110c72c8e73194e0f74504826d1dd231749548e7d2542361c9318e4b186a359c9398db70bca24dc6518ca11a5624d47cd92ab1fa14a8e94c8ec71ce6329c3db8dfd254637f490a920d25323b1c6428ce9088639647398ca70f6e496c90292811992317459492b71c8a3b048e186410dde08cc8048f911d8e37f47398ca70f6e2ca47dc8dfe9f23434c82882d11cfa4a947c892a7170237fa95bcccd1ce6329c3db8b291f7237fa951cde92546321467484431cb23cac3778f0f219e08ca951cc251c8a3b1c6428ce9088639647608641219e08ca959d2b31d8e321467484431cb2496c7228ec10c8208cc7398ca705a239f459490090f6e31749538f9125454ad62f29249a4923b52959cb811bfd4ac6760864104664abe72c90cea55b39647958f0f219e08ca747d0e11d1e3daa75bceb71fa54aae5b08d119a223e62950cf551d8e39cc6538a0918ba496c6278c8519d24a8293acec71ce6329c484925b18ba49d2954cb41167e4a0456c8bed0296034c80152759b6e179449b9274984b332486c8ccd184a414293acca124ea328a953cf77164244da7c8cca705de09b45998b3716623e646868d2b1942186c705852b1f214a969518b811bfd4a8e7638e73194e09b43db925b1dd231747bb8d870f2e21e44018b2104ba392c5998b31186a359c9398f99126e34ac65052a1a5421abc2738dcf21a2330439586f319422b147c152a19d8e39cc6538a09190a33a42218c5d24b6313c7cb8f9b0de614ac6608e0b1b9e186c4e78ca0a53f414489bcbed226d4a76299838f1d59485694c8cc914ba1ffc8e18e4521b24854828529b842a47d2949c4390ade487e2978e0b21a2328467b88f31a563e6294ccc01253140762978ca0a5334a64906922f1d8e39cc6538a83240a4a0480e921f1b4e48bc7638e73194e2a0c92d8ee918ba313c5c489c30e86484c87b90f51bd2328c6508d151a3234849278123186633346e78e451c96210416d8f43042a4a4a90fcdfd200e434c9278dfea5273fdc70291f4a03b48349178ec71ce6329c5048c5d24b6313c6e692811f063e6c80e8dfd200e43648698e4524621abc6f48cbd9b9e1bcc660501d9b6648bc7638e73194e2424541925b1dd23174627928119922e2490990f721ea328468c8d211a4636645f38b651b9e434c6668cc120a2391472591a51e8637a4157812b037230b47988ca31b0e))))) (q (q (q (ReplayFast.packedGroup 6 0x401c6fe8ec725824b2c6f48e73194e2a0c6648dd918023a0c9279051190a33a42218e591e56433c90c823325923c3a96ac00d0c5a4b246178fbb21da0c2c969c579193d4b26238856d193d4b2e9658dff165239146648dd918023a0c7398ca715061edc9278fb9035a328c95f92d1934a28a464f52c19c8a33246ec8c011d062d0459f90d9200e37f489b8dc11c8a33246ec8c011d0643648038dfd1d8e39cc62e925b189e414496092d11c8a43648038dfd258233248288c331c8a43648038dfd199237646008e831bd22e046e08ec7190a33a42218e59242a3cac6e490cf046619049648c331c8a33246ec8c011d063b1c7398ca71506317492d8c4f1b9238f449f921321e2328468a8d191a424b12964cf0f16722ba484c8ce725924a1473652d1994646e490c52cf9ace3c32965ce45199237646008e83167e43648038b41226d48666428ce90886396490a8f2b219e08cc7878c2f167235a45748ce7190a33a42218e59242a48646628d8725954b367e08fbb12ca0c2c64f52cb90fe45d2964cd691a7e300490a8d8722ea2d44963d14f22a54a469488f4aa58b0d6c70c8e6d25870abc10a8c511c4a001c7d08f211afa04ac64f52c19992391486c90511b8237646008e831d8e39cc65387b716524b047228cc91bb2300474190d9200e3b1c7398ca71506317492d8c4f242a37245c491b92426328c6c39285194239b46b7835b042a30e495b9174a5834afc65181ad1f7237fa95fccc91c8a43648288dd918023a0c8038dc9250a39b46b68dc91c8a43648038cc91bb230047418dff165239cc65387b7250a39b46c38fb9055604a46198f91190a33a42218e59242a3cac95d8e971cfa4afc7398ca70f6e39146648dd918023a0c5948f911a7e43648038c8519d2110c90a8dc9188a311c6ff8fb918660b6c0948ec31b0e4a144b28e6d1fde4ae40d552bf9d8608cc64f8e031e1e0d4495ececb1e194aee2f2887f24e54ae67128e4f210632e48ba8b51055e454a7c8cda71f7237fa95bcea921c1320e86886eb1e5131fe7608641046640247aa8e6918fe320c91452ab9d82190411990091eaa39a463f8c8325554a1e06b8bab206545ce42391731946465a688c58d080a3ce2947cd23251d2d7e603918aa1f334c47e852ab8b1a10149144df5813a06641c7922c964f2d0459f9262a48f131c61d8d67248d48165a08b3f0296034c12e5173a3f6402c62e83a9108e17848b952478e3a4ad291dd23b1c51499e5a08b3f0296034c12e5215a42a301c9339247242a499c9568f5519dd32566648e732506329c7aa8a83201208cc3208ec12436391478b929fa1b24142933d21524ce03448b08353180e47ec8058c5d253e325490286630906369c5938e451bea2f8c6ff4df59d0a37447144b27a40a369c94f85f10cc647ec805921524ce03448b08353182a332486c8ccd255a414476f8b2724ce361c6fa4b279d0a329c5418f171bfd462e37f84431e563b7c761918a97c730fc66492811802391495190d320a2348c5f18a8318ba47ec80591971c923ba460386ff088639645bf913f21ee33b490d84f90bc219048b382331e86402473e8d651eaa102c7348b45168e498c725871d2491481694f9215180e48145938e4517c628249558e691eaa402411986411d812c9e62e91fb201632548cb8e49253e485493380d122c20d4c9028ccd255a3d5480482330c8248cc5939244a467332486c90511a4633348a692a5246643dc87c8f9b16de13fc5af811f0d9a214c76d90b70de6344470b52a582c2422c3668f9b1f061abc3798eda992b48547399283194e3d5480482330c823b047228ccd164f499c7608cc906a6391486c9051150603448b08f171bfd4a7e90a926701a245841a984a719923b247399283194e3d545419009046619047608e4521b233348288f171bfd485690a8ec71ce6329c5418dcd24ce4a046648c01094e0344906929f1bd22c9c8e1922f16fe48c487b90d319292c9e933929f1bd2034490a8ec7190a33a42218e591ce6329c5418f2b1992391486c8ccd20a23c5c78790cf046548765a08b3f1b6e179478d8e4aa4f3311462380b324f14a7e93384a7241a034460a8c01253e369c90a8ec7190a33a42218e591ce6329c5048a831dd248149408cc90cc617c445784831946487476091c30c8248bc1198f93201239f47619233164e434c8288d2321ee2e14725871d1be94876763929f24ce129c9068663194622bc2f880d11b4e48546428ce9088639cc6538a09150648147958cc91c8a43646669051243a499c60a8d871be94876761900904663c3c9178d2324392c9e6e692311bfd48ce66490d9199a41445b28d2321f148767c98b6521f137d661f8c45188e02cc3488ee11bea3fb294fd29f1bd248547639267094e034490e8e4523862dfc919521da4ce034494f8de9242a3b1c6428ce9088639647398ca715063cac66490d9199a414478b8f0f219e08ca8b7cb7f1a4643da77fc3090f463e6c798858d1e714a7e93380d1242a3b1c93384a7253e470c9198b7f1bfd4a7e93384a7241a304c60b92151d8e39cc6538a09190a33a42218c5d24b6313c9028f2b1992372472290d9199a414459f8b41197a37049178f0f0466402494f8f971d4a0c246e78ec31982361c9318405158a39b46518ca1186e35bc10a880d0c6243847028ff6a53f) (ReplayFast.packedGroup 6 0x329c078925b18ba316c62b821f238a36bc1ad8391049a32848688e0b04f627f497b8f7ca38b3b1c6428ce908862fdc906881925ca3b0c10f8dff180233246ec8e451d0603147aa8d3f16822cfc7398ca709a203c492d8c5d18b6315c6fb8db1061604249718c9f1ba6382c5d889fd08d22cac12e8991238a13d497751c5979636ec9068ec71f4a0a5483589fd05b6206461f8e73194e13446428ce922a239dc4c891c51bd6361c66951c58a860d447e08ffb1b6608ec8e281b521a147166e08c231ce6329c078881f1efa3e2c6db8db913e64712983cde51f75486661f8d6b1e1a00347938d8719a5487e6008cc91bb239147418bf7241a3b1c6428ce9088639647398ca704da496c90a8c5d20123d549028e7d1b0e3c4c90f8bf71b4215bc0768caea43f36bc21c921ea527350c0848df6a4f72fdc40c8c3f1e563c3c59c800d1e4e361c6695209903230fc912c87f25bb0e1478952ef9efa4bde432920ea5cb30fc93c80b3035637ac7f453059a7e30046648dd91c8a3a0c5fb8d8b1d8e39cc6538a8318ba496c62792151b922dfc49f921321e23284690835b1cda33ae67585db1e394b0690692c1260a483497292c11d8e39cc6538a8318ba496c62792f725a24b24651928f23854bde763925b25823b043208233190a33a42218e591ce6329c4848a830f6e3ba462e8c4f242a4bdc59492ef25824bdc5948c011b1e3b1c92d8ec10c8208cc8048f55190a33a42218e591ce6329c13687b71dd2485462e8dff25ba0b4473e922502523b0c9448ccd241236bc297856f087249ec65090d11c16470c6958cf71f322b9c6c388031e86453c7255225986637fc6c78ec71ce6329c3db8ee91b9a48947dc91c325263332977cca3175a2e340d6928f05a23ddc8e18e7d16422c546c388791006097459f92ef19994b969728ec724b648349608ec10c8208cc7398ca7150631746278dff24324c1c67292d11942328c5c192132592470a983cdff1d8e39cc65389090f6e4c1c5948ed51702328c0d68bad25863dda983cdff1d8e39cc7608641046630046538a83242a4a0456c8dfd200e414c869924f25b6470a982cec7190a33a42218e591d8219048678232a5f74bec6275303926e49ca72bce571f594c067658fcd1aa23c3297fcba9026e38c297ecc2f1e194bee238856d22c54b3661e9292a5df392c6b38c351e1a003475390e11b6e24dc7188f8719422f649775209a41218b49665289967e2d0494452939b0e200c979ce4b1ace4ad297bcec725ee328c5d69281180237f480390d324b63b04320823320123d546428ce9088639647398ca7150609b490a8c5d1bfe3c5c8e192f31cfa4be494992d4a51f2e2c94752939b5e4a4a97cd25b1d8e39cc6538a831bfe3c5c8e18c2f17063b043208233201224246428ce9088631746228c431b4e2ae44bb8ec30f463e247188db7075632846b58f0d001a39ec6c38fb6a5ef4a046008dfd200e434c86c8ec71d8219041198c8519d2110c72c8e73194e2a0c0b68ee91bfe3c5c61991c325e639f490e8a7d164e361c97ace4b1ace492296ad20925a94bce9408c011bfa401c95490d2a5e319ac977c7511e714bb67638e73194e242462d8c571f0e4bae09b920ea5d32e2c90952c38b163e22973cd3f185e2ce43bb912b18523b2c2a183cb20f6003470f8c0121063fc477c8ffb07221a4462652e3994e36c418581091ba6382c5d89268a5cb3b1c92d920d25823b0432082331ce6329c3db8c5d189e370490c92e516523b546518b8d035a46e45d68f772386361c5c68dc11d8e39cc65389090f6e496c90a8cc918ba37fc911858b185e41447188b391ad20eac57492e319414b966e08ec724b63b0432082331ce63174627921525022b646fe905325ca37fc9408c011bfa401c8698d3f1b823b1c76086410466321467484431cb23ba490a8c3325ce2dfc6198ec71ce6329c541925b1dd23174627893f242643c46508d151a3234841ad8f432586392a973d1c316722ba484c8ce7210621fc96b8e7ca5cb328c8dc92db23854b8e673929186b645d276acb2918023b1c7608641046640246428ce9088639647398ca70f6e3ba49408ad9199237fc61992dd1daa3b1c6428ce9088639cc65387b71d8219041199009165237fc96e8b811cb2311462192e11eee04a41558d871d8639f4348887f1f6603844418e531be6380c9484ed5a0a6414491190d302520aac9428ec31cfa361c72586910bca3b5472b8ff6a5c330cc5c08ec71d82190411990091ce6329c5418c8519d2110c90a8c45188e36244e6886110d63b0c3488fed035627047658e5316723fec8e18b7b1a5a4b7e8788d0920514b765c08da70f663ddc4358ec2a5b735a47638c011a7e321467484431cb23ba46178b3915d2426467392db10fe4b5c73e52db9b0e45d296cc515241d4b5e6b492811bfa401c8698b41167e2b645f68d8716a2454c8a78cab9c9612ac2939002a10730cc59c8ae919ce35a46c391749f2325148685219980239cc65387b71992376486c8e83200e37f459492191652332486c9051180237647419009190a33a42218e591ce6329c3db92151f2237fc7dc81290556361c7618e7d0d2221fc78384b91106393c8418df322ea32ac7a58d63085a443290ccca3035a3ee46ff52c19992376472290d9200e30046fe8e83167e2d0489b8e4521b2)) (q (ReplayFast.packedGroup 6 0x39cc65382ef242a317461f88191bfe4c4c97293071b5e377c8e18de51b620c2c0848c9f1ba6382c16d857919ee3bb487689fd001a39f47938e1f19a61cbc7fb5307a42a4b045fb920d10324c4c61f91c5260e485492d8ec7241a37fc40c8c3f1d82190411990091eaa2fdc6428ce9088639647398ca705de2a0c62e8c4f16fe45bc691921319da43c489f8ca11b9e36647a18cc105b635940958bd1233e08ec86891db0212382c67b88c51dda27f46c38f131cf94c1e8e193070616327c2bc90ed001a3c9c6c38cd2a61f3b1c6518bad24b63b043208233201230046428ce9088639647398ca712123174627921518b6315c6ff930b170639f4076930f251e470c8ac84390a5e382c65093171982373c21f866b26323dea8accc311bfe3b1c6518bf71ae6321467484431ce6496c62e8c57260e0c2c9718c9f1ba61d442bc8ca121da35ac0068ae91d963c9c7f18e5b0a863fa48ac8fc0a4f749ec67292d12592328465192e91e1e433c119527b9d8e321467484431cb249ec7608641219e08ca93dcec724b631747398c4f194e2a0c6f4927b194630046648dd91c8a3a0c9618b41167e43646188bf7190a33a42218e59242a3cac6e48c5b18ae433c67782331e1e4c7c6778de917063b1c6428ce9088639647398ca71212316c62b8da704ce03b47618cc50f464bfc75c8e3aa63f4c7c9848b41167e321467484431cb233241ad852f20a233140a580d304b94c269848c31167200347938d8719a54c2682893091cda359c786800d1e4e3a9c8558cd31fd21c742ed9304a63f3b1c6518c3117ee35cc6428ce9088639cc653925b18ba315c9838db10616042464f8dd31c1615e45d58d3921da40cc0068ae91d961d447938fe31cb6150c6508fe91f8235ac8ac531d934a28a48b153059dae314293dcde918023b1c6428ce90886396490a8cc91bb23cac6e48819219e08cc3208ec11c8a43647418b3f168249ec6008cc91bb2391474190d91d8e39cc6538a831e2e4c14828527ba4f63c3c8288b271cda491c662814b01a6097298dcbad1d8e39cc653890918b6315c5c18eb91c76256469991251f0e3dec475843f20663cea976c7e125d94c664ac920ea62f34d45d684af262b1d448195159874a32646158d59197d4a3e7638e73194e2a0c62e925b189e4a04664928f258645626efcdaf20123b1c6428ce9088639647398ca705de2a0c62e925b189e2dfc8b78d23242633b46508dcf0f3a14bc6608e0b1cfa2f4467b92ef93fa3bb28edcdf71f76356c1308e5b197d4c4e90692c1103230fc8e28bf7180248549408cc91bfe4b949898ec724b63b043208233201232146748443242a2fdc906881925ca3b0c7aa8e591ce6329c0788c5d18b6315c9048e7d043e476c6d7835b0722093465090d11c1609ec4fe92eea3b73b1c92d8ec10c8208cc8048c8519d2110c90a8bf7241a20649728ec31cb2482473e821f1a7e37fc61f8e73194e0bbc2688c5d1bee36c4185810925c6327c6e98e0b179a0b6c5d889fd23b645442348b2516da2cac12e8a511322377c763925b1d82190411990091eaa39cc65382ef103e2a0c62e8c4f190a33a490a921319424c546858d191d9a3d0c0da87370256434411d919ea62b43c489f8d9903723d0c7c5812b1b66467a6efd1c3167200347938d8719a54c4e82890d921a64c4c8e18ddf1bca0c2c64f857921da00347938d8719a5377e5fb8819187e4c1c1858c9f0af243b40068f271b0e334a6f2c819187e2fdc60093011bca2b5c7f884f7189a15e4876800d1e4e361c6695313987e3b1c7398ca71506496c7748c5d189e48545bf893f242643c46508d151a3234847a18e4b042a47d47128df906a200547fb921f862e3fa2984cec71ce6329c0b68c5b18ae4b6478d51c59d8e496c7398ca7150647146518c5d189e332472290d925824c24828928f180237647418bf7241a48547958dc91862487c6188dff17063b1c92d8e73194e2a0c62e8c4f1992391486c9051251e2eb46008dd91d0624246428ce9088648546e48f2b1b4e099c0768ed504663c3c9028b271d2e39b47618d670f463c34718800d1b6e3a9c6c390e0a43f487c1198f0f262631ec1859301260e37947f88ad709ee2c9c6268e6d0166359c6ef8fe8a62730c45fb8c9f0af243b40068f271b0e334a6efcddf1e194c269068ec719464c246008cc91bb239147418bf71ce6329c5418c5d24b6313c90a8f2b1bfe4b0c618930f04663c3c59c800d1e4e361c669531199323f02987cc3117ee3b1c6428ce9088639649858e7d10fe4c361c28caea6173b1c6518dff17062eb47398ca71212316c62b87e125da3ae471d813703ba33848928bcd1e754c2669f8c01199237647228e8317ee3b1c7398ca71506317492d8c4f242a3cac6d393091032328c5c18dfea613099c0768dff18623b5411992c31e1e35a459c877715d244ac67386d11b0e45d2961d1b9249d3b566ff8ec7190a33a42218e591ce6329c4848c5b18ae402473e8ec30f463ae497f8e3aa38b471490692c1103230fc6008cc91bb239147418bf71d8e39cc6538a83242a3cac6e48dff1e2e487c1198f0f164e39b46b38f0d001a3c9c6c38cd2a38b483496088191c8a43645fb8ec7190a33a42218e59242a33248288dff260a482493d8233201239f47638c8519d2110c5fb920d10324b947618f551ce6) (q (ReplayFast.packedGroup 6 0x383c48f8b25166e36a485d9020a54336c42958ef9a256350c705529996663cac7878233201245645fb8ec725824b846518c8519d2110c90a92991b4e17c477c5299980233246ec925b1d8e3cac59991c31c8a3a0c86c8f0f046645645fb92c125c2328c61f8c8519d2110c72c8e73194e282462e8c4f242a4a645998f2b1e1e08cc804915917ee3b1c96092e11946321467484431ce6496c90a8c5d254236c4379852b1ba6382c6378d7d1a864a72950cc011992376492d8ec71e562ccc8e18e451d0643647878233201245645fb92c125c2328c61f8c8519d2110c72c8e73194e282462e8c4f242a4a847118ec725824b846518b331e563c3c1199009180233246ec91c31c8a3a0c86c915917ee30fc6428ce9088639647398ca71412485492a90091eaa4b047638c8519d2110c72c8e73194e28246648631098e3b0c73e83091f2e289c2ee83a720a2382c8688d71234a36044a292a9026549569728ec306123e5c92a8e0b234a25447938d8719a5388e64f8dcf1d4a388c6648a270bba41447058d3f234a02449594e239cfa131c6c38caea53332848ed8cc11b9e273c65e4ef9a5ca3b0a65eccbd1b5e026c35c90511cfa0e142638caea53b39c488a52b39f9a143a950d0091eaa4b047638c8519d2110c72c8e73194e28246648daf25423e5c73e84e7240a43440329050a4ab2fdc66485dd022a39f4986d30d20a14aa68598cbe96674b0462e925b1d8e39cc6278ca716fe48bc59992a9024634346e78cc10de649528accec725824b84651928f1c8a4b047638e73194e282462e925b189e4a046009231238645646d792b322b236bc92d8ec71c8a48c48e18c331d82190411992c1190a33a42218e591ce6329c5048c5d189e48546b58f0d001a3b2c70f929d22b236bc7638e452462470c6008ec10c8208cc8048f552582321467484431cb239cc6538a09250234bc5e486f317623be464f861b135215e473e90d12532120c6fe8f97200e139c869529d9982374c6e78c6f1afa44746d88ea51b4e120c94e8e7ca56732848ed8cc11b9e273c95989c3115e37f48d78e22a56736bc763925b1c8a3b04320823320123d549608e73194e28246428ce908863174627928119923e0c7cd8cbd0a5604148698e0b21a2401c0ce8dfd2566414298bd2c11d8e321467484431cb239cc6538a0918ba496c6278c4918863d6c65091db1982374c6e78d851f9236bc4b98ea5090639f2954d2c11d8e39cc6538a8316fe48bc87b52e19d8e39cc653890918ba496c6278c5b18ae198c6888b83175a3e247c3843f1d72373c71d8cc117421bcc819522390d63dda659c3091f2d2cce9608ec71ce6329c541922f21e9388e8699006a2b3496c7638e452462470c6008ec10c8208cc80492c11ce6329c3db8cc918ba456492d8ec71c8a48c48e18c331d82190411990092582321467484431cb239cc6538a0918ba313c90a8d6b1e1a1ddc5748de71cb646947058ef90a5633046e98dcf1afa3e842058e7d090617747525159994245649608c5d24b63b1c7398c4f194e476c6608dcf139e391491891c3180230cc7608641046640246428ce908863964504870b0f6e3ba490a8da71c4637f45948b811eee2c843f4886b1b0e3b0c03c8e7d0d7249f43408f9b1666392c659914f1e8545668ac8dfd16522e044e192231eee4b84828809b256545669608c5d24b63b1c7398c4f194e476c6608dcf139e374c6378c33141232146748443242a4a0456c90071c46434c45785f1235e3b0c04d869120a63fec77b8b389c474b0462e925b1d8e39cc6278ca723b633046e789cf141232146748443242a4a0456c8c491886401c86986af197a3e0404d89311b62414c7058b391c4639328edc6f317622b148ed4ef9986648547638e452462470c6b58f0d0eee41140068e1f18024b046da8e73194e05b4774928115b234bc5e486f31762327c16d8579253237f480390d3167e2d046258ef91b4e41147638e452462470c7608641046640249608db5190a33a42218e73194e134462d8c571c16312c8ac9281180237f480390d32582485456c8b2f225634fc82981151d8e39147608641046640246428ce9088639649548e7d25422d0459f8ee916ea2db46c392631c9630d46b3927524e545662348aed1d7238ea77ccef91fee30a46db82152256392c69f8f1b20a546966248c431a8636047e452999ad639149608ec71ce6329c268870b0f6e3ba45948b8113860a342348f77164a2c4458a89cd0fd2218412e902916662cd45b38d091f4e4a64725523198024b046da8ec71ce6329c5418c5d24b6313c6e6928124622dfc91790d321ea401c0918dfd1b9e4694660528fa5823b1c7398ca70f6e43648038dfd199a2ca44e18fb89bbf377c62751db9a6240ca98acd312629467e722929ea637317492d8ec71ce6313c978931a9bcb37ac2a1521396fe484a960cb4b2581377e18d829122c54c7698e8c4ea60f328471883ab1f114c4e7ad8ca0a2e308cc8b890d8a61f3cb476051c5a26e414293dc35103563b1c6428c5d0d22380c7a58965203148de6e98c6f246d4b06960920d1d8e321467484431cb239cc6538a8318ba496c6278f2b24f648348e28ec724b631747398ce519424b446518dc1263637fa8e2d2c1241a47149878ec724b647147608641046640249608bf7241a321467484431cb2) (ReplayFast.packedGroup 6 0x436490a92c122e239cc62e9021194230c4796925519de313c79c92a11b4e329c5048cc91bb237246008bf71df23a0c9728ec30a0a16846628f93248e36c47369301164e0d448288ffb1a7e0e1418b91f89c6f328c5c186d51d863ae40598e3b175225646998f7b1fa236e468a8fed1c6e3c32810d15922e230c49508da725823b1c6428ce90886396490a90cf19de08cc7968d6b1e1a00347938e1f1eca40846778c311b4e396493c8ec30a0a3314205921ea043328c36a8ec301662fdc7f4521f9d5a3fdc614921ea2e34a848ac92c11d8e39cc62e925b242a45c48108ca118ba39cc6278f39185e369c6428ce9088639646228c47219e33bc11986411d82391486c90071bfa1d0c5208ca31d861a4477c8ffb06a209047658df321da13cc7f64ef9985e329c62e8b7b185231bc64f8dd30af234c487690330eee36c443e8ef8a04345648b88c2f25424b0476392151ad63c340068e1f1b4e321467484431cb2433c67782330c823b0472290d9200e37f445f8743148233146518ec30816408298fd30f1c8940863488ff6a2e345647638c8519d2110c72c8f2d219e08ca92ace591992433c8b892549f233c9c7f24c259d863a5a950d1591d8e4a846518c251f222e0c92d92c118ba39cc6278d11190a33a42218e59194e242450492151992316c62b90cf046619047608e4521b23334810925b1d8e321467484431cb2456486782330c823b047228ccd19de4a846518c251f2230c45c192c118ba39cc6278d11194e242450492151ad63c34006877715d23d946f38ce7263e3e6c77f8db30d5e3b0c6e780b316e9408665092551f363ae43578e3b1e9a3cea92acc310136486482883951bda2ce25bac8ed1eb93e467638c8519d2110c72c8f2d219e08ca91fcce722e930968ac8ec7190a33a42218e59219e08cc7968c2f18494a868ac8c3325423b1c6428ce90886396490a90cf04663cb492d86411d82391486c8cef258239cc6538a0918ba313c5fb8ccd247e496c7638c8519d2110c72c9159242a4a8486782330c823b047228ccd17ee30cc7968cef1eaa4b047398ca7141231746278d6b1b8e3c346738eab0eee0f2c98f8f911b624c5c8958dd31a862dd291fcca1247e30cc6648daf01361ae48288cc5070a131c789523fa47e36c498081ab1e723e6c18492751d8537366378dd2a43333bc72c809b0d7224c48288cc51c1635a41c28eee9c47332451385dd1c46414293ac63124f13ce656289cf1e712dd643e8e0aa54345649508c33184948fe7528f831b9e2b146604c25980245649608ec7190a33a42218e591ce6329c3db9215199237646e490cf046619047608e4521b23a0c8038dfd1702309491f8fb91ad22ce46c39285198a2dd40068e6d1d4e49d487052a19d8e321467484431cb23cb486782329e5b4b047638e73194e2a0c79586411e1e3b04917924f2643391466651599696456298bcc6f253335f489851599d8e4b049708ca322b230fc6428ce90886317492d8e73189e329c90a8bf725324c5c6d388af090617c49908bf7187e35ac786800d1e4e387c7f48c3f25ca0c5c7618ff708163a5a990cca123b633046e7930d25ca3b0a98bd29922b22fdc76392c125c2328c61f8e73194e496c90a8c5d262e317490a925b1d8e39cc96092e1194645645fb8c3f253235ac786877726423cb476392c125c2328c8ac8c3f242a4a646b58f0d001a387c7938c851b8e3aac3bb8bf719d2110c72c8e73194e282480492a12432373480492c11d8e321467484431cb239cc6538a090c62131c7618e7d06123e5c6d792549b9b4b947f48ec3062e0c247fb8f97081636bc92a8e7ca43348547638c8519d2110c960915917ee4b846518c3f253235ac786877720124a846e38eab243240247aa92c11d8e321467484431cb239cc6538a0905de13446e6925b0c62131c7618e7d2042382c8d28daf13524a747cb4f2d9e5a30046648dd924b63b1c7608e451d064b049708ca322b230fc90a92991ad63c340068e1f079639cc6538a0918ba313c6428ce91de636bc7528f971b9e36cc273830905b615e4678894502d643447fb86311dbd3bce7798c011992376492d8ec71d82391474192c125c2328c94c9159190a35ac6e38eab19ce30fc90a8f0d07961ddc5fb8e73194e2824674844318ba313c7aa92a1263e3e42779cec725824b846519159242a4a646b58dc71d56339c5fb91a5243230046648dd91d8e3b047228e8321b24b049708ca31ce6329c5048c8519d2110c90a8631098e3a5c7798b4125823b1c7398ca714120bbc2688dcd24b617744fe8f9722a2383c273830926113bce77983091f2e289c95453179942476c6e98c6f26464c5a986d2c1139e2fdc6008ec71ce6329c5049215199237648048e97046619047608e4521b23a0c8d78daf01364c32991cdb126424c0488e87771aa63c3298bd2c118ba496c7638e73189e329c8ed8cc11b9e273c6008a09190a33a42219215250233247528f81013624c43578ccd21a639148288ec11a7e2ce432087770466379c80493171c154c866d886f32256374c6ad8c6f22614c166378c4aa61339dc6d490bba17614d27c8cea51f2e373c6d984e705b615e47c88cf0a63f3b0472290d9088633246d791a51c160454954d0511b0e45d292ac5dd234a382a711cf5b1c154a7648f90d0a04317744fe8f9722a2)))) (q (q (ReplayFast.packedGroup 6 0x37fc69f920922b246dc1b590c31dfe30046648dd91c8a3a0c5a08b3f17ee37fc6039021242a37241ad92191b620c2c0848dcb24022ec44fe84691656097467585271cd93bfe71b91111e4e361c6695301a4be41444468d23216e499c96291b69fe72dfc7748c01180e40849408cc91506497c72292a32436434c32090510466348c804913f1eaa3d0c7348b45168e498c72585e50e3a3584924528b8dfe110c72c8f2b1cfa391c8db502386124b948c552b39a7e2fdc6039021242a18c4263918b236e0c2435c85dd1f023c2c9008db125663d6a8dacbf71866300460390210dfe110c72c9215250228248da881f09a237fc60390210dfe110c72c8631098e462c9459022a36b4b948c590230c8208cc8048f551cd2361c5c98b43172245f46698f8121a636bc57884f91e26379c8b48e231cf9408e6198dff20463b047225023950634fc5bf8c01242a33246ec8dc91c7a3a0c760893f018a0c2487890231a2a34646908d8d1c3239b415788a923694b169628daf087215bc9008ff31c694b165fb92151b0e3c4a71bcdb10616372c8c4cbb1231133ae69f8bf71b1633aa92ad021180e48545fb881925ca462c6ff8b7f18024a046648a83103e495440f84d12042301c90a8bf710324b948c58dff0dfe110c72c920925164a5292ad25f1c8a4a8c90d90d30c8241441198d23201243c47aa81b9139a39a45c98b971ed9497e6648dd921b23a0c78b9050a517190411990091cfa3c667aa8e6917262d145a38b9722fe3c642db825ca52b2a0c6ff8ec122b32fdc5bf8c01199237646e48e3d1c8a3a0c49f90f11a32348470c91591cd948ae8fd900b197a3a147398c5d1c9240847478c0722c237f49158da713860aac0948ec923161a4494a90211d1e37f46008c07250233249458a83186637fc5bf90210dfe110c72c92151e564a846668e4524be391c73e8e5710fe45a4692913f1e86358c6c38f071df645d292fce45180e40847348f55201208cc3208ec0a51736ac72292a32436434c3209051046640247aa928b1cd14a568a49221236e391494a8c01199237647228e8320423a3c90a8dc91a7e21fc92f84b91b0e4a1472792551cd948ae8108e8f1bfa2ca48fd900b197a3a147398c5d1c9245849158e37186637fc5bf8c01180e40848fd900b199237646e48e3d260a161c8a492211cd239147aa8e83201224fc7dc82330f56190484590f11a2a349468c8d21258a3c2a71bcec924964aba92acd6d1f5d395e6228c4306b6102c72b8ff6a5772a5c95d52a1950630cc6ff8b7f20423a3c6e48b43254624fc8db90f11b0e4a1468a92bb1cd94abe8a492211c8a4aba925cdff20423a3c3db8fb924963332982cc331bfe2dfc6969021188a311c3db8a831eee36244e6886110d643c48c58d090f661a448148fed16f6489a65ed02122c24c0c6008cc91bb231746e89021247639147418ca71506458465e9165249e37fa65eccbd260a48c476453039b4e301c8108c5d1ba239a47aa9009046619046008cc91bb248ec7228e8321b2329c5418e8f1b9238f46ff8f1716fe24fc82890f11a2a349468c8d211942386473682af185a4c0c6fe8bf71e394c0e81082ab236e361c37b9302a4c336d4603902122c249849195165989e0ea42f09164a43334fc1ad8df6a463301c8108c5d1ba239a47aa9009046619046008cc91bb248ec7228e8321b2329c54192151b9238f46ff8f1716fe24fc82890f11a2a349468c8d2119423864736835b055e22a48ba8ea91e454c166519213987e2fdc603902118ba37447348f55201208cc3208c011992376491d8e451d06329c5418c4f1ae648546e48e3d1bfe32545bf9213127e34fc65090f11ae234646908e191cda0abc6a288a91e3a3c8c79288190f120e946f39045225641247ad9304997b30046648dd918ba3744810923b1c8a3a0c65387b71d1e37f45948fb91bfd4b066989286a51f313c0cc809d22c540867639021251e3cb465192c11b8239cc62e925b261a328465e8de926321d0c90a8da70daa48c48038dfd17ee30bc6538a09190a33a42218cc9188a311c6778ec301663fa43bf8af1002a08046f98ce71bda3fb47f59219107e36cc7c98f2f1b6235448955231990a33a42218e5921b239147608641219e08ca599c29f1e5d4c6662d8c5726322ea475c8e3aa6332e0c7638e73194e242462d8c5726323e1a65ecec71ce6317492d9021251e4b048fd900b1c9232f46538199166637d265ecca325c237fa986cc4f0d76194c8b14b33a3b6374a8ffc6bb23fd3cb60cc809d193d4a3e7638c8519d2110c72c928f1bd23cb48678232a51f4a3c5fb902125823b1c6428ce90886317492d8e73189e329c90a8b331b4e198c45784830be2328c8b88c3f1942476c6608dcf261a4b947614b33a51e2fdc60090211b824b047638c8519d2110c72c8e73194e282462e925b189e48546648dd91bfe3cb49708b330466328c8e19171187e391465090d9197a3a0a947cec7190a33a42218e59251e37a479690cf04654a3e9478e45238648c46ff51718fa6210464f528fa51e37fa810d0211bfd45661578f1ca0433b1c92d8c5d1ce6313c960902119423ce48ac917118624a846d38c8519d2110c72c8ca707ba242490a8c4518b6311c62b90cf19de08cc79692551c6e496c7638c8519d2110c72c9159219e08cc3208ec11c8a) (q (ReplayFast.packedGroup 6 0x495490987e12516301c4a1918b1b4e36ec90a8ce517ee311462d8c471886315c61880b31fd21dfc00a8df31d16426c7f58125195e3eb438e8fe0a4bb3b2492e8cdd25624ba469083850dee39b461b8caea4ab37048fd8c5b18ae2e645de8bc1232e3ae47398cd10eca329c6728a8324aa459a909d2cb175a31748fd900b1c922e2c6e08c01199237646ff92c50b0e329c8a492211ce639147648e8319ca493c785816106d643145e352e998ba39cc6538c4f19422a0c9744bc79f0e25645cd4b63a042458465e92cb175a37047478dfd165206b45b18ca71ce6465c5e352cba596484c92192cb20423a3c6fe9303171239cc96f8ec8a4874b2c8108e8f1bfe484c5bf92431bf94b2e8fd8c5b18ae2e648cb8eb919464b4466852139bfe2dfc96f8ec91ce6484c65152439b8247ec62d8c571652490c5cc919724063ae49658cd0a487408496f8ec92562490c99052df9b8247ec8058c5d19ca4b447428ca719422a0c92acd2521ed32f68109161197a465c7398ca724aa328c5d692df108e198c96252df997a465c92a8ca32406391462d8eb917324084747916123f6315c66892df035a4ab46fe52df997a2e6462d8eb923f6315c668919724aa328c9018e4520424584956902122c232f48cb925519462e2c5d68e73194e3a3c6fe8b2925bd4ab67398ca715061d948108dff255a325292acc07204232f45e28e691eaa4024119864118b63ae4901919717323a3c8b0921523f6315c92a8cd12472369c4e185f11bfa462c5fb92e4a47332f45cc8c5b1d7247ec62b902122c2465c9018c07178a39a47aa90090466190492a8cd1180233246ec8e451d063a3c91c8dfd1ce6329c3b290211bfe46d464a5239965248e292ace73194e408492a8da71b5637fc94a8c949b5730046648dd91c8a3a0c7398ca720423a3c6fe8dab05564a8292ad0211d1e49546038b292609495692a8dfc997b40848b08d0519792d8e5c58d2d0f6e2a0c4848f7721ee43d47c48b211a1234645b18be50cd240a487d8b69137533768108cdd1991486e2c38b8b21ee33b41098e8699bb3b2492e92b11a46467a6a1c71d1e25352e43f8fb29a0b31748fd900b1c9240847478c01180e48546e48e3d199231146238dff178e37f45fb8c311a0a369c33189430fc24c0c8c5928b1ce602cc7648fe90efe2bc46f590771de237cc2a18fed1fd620fc476892f085a327c185912b1f76354467d8d4b1a8634fc6d7852f2402443c66e8def1cd238d47aa90090466190490d92a31c32391468c81f521b2497c93090509a0b37fc5c58bad180247ec8058cc91bb2341442390c29a0b40847478bc71bfa30c45fb8dff171631748fd900b1c9230046039215199237646e48e3d1a0a40847478bc71bfa30c45fb8dff17162eb462e91fb201639247748c01180e48549408cc91506207c4848de11212134454190211d1e2f1c6fe8c3117ee37fc5c58c070dfe110c72c92151a7e45fc8108e8f178e37f46ff8c011992376462e8dd1189e48ec9188e451d924b0c741517f9ce63b246c39301252a334c3208af1046644ac80481091eaa4804734917f13fa4a2c43f8f129bc3325492f8ec91c8a4c0495190d320a2348c8b790f119da44fc1098119037227347a18c7f22d238c46b28b93168a2d1c5cb8db71eda498c8c58e4b01663782682c587194e45249108e731cd239147648f5521b23a0c80482330c8234147648bf717162eb460390211a7e4ab41b58541218a4c04949887f06b64a2c78581191fe5341692f905102c20dac4469067218a42dc9808d0520422fdc90a8daf24ce4a2c6c38f129a0b499c593928b1cda341438e8cd31e2a2bc46a88d6f1c6e44aa930c88d216e3e62861d2c5229248847228e831682493c0b0836b20d6430c8628f891f0e1e8c21f8b9b1cee3b6c5d186f322a14b166ff8b8b1506242487a81b91f113fce5268f86a527301c8109215252637dc9008db10616372c69c821320bd37868fa8de11fd14c068fd8c5b18ae099c076918b25161e8c754d2ff23294ab66188b8b1802408490a8cc91bb2372471e92ad1d063d54951893f249e402487882130232231c1198d151a3234848b386411c3239b41ad82af115245d47548cb8978f37fc5c58bad180247ec8058cc91bb22ca40d692df229248847228e831f721eac845924f0426231c5e352df9bfe34b43db8a831eee273443092dea4574a8c7414cbda3f6402c65e8e851ce63004603902122c248546648dd91bfe30cc9158bf72602369c972918b0be2087c764928b24123fcc8a492211c8a4364741925f20a2223469190b725894c069158bf71bfe47ec8058cbd1d0a39cc62e8e491802301c8109161242a33246ec930124c22fdc6ff8c5d23f6402c7248c01180e408490a8cc91bb234fc8da8587229248849228e451d06493c952908b0d9a4acc972918b06123e046d886f30a563f346e592010a1e3f3a930d26116fe3004603902125023324541881f1412497c72292a321a641448b78d23075217848788c7f037227345c98b9722fa3db4513918b0c622f8a930d14924424914722926124664364741925f1b6241448458a270d9a46dc7c084c720454c066198dff1802301c81091fb201633246ec8ec9103249548a492211c8a43647419301180e40848fd900b24aa45247348f55201208cc32092210b0e48545fb88191866) (ReplayFast.packedGroup 6 0x3a0c7dc87350f56423c5e352a7a0423a3c6fe8dff17022ca489b8c5d23f6402c7248cc91bb24a9c3db87350f562acc8498f350b0e329c8a4926f20d6423c82b80ab1c8a3a0c5a08cdd1bfa2cfc5a09021238a003470f8777197a30bc59491371ebe37fc09f8c07204239a459491371b6a31748fd900b1c923124621877715d2379c72d8f7f00f2055c8c5830916160c2409f86f31f2e3d8c6d78ac525a52c2e6e58edb16164c5c8138db11c712c2e78589cf1ec63e6c5858db1244d3dfe00690a90eee2d048358c07226e36d462e91fb20163924810928b1efe369473b92bb1b963b6c35792551e164c5c6d8809116c645427afcf5f180e31748fd900b1c9240846668dcb1db61abc92a8f0b262e36c404892cd1d493d7e9458f5f1d5a3fdc63782db193d471672290d9197a30bc90a8cc91672471266ece85175a3fac76d8f3119ba4aea953cee9197a30bc6ff8b8120423a3c90a9281199237647dc8f7721a63a0c6c38b21162a391491092a704ba41441aa92b499bb1e8c73b4feb8b1a497621f8f889ebf37242f292851cd94b362ee9200999b1bcc5d8846903ba2e6a969d0271e152d8e4fe9200a4ab1ae44e78f9aa5771bcc5d8828ca56b35a459c8e4b15d2453c84c8ce722a948866039220a26f300489b4fad988a316c6218c571cf642ac7d68f07069a3f8289bd0211d1e37f489b8da7197a33246ec927f185e06b4155928b256a40847478dfd24fe06b465e91fb2016317492a92baa56b3b249588ca31c8a3a0c72290d9197a332495a8dc8a4ab4bec5518e84a26f300489b4d8988e215b477352139d0a2eb47c45137a0423a3c6fe8cc91bb237fc93f8b29226e32f496490211d1e37f493f8b291bfe2e049098c5d23f6402c7248cc91bb23624653926f1c8a3a0c5a092551f723a1439a87ab15662eb4835908f20ae3e1c7c487a3173639dc5d1864aa26f3b2473992b1194e39143db8fb91d05484e60090211d1e37f46e08cbd199237646e4927f185e484c6d381ad05564a2c95d8ec92562328c72290d9256a3a0a909cdff20423a3c6fe8b8124fe2ca465e8c2f1b8231748fd900b1c9248546648dd91b12161c653914924de39cc7228ec921b23a0c5a58b3f16823ee409f87350f562acc79a906b211e415c82e92551d0a2eb49098e770f4638c46db83ab1e1635ac7868ae91cb6409c1ad913720a14ad694490511b0e4a146b492b51cd94aee8108e8f1bfa4aec6d3902124fe3a3c6fe82ab02524a2c603918b20423a3c5b18dff197a30bc90a928119924b4c9518ee909e6434c66690ed1b0e4b3400690511cf6352a95dcda7197a30bc810927f242a47ec8058cc91bb231746228c43035a0aac742928b1ba248ec72290d91d064a248288d87167221fc7548fb2a04f32f46b59021180e39a47aa9009046619046e48e3d1e423e846be8c9f0256251470c8e3510ae07d40469026a4270a343258bd105fe43fa92acdfd20422d0459f8e4521b232f46178cc924aa484c5a08b3f24f9484e9459213197a48546228c431b1e34fc6b48b3910fe4aec0068ae91cf642ac6738f5f1f59484e89b9050a4ab40845a08b3f14fa49f49454ea99cf600325b1ccbd185e33246ec8dc91c8a4364741928920a24a146b492bb1cd9362626887b7204249fc6ff91fb201631747478dfd16522e047bb8fb91b1221ac6668e45180e4ac4962918b1d922d8c48487b7204249fc6ff91fb2016317462d8c571d1e37f45948b811eee3ee4435858b199a391460392b1258a462c3d98ab91d0a3aa49454b63a5a63a145d692af1cd23d5480482330c823b02957cb91172e0a32701cd091a0e40a2969ccbd185e48546228c470d223fb40d589c11d96394c8768e0325a54b767558f5aa4d3329c9348dd2a56722a4792527f980e49fa845ce4f1f7d4a6e6198e3d1a2a349468c8d211e16386494d8e6c9e8f2ec481d52279b5e393293cd2e50d2249e461492269e9f22a461f91c11e9e3d1c8724c0d8a2a4652925cc0d24953c5651489a51dcd492e8a68e28a60728a44d292289e331bfc2218e591e3240226a5cc451886352a962cdd12475430e727850ea4432d147144c4d89ee3132965cd6d25753d1e49785db1ff63a647f34f4f986638946fc8351002a3d3c7a38ffa997b40846038cbd24fd3a1e2c38213118e3a1a93fc6ff0886396479590cf19de391c93f4cbda042458465e8dc1259648845d686632186465c73992c5194d430e3318b8b175a30048fd900b199237648618dfea4434b2c8108e8f180e458490a92211b4e270c2f88dfd23162fdc981919725ca328a981d0211d1e270c6fe8c070be24c0c8c55221997a37048108c0122c233246ec9221232e480c7398e45194e3a0c541924f1bfd48869658cbd20424584910924aa6072fdc6d3921523f6402c98192e51d09478e5d891e2a4432fdc62e91fb201639246e08c01204248546648dd91bfe30c49108c311bfe2dfc5fb8dc11dd235cc90a8c57150643dc9278d151a3234846668e451b0e392c7a18d45055e3c5479290e5074a1e248248567191644ba910c587194e45249108e851c8a45c486c8e831e16493c84592a50d9a36bc04d86b920a24a2c95992dca49747ec80592cb20423a3c8b08dfd1652492c95752cb997a40848b092151b924b2c5c58b6317ee49549098da70fc24a2c92e902122c232f49658b631716))) (q (ReplayFast.packedGroup 6 0x3465e8c3b242a2fdc7938d8719a531fe5d6890923f6316c62b8b831fd631fc3799199219a34dc71f52b59c16402271ccd2f20513a6674c91371c72408494091fb201633246ec8c5d256a4ac496292a31d0a434c74192cd23f6402c62e9021258a3a145d6922125623ba489b8bf71b6a24240b68cbd187639246648dff2486370493b918b001a2ba47938ea72152339c96f8cbd1ad62fdc90a92ab070a1bdc8ba52ab997a30ec90a8f710166361c7f252dfa0a24b7c7259263168e4aaa966cdff175a3ba45fb8909197a30ec810921523f6316c62b8b83259a00347938f6519a62d8c718925d25161c7499052cd97063ba4484816d197a30ec8fd8c5b18ae462c6e08ef51f0e303472552b59d3238e46648dd91c8a3a0c95a8e4516822cfc86c913717ee32f461d8cc91b9237fc9668cbd226e30ec90a800d1e4e361c66952cda38a3bd49668e6ca64330347254b339abe2cca96fccbd18ba47ec8058e4920424b1474292771ad644dc61d92df0a4232ca96fccbd1b6a44dc61d92151ee202cc6c38fe4996724dc8705243970647ec62d8c571f123e1c3d190cd16be38fc227813725153c668108f1919914ba665e8c3b1882408490a8cc91ace3c347978f0919aa3c664548f189deb2fdc65e8c3b242a35146b38f2f1e1213cc64f8fe9191637c278cc71d1e31471665e92151b92471477a8f0ca56b39145a08b3f21b232f489b8c3b199237246ff8da51cda4ad46e491371c8a43646ff8da51cda33249748ae919ce1ddc89b8bf71b6a282465e9021242a34fc6b4912b1b62490c1c2844f22ea2d7c6d78cb2a48700348548f27197a44dc61d92151ee202cc6c38fe4a5d32c9c82852b5a38a4b369668bf7197a30ec90a8d3f1ad23cbc78484f3193e32346c391f8a59b498c82851c59c8a436465e921519922ce493190509b4b2fdc65e8c3b1882408490a8cc91ace369465e8c3b204248546648f271d4e3d7c8289205251614848e291569b4b00347868f2f1e12335445485211e334144902928a9d3338e489b92a71d32408489b8e39254e301c40f84d10c62131c6ff8b5f25163c6411986411d813a66810921517ee33246ec92a31d0632f47968ee902da30ec6ff8e99001a3c9c6c38cd2a04f34a43f58cd709560972771c14b1dc54a9e65e8f2d17ee36d40b68c3b204248546648dd918b6315c72290d91d062cfc5a092a7001a1ddc7938e1f2156379c8228dff204e485465e8e4521b22cfc5a09021254e2ba4673877717ee28246648631098e2d7c9458309240a414469f8d69225636c47cb8daf1b0e45d2813cfe919a60c5c7fd8ff718de36dc813928b240a414469f8d691e9e44ac983cf611eb6312a8c5cb831c8a32f490a91fb18b6315c7868d151ace357c7a18e4b13c230347a94c4d9f7631347f8525da3f6316c62b813723292d8e6228c471b721e8c5af80b31fd94c065c191fb18b6315c6e0872708e215b47c3922d12b2465297fcdff170647ec62d8c5701da099c9458b5f0f464bfc8ca4e999c8a30ec8768f0d053e13cc41f8d151ace3d0c72589e116fa3d4c6c38db71fce3a647fb4e39a04247ec8058c5d1c72391495892c51d924c0465e90211c7239149588ec9226e2fdc61d9215103233340068f271b0e334a980ce8520423914958913717ee301c4848cbd187648546ff8b8326022d8c0068f271b0e334a5b1ccbd25922fdc61d921521da3c342bc84f31aa2327c7f4830b22562bc2666d215197a4b246ff881917ee30ec8768f0d0af213cc6a98c9f1fd231bc1858f27223538e66648dd921b23a0c71c902125462d0459f913717ee301c4848cbd187648548fd900b199237246ff8ccd001a1ddc5748f271d4e42a46738b631bfe4084951913717ee32f461d92151992372492e8dff226e2fdc6038909197a30ec81092151b92317469f8d691ebe44ac7368b7d1b0e334c8ba8fe50da20e64764918b1ee2328c3d186f7175a4c1a92ed051240a4a2c92e902125462fdc65e8c3b242a37242908fe50bb6455c5938e6ca4bb334c38e8b271cd92d8e7398e851d922eb45c193011fd2334c05985db23161e8c7188db716c641449318e6d1ace3142666ccbd226e30ec90a8cc91b9233346ff8909197a44dc61d92151992372492e9051244e36947864ccd9ce63b249648b391e1a36948284b63997a30ec81092151b923d7c1c28e6d09224a2a6d2cd6724c639b2913d1fb18ba316c62b8dc125f647fc7648ca119462eb45c18f8712b239ba92ecc5d189e32f489b8c3b242a35a459c8f091b824bec6e78ec919462eb45c1925c9c7340849518b41167e44dc953800d1e4e3a9c71c8dff20424a8c5a08b3f226e2fdc65e8c3b242a33246e484c7251648148288f5f161639b271ccbf7242a32f461d8d8719a5409e6648dc9248e0e147368f1b20a12c2e255852704b93dfe06287c502b23e2a7afc8a91e4647162ed8fe4a54f32f47968c3b242a33246e48b391e1a41446b392631cd944de8108e8f226e4a9c6fe89c324fd4a9e60092a699bb30f47868f0903323b9a953d2a7204249fa849ce4b229e4552909c58d080a3b6a5e3cb271cd94a9e8108e8f1bfa2ca462e91fb2016392465e8cc91bb237fc5c092a71b823cb48ff8bc717022ca481091fb201633246ec8c5d0f6e24247dc8f771d06162c72292c524252f1e2c38ca724de3c2c7428e45175a) (q (ReplayFast.packedGroup 6 0x3a0c5fb92431d32480c95f91971ce6329c62d8eb9173247ec62b8da710324a9c6685243a4864b946d091a1254e333466852bfa57e4a246ff52bfa04249fa944d0211d1e37f46008b291d32465c7398ca70f6e480c7228c5b1d722e6465e8d9b23f633246ec8c571d063cb47dc9289257e270c6684e9998023a6291dd1fb18b6315c60652ff9b4e4bfa983c8a921c144de5d791a29bf747ec62d8c570dbe465274cce99204249fa77accbd1876485438e8dfb1de946661c2887f1e0e12e46f580b31fcd3a668108e992332120c9458663226e2fdc6d38cbd187648548fd900b199237646e48c5d260e42d47428dd12476391486c8e8320a24ba40068f2719a63c645e352e9999244dc74c8da720424664241928b260e42d462e866323f6402c7428dd12476391486c90511bb23a0c6e492e9164e39b2983d0211d3246642f88b5f226e2fdc6d3921525c9466689b8bf71d32369c65e8c5d23f6402c7249215199237648cc8ee9226e2fdc74c8da7197a30ec8109215250247ec8058cc918ba05b49838e4525624b1495192211d92434c9648f8521564144714918b204239147148cbd24423ba492392631c95462e742918b001a3c9c669871d24c6392a8c5cee9231637fa983d13717ee3a646d38cbd1876408490a8cc91bb2372486c8e8325464c1c8108da7226e332410f87e116be4b3489b8bf7242a4b92966cca31d924b349029050a60f4a2c92190b520a24c1c0068f2719a61c745938e6ca60f408494592a3226e32f461d92151b922c9c7368d67260e3c328cccca724de39cc7228ec921b23a0c9648f85215641448cc92ab25bd38a66038b471c513e166d3902123f6402c94587e1199a3a1285acbf7197a30ec90a8d3f1ad20e148558cd3259247fc5788201225637b485a8f84a487408494592a316822cfc5fb8cbd242a33246e48f2d248e39b4855926320a142ae61d8b39070a37ea966ccbd25922fdc61d921516720034793919a9d3332f489b8c3b18ba47ec8058e49242a33246ec8dc91d3249bc72290d91d062fdc96690ab259a44dc62e91fb2016392474c926f1c8a2fdc6648dd91d0643646538e730b0e32f461d9021242a372492192cd1b6a44dc62e91fb2016392474c926f1c8a2fdc6648dd91d0632f461d8c41242a316c69f8d6924aa14846ff8bdd1e5e00343bb8ae91e4e4114895909919ce382484e8fe51dde45d45a885db074a312c37b8aa722a631ec6489109185635247205255994e47ec8059255197a35a469f8db516822cfc89b8bf7180e31748fd900b1c9249bc8a485871876408490a8dc90c62131c66e8dff16be4a2c006877715d20c247938ea71bce41148958ce71ebe36c47368b7d215236bc7cb811f0d9a41b484490271e163d6c0328c4b1c6a31ec13d8f7f1d7542a665e8d69242a361c8ba52559d0a32f46da913717ee30ec8109215251649540068f2721523dc40598d871fc9490e828924316822cfc7715243a516131c290844f1bfe3a145af8bad0612490c969800d1e4e3a9c7f285db22ae2c9c7365243a26e31748fd900b1c92408493b8f0b2486026c84786cd1f3542ae855905124ba442c0068f2719a61c745938e6ca4bb332462e91fb201639249378e4521b242ac8288b41167e4084771928aa21744dc6ff8dc9164e3bd47365307987631046b3871d195f3cbc7848cd49deb32f461d92151ace3bd478650ab9b6a44dc5fb8ca7197a30ec810921523f6402c69f8d6921563a145d68caf194e47ec8058db521563a1469f913717ee39cc62e8e4924de452465e8c3b242a372492a8fdb001a1ddc7938f652256334c7f48db1115239b45c39137204237fc5b180b31c622d7c359908f0612484c3668f80995f4a2c1c28caf19a61bdc5788201225637b485a8b391f0b3c246468f84a15732f46b48d3f226e2fdc61d8c5d23f6402c724921518b6315c7968cdd001a1ddc7938ea71c3e42ac6f39045225637fc6698fe91ebe0e1418b8ffb1fee31bc98352d3997a48546b591ff1e193f6e8fd8c5b18ae04dc8ca4bdd9ad22fdc61d84f3053e461c7f2508d9eb63e846be8c4aa4ab32f46b48587226e30ec62e91fb2016392490a8b391e1237048ff8ebb1e161abc92a8a4d0d721b34846908f1e522f7470a4d57947241ca966d13718ba47ec8058e491d3249bc7228bf71992376474190d9194e39cc8a48587197a30ec90a8dc91d924b24966902116822cfc72290d91ce644dc8fd900b199220640768dff1d0a4a2c5c192ff012e43147138d57197a44dc61d9021167e2d0496491c515d2396c00690ab1d4e3c9c3bb8dff04ce2d7c06280ed251620645fb8c5d23f6402c72492151b92316c62b8d3f1ebe44ac7368fdb0da2409c9694d579dc64142966d2cd197a39cc76492c9226e2fdc61d9215167200347938d8719a54b3682892cd25563c340068f2719a61c745938e6ca59b47ec8058c5d1c9249bc7229021199237647418b41167e4b3494552dfa42a2fdc65e8c3b25923c340068f271fd23b2c2a183cb20f62ba472d909d1c1242643bb8c4118b6315c6ff92df09e6176c18b8d571ab23524895830b193e3eb4297856f007a443c6788def22153eb67d69311197d4aae65e8dc91ace2c9c73652df97ee3c9c7f48dff074a02cc615912f18f631361858c4ca59b332472290d91dc641428cccca71ce63b2489b8ccd999a) (ReplayFast.packedGroup 6 0x379c84c8ce71c12427477a8cc11ba631bc8468ff5107e1d2c4978fcf183630ac6a48d871f5e2d4455386f72212454a902d05320a237f486c90d31c8a20dc760920d240a1902659cca326364b84650920d1bbe4c2c6598da72616317492d8ec71ce637fc65192e1241a4c6c6508ddf17062eb46428ce9088639646538909189e40846c88cc91bb23114621835b1ae2369465e8e831c8a3b043208233201239f455c8ec30f4638c47c48d871b6e46e47db91c3257a12e26d2cda72616317492d8ec71ce637fc65192e1241a4c6c6508ddf17062eb46428ce9088639646538909189e40846c88dfd200e43647228ec10c8208cc8048e7d25b62ae48e18ec3237249c2659d05320a237f486c90d31c8a13ac76091c31b0e4a143208c2f1ad63c347258233001a39f47538cb2a42b3a3c6fe8df11bfe2ca46d391fb201633246ec8c5d242a4a2c6d29215251637fc810883709d6458461790b51d9225dc81088371d9213ac8b08d691b224b247868ae919ce361c8ba4da59d06391490192c51c924ac493784d11b4a391495890211b2230cc53e8ec90ac245846b48e291e5a48846c38ee91e1a2c2c7258243244d36967428bad255e3ba463f8e4518ba47ec80592031c9249bc48492b11bfe2e046d3897715722d7c3d18e311b0e36dc91d8e4b185a35b49394df1a0a2436486992a31c8931fe63f8ec8a44f0d5412e50b5a04213ac8b08d69216a20dc7478da71b2247ec6e48c5b18ae39cc9418ca71eaa242480482331b0e4a143208ec11cda2c2c59c92c9242e489a585c00d15d23a9c67390e1116e45d285ad02109d6458441b8e8f1b2237240ab8a7d1d924a0c7aa90090466361c94286411d8239b48708f2d1bf22ba478652159992376493ece991d063914714922124f94af661792bc997b35c467484431cb240846c88d87197a30bc786923f15d132f66c3902109d635c46c88f2b1b923c3c8e182331c8a39f486c900722ea4a1445c8e6d1d4e30b46594b279d8e321467484431cb240846648dd9164e3b1c6428ce9088639648108f2b106e13ac90692051e1d2c9e7418e451d82470c32085610466483453e8e7ca40b29f494b5109a21239027e7cde71d8e39cc6538a09190a33a42218c5d24b6313c98b8fcf1942382c79c89311f293bd68228de71a7e30cc8108d9117924c4c64f912b05b630a47fa52bfa5022b6466492bf1d8e496c73990c318663ba48108d9118ba3bd49478b3915d242646738d3f25ae40846c88c3318ba496c7638e73251e2ce45748ce7213235a47748e9921253bd67748da720424a0456c8bed1dea43648698e45167e2d0476091c30c820c3c2758233241a40243d992371c96149c25590029deb40846648dd9200e37f474c8e831c8a470c77a8da718b6315c8d18eb91c753bd62b0920ca57f414c8288dfd1d32434a96bcd69204236446c392d71f5d42366d8852b1f9e382a64dd20d1a7e41146f38c331d8e39cc65380f1190a33a4221925b204236449408ad918ba2fb45978b2b2256400c9898dd318de02447fa8e0b1b6e27f42ee8b1b1ef94c4e9068ec71ce6329c92d8c5d1792476c9898c4aa1432194934cbaf224931266248c43021209347265093a04236449408cc91b0e1a0484950c39992376486c8e83200e2cfc5a0927d1bf948de7638c8519d2110c7618f5520420c3c9068dff16fe2d6c7398ca7103e2a0c62e925b189e35b491b8d6d1a7e3b1c6428ce90886317492d8e73263a30cc8108d911892310c5e48c9f05b6430c5d88bc91ada30cc7638e7324b640846c88c5d095e49a40158ca1042a0d6c6c391ad21c1430e7058109049a430c72689510a1e379c70f90a121463f343d790e7183a30a47e18ff51936133c32752379982374c6e7830b1efe09ec8688391246e34940dd90f2a48727f48c3cbb1095e11a274ccb411d31468e5948ec71ce6329c17784d1190a33a42218ee9199237645d781dd08d2192c6d88b251a7e3a647418e451d82190411990091b0e49f43408b371662392c6b690c31c16468c69d86c51da1430e8108d911892310c1268faf2186393274ccb3f24f9408660090211d3249fa5eecd6917ee30ec4548bdd229e3cbc8c3800d1d4e3d7a74cce99240639146648dd91d06490c5fb90d9204237246ff908d257e414477a8cc91d32480c72290d9257e41446ec92051d053bd69458ef5164e39b295fd08d1bfe3a6495f9243240639145fb8cc91bb23a0c65e8c3b204248546e48d69216a4a2c5858e6d1a8a22a48e08df119a542366ff8e99240639146648dd91d06490c86c8dc9211a41446d28b271cd942366d38e99232e4afc6518dff17062eb492192031c8a2fdc6648dd91d0632f461d8e73194e242486c876518b63ae45cc9021242a47ec6e48c571a7e35a48468da71d32465c95f8ca31bfe2e0c9018e45199237647418b41167e490c5fb8cbd187640847398ca7121248546e492c901da099c8e2928b16be00343d18f271d4e38c47af84911cd942366688da51cda2c2c9458521089e2f745af8f2f0f461ddc5748e311f12379c822912b1cb636dc6e092770dee4232585cb41167e2c2a921d0211d1e37f4600902124fe3a649018e45199237647419197257e328c7398ca70f6e06b45948fb91bfd4afe60092bf20423a648cb92831ce6329c9018e4521b2316c75c8b99242a47ec6648dd918ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x49f66e68e8f1bfa332493e8dd89b9b48546ff90211b224a0456c8cc918ba3b1c92d8c851ce633a477484431cb237349798dff1b9a2e045948ec7190a33a42218e591ce6329c92d8c5d189e48548108d911992376465e8dcd1d8e39cc92d8ee92042364462e90c31d324c2c7228c3321260aac62d8c5723463ae471d5093a41a15848e18d69251e3c34574909919ce424a65eccbd1d8e321467484431cb239cc65383dd24b63ba462e8c4f204236446648dd918663bd46198ec7190a33a42218e591ce6496c8108d9118ba4c7496b8d691e1a003473d8e571d8219041198e7d1b0e352a72bcc5d263a40846c88d6918663c345748ce721324b1a96bcec7190a33a42218e5925ae3b048e186410466402473e887f18ba496c7638e73263a40846c88e571f7618b473d8d871a954b5e6198e59204233246ec8f2b1b92391486c8e83200e13ac78782331cfa4b2c9428e6c9deb48342b088371d06391476091c30c8235a49478f0d046600343bb8ae9201239f470f8e7b19ce32cc77a8e4b1b6e102c6508d871e7234a47838eef25ad32f6651931b175a4b840d68ca1241a377c1ad8d71197a3a0c7228ec10c8208cc73e927b238630bc786800d1cf6361c6a552f3a0a6414486c90d31c8a20dc2758ec1241a470c3208c2f04663a6473e92d50a5e328498d8ca31b0e4a14979527b92122a0c6ff91b91f120cec0dc8e0321e54b5e6d78e0b1a6a3f42963ce4521b2401c6648dd91d0634fc6b490211b2237246c3928522ea2d449638e6c9b9b3b1c6428ce9088639647398ca71506496c7748c5d189e48546ff90211b224a0456c8dfd200e414c86c90d31c8a2d6c76086411a7e08cc8048dcd1d8e496c6fe900721b239147608641046640247aa8e73194e0f746428ce90886317462790211b224c2c61992d70906087c9068ec3263a49ec3488ecb1672470c7e68c2918363fec30882411c3e379c6f9862d18923d2c7dd8e0b085a25946d7835b21a2373c65086eb1a4a06ec8de52d79d8e496c6fe900721b239149858c332502434c69f90211ce63ba46c88c5d25ae326c763925b1bfa401c86c8e451d821904119930b201239cc65384d1190a33a422190211b22317498e90831bfa401c86c8e451d821904119930b20124a0456c90d316822cfc7748bed1b0e32ac6198d3f204236446b69237257249ea841d1c31ad2420c973824d0616467470552d7a41a0c3c8e18d69251e3c34574909919ce4b5a6e6ce7d1b9a4b6c763925b1bfa401c86c8e451d82190411990091ce6329c5418c8519d2110c6ff90211b2231746198fb3241a0ed418785f12392470c761928f1e1a1a4400687771c3e3bd47fd840b1df2328296dcec724b637f480390d91c8a3b043208233201234fc8108b5b1ce6329c4848a83190a33a42218c5d189e37fc6c892db1d8e496c6fe900721b2391476086410466402469f902116ba39cc6538a09190a33a42218c5d189e36446198fb3241a0c3c8e18d69251e3c34006877715d2387c6f38ce71dea102c6508d871e72476c8ba8dd31b5e42347ca52db99464c6c5d68b8325c232849068ddf06b64b6c8e191b91f124b8c879833b1bee2cbc7014dcd99464c6c5c192e1194248346ef835b1ae24b6c8e191b925c643cc6fb8fbb1a323484610862d1e86392c75382af152e439277acc331d8e39cc92d8c5d1dea37347564cb38bca2a5c9244fb39d8e496c6fe900721b2391476086410466402473990211b2231746228c4310fe4c7484191c31cae3eec3168e7b1b0e3eca72bcc5d24b63b1c739931d18663214674844306164b8c64f8dd305b600ac72b8ca0a33b490c6e953138dbe483a64dcec724b637f480390d91c8a3b043208233261630cc804928121a62d0459f8c8519d2110c73990211b22317464d928115b237f480390d316822fb459f8b2b20062cbc763925b21b239149858c331a7e3ba473990211b22317498e93131c8a3b043208233261640247748fcd246e149c7255313a38635a47868ae92132339c96b4c9ba41a0c3c8e18d69251e3c3400687771c3e326c8228de725022b6469f902116b22d6c5a08b3f1d8e39cc653881f112e317492d8c4f1bfe36445f68b6d16d62cbc595912b20064c4c6608dcf1efe056458e82109937326c3488ec29f9b317492d8ec71ce64c7469f8c8519d2110c8108d9124f61a447e6830b25c6327c6e9896500563d2c6508df306b6467290ad281199248546ff90211b224a0456c8cc918ba3b1c92d8c851ce633a477484431cb232cc7638c8519d2110c72c902125022b6466492bf240a4afc6198ec7190a33a42218e591ce6317492d8c4f1b4e37fc8108d91250233246ec8c5b1b4a2c9c620928f1ad22ce4006877715d2387c6f3909919ce382484e8d3f1f9e496c7638c85204236446198b2718ba39cc9478b391a7e2ba467390991ad233a42218e591b9220dc9068d8714fa3ebc5a88e7d22a608cc8a786411d82391473690d9200e4a127e7ce831c8a3b043208233201239f40ab8a7d00f2483477a8ec31982374c6e78c6f211a20c47fa8fcf1b0e20fc3a5892f183645547d78c2b154e1bdc6a491089b4b30cc7638c8519d2110c72c8e7324b631746d38dff204236449408c5b1bfa401c86c90d31c8a2d7476086411ae634fc11990091cfa055c53e920d061e3abc9478d69167200343bb8ae91c3e) (ReplayFast.packedGroup 6 0x48aa92acf03180233249518e292442434c9319050a26f2bb489b52ab90623e528aacea722a94c565d59314a5bf0a7c87752cd9a660d041f69124a3172df46f850ab9afe31b48df4f8590ba19bc7904bc79622469a78cc1d11e194ba669d8ba911f24a2609b9124999b1dec8d351a187da33e42958d3b1d994a9e6b690e0a38b19ac585c43f1ef5319665f8c651f4142d60ee9268a57b16446b88fa0a2df062c8b751a7975234cc8d35271928649c2884cb7d068237c26a4cd6b0e4e3c327fdcc6f1ff545563c38fa0a2f330bc8bc4be99dca2fa2584cdd9164e38f486b4e119c5e39cc3264dc59b8a435c6058c091bb22c1c7088b0496072d0486b8dd9244d391e8658c591d7146065f58e13160a46a475892c899ab369c784d0211b2230d46b38c411802321438e8bf719a608046f68f091e1a33547974e75973247ec95f8c0e9c7f3d5c76c8c0f18ae38fa805cf572016303c73a8ed899b72b64781cee91e053d5e7ab8f552012336c7239180960f2c1c5818b0921bd3f365f58e131f99432686483f4a3672e648d94fcf968245b68b68f3e964f381c72f8f0e9b4b255c75c5205a1964afc326851519454afe86a90cb1bef314c75c52e39ac638b277cc7a31de949ae5d8926aa3932d9c0b68bad181a3ece81482251ea54b6e5d88bcd22654b1e2c392151e1631ec963519d9e1634d46e59215095e3d1a792cbf701a23c92957cddd18a13c966b38c370e3a4bd47928dff1bf213cc95751c79a32471a744cb291d114b9e4208ee699db349467690f700563b6a6abc6af1aad4a0661a92809d6b35b475a52819ad24a0454b92b99d4e22e4777513f9a3244fa7d3cc2f1f4d48de7038cc69c1b38346654eb79666357c75b4cab895e463a7e3cb5b1eb138ce7198fc69f5b06647424e0d9c1a435a607cc0f1eaa40245f58e13160a3eb48d4508397622f442344c9b975e40a28deca891ea53d2e5be8d21127e43c2624ce191c7949c65d68b8324e1488e5c0812924453f368d48b04a3fb2eb43f091fca427261484a92130c923e2293dd1a9160940c68188e578de63d1a861c0151bd637e470e81bd21854b5e7b58e7c9deb2eb43318f88a34703141849072a127198c7c350e39ada35147128e4f210e438c7de88a322713a661d485e11db5430e0189012997b270c7bb52f3985a4392886cb81127e356627590f09f5b3ac49644d039d624b227d3cd691e113bee60d8a831b9e46e46615193977a464a63fc4eb1f7130463b28e72a4a349447615195868246526f8cd1b1be14c0e5e18bbf260537c64f08f52a27f10546f8913e9f8b2ffc7e24c0f8dfe110c72c93011cd2303c6088b05235231fc72f8640a35346a45848e10a603451c7228ec11cbe190263fcc071cd22d0c76092cb9c8a3cfa913cc05180646a45824f3f9e7e3762905c6d524154abe5748f2ea5eb359c97a52858262337a60dcca71ce54b5641881591ed94bd697a9156a03b439497ac34d18a1487673d8fb6a42b372c0158f0aa5f3149c25590049f233e44006518d9d624634665512d9a0244b2964cdd9231b463486b5281952e455a93ecd41049a3eba963c1bb1d7537f684a85469d7f329c17787651d223b347768d351d7e31f4650521797662ee48154f2b8376373a959cd6d256537368788df18f1e43ca8d4d1a91c212fa68d48be8a30338348bb515da2ba2d0c8c04c85990a301c67484431cb237c47228dcd1d8219048678232990b373493f8ec7190a33a42218e591b9a33246ec8f2b1d0639147608641219e08ca8fdd1fb18b6315c90b4e6fa3f6316c62b81371cdd3cae8108ec7190a33a42218e591ce6496c6e68d911e56332462e90cf046619047608e4521b2401c8288dfd09d620dc787920d1ad24bec6178f0d15d2426467392c69b9b40846e6927d1b9a40843b38ec724b637346f88e451d8219041198c8519d2110c72c8e731bfe40846c8928118ba37f480390d3124e04348e1920d25924be47638e452042249c8e18c2f021a48345a08b3f1d8219041198c8519d2110c72c8e73194e05b47748dff242a3b8c73e921d1b0e498c97a52f9a616328c73e931b175a4be480e92d4a4fb3a3c3b38dfca42b396453e8ee31cf937c68108cc91bb2436474190070baa37f26e6d281199237346f88dff1b9a3a3c6fe8b29242a47ec8058cc91bb2317493e928b1836373493e928b1d1e37f490a902119923764619928525624a8c74192af1992376461992a31d064b2c91352af9d9215848b08d691c5248846598ee91c96090c1aa825ca50b3a3c6fe8cc91bb23914741902109d645846198e8f1b9235a465992851cd9306e60d9203258a39249588e8524de2eb40d684d112124abc63f8dff2042364441b84eb1d9245846c39301185e352c7548b3898ff3a0c63f887f204236449138d6d152e45d477d8d4a983737fc5c08b291d1e40846c891fb199237646e48e3d18b6315c722914d1d06301c5ad8b57106e13ac73491611eaa30bc6b490090466190460d8ec91ce6328c6538bad035a1c2c4848d87250a39b48a792491c3236dc718833b056a3ae47018cd11f4e33fc6819028983735a46178d3f1ae637fc8108d9118ae21fc9648b39001a1ddc5748ecb2132339c7048e5b0a863efc7e08fbb18360c2c64f912f0af23eb411d8c991ab235348868e410cce4122913cee91c5248847258243244d)) (q (ReplayFast.packedGroup 6 0x311462d8c4318ae46d459791c91c8a43648548ce920a2005484d8e8b1e0e3dac37b8fe0a39349fc6ff8c5d18b6315c90192b11c9249bc8e48f56a55b33646cd92a1088639648108d911b92332462e925b1d8e306c7398909189e4ab46518b8b23723bec7368ee923a23b0486c90a9241a19048288233201237fc8678c3124e24bb476191991cf93bee763925b18ba39cc62791b91716306c4848a8302da348487992d91ea63bec6608bab1ef6292c6ff52d998b6315c96c4efb9716306c54191b921e624246e78efb17ca3dc46f452ad9d8e39cc92d8cd918ba4ab45e79163247a32825e7ccd9255a34847638c1b150639cc92d8d8718ba2f3c606907f24b63b1c7398c5d181a2eec6e98c6f1afa2e146908b67187e306c0b68d2d2542110c62d8c571bfe498c7298e711d5a248c6db840b19ae3d4c1128eb91c763d845b38ec718362c7c6d590291c8a2ebc64a4f619ec22e9469d90291c162c34804931f1c5d3d8662b8c5b1d8e306c0b68eb91c76335c5b392a108863964915825d1ec212ac5d78cc4a0ff48348b28cc31bfd2f3e9568c5d24b63b1c7398cd9247a3282606cb851a422d9c62e925b1d8e39cc6278c1b1a5a373c660923f1b6e30345e78bcd20fd30365c28ec718362a0c69090f302da3d4c05c8dfea0ff3d84591cb23163e40a27b0cec718362d9c915816d19ae316c62b825d1622449475c8e3aa47f30fc93182db1ca63fda91ecec7183605b46908b85247a3d4c5418c5b18ae37fc05c8eb921e638ec01581bb1e754ab661f8ec71ce633646cd8d871992317462d8c571dd24ab48e890d921524834828923f24c633a48588e530efe00547458d4b1ec23ab47fb8c6f05b641fa91fcd7106b630fc8108d9119d248fc00a4cd99b0e372466c8c0d19b2361c66492d71b0e3e9a96bd1611d5e4b2478782331bfe40846c88c3f17ee334c00a8e8b25ae496c7638ec11c8a39cc95084431cb231748e78b7d204236445fb8cd3002a339c7638ec11c8a436480392951b56306c0b692a1088639646e48e3d19922fb46f88f1b1c3241446b291750dee32328e7cca123ae433a606ce6d1f4e470a8b1cc4f10821f4c8b152d7a542110c72c8c45188636dc98992d6991b4be473e51d796fa3b1c60d816d18b6315c694923d19ae3ae47178e3b259b2ebc9664fa7987e498c6f68c3f2042364462e8fa71fce37fc27991d721d9498e8108d9104022fdc66951d7833202746434fa79ca6310461f90211b2231745788f2d1e1a43b46a78579190e2fdc6378ffb0366412266ccc5d19b2361c95084431cb237246648fa71862475c6c392631c8a31749018e4924de24240b68c5718b632349588c0d170e40846c88dff24fe37c45d691cf1e864a2c59987e1001a38c47b28b62a3af30c495084431cb233245f68eaf1d82391496490d91b564a54787900725f208cc73e8bf723693e9e7368ee921b236ac94a8ec12386190461d823319d208047938fa723ae41447718e7c99b33a1465191971d8e45849628e451876492c6c392629f4f37b461d90211b2231747d34e8f9d1e4a2c255852719b238bc7348e451eaa402411986411d8132365fb8ec724b63b04320823318ba39cc6278c1b121205b45c38d872542110c72c90211b22334c8da82011cba39f46f68b331e8637c46f48bad0fc247f47188dc117b243b42bc8dcea4c740846c88cc918ba43646d5929524c6414467482011e4e37b47d3cb391f4e321c5fb8d3f191a4442674d0211b222fdc66951cf97ee46d28ebcbf7236b361c8108d91188a316c6218c5719a63c4c00a8e8b21363dac2998fe09cbb4a842218e591b92316c62b8e5d18b6315c8da8137241e492a72ed28b1cfa08cc3208ec125b239b28e8cdc91cda3ba48e18e11a0424c8466452f798b6315c97b4c959d82190464a8232a62325a470f8e5b0c5a4c4479051bf9afa31bc8df523d98b6315c1a0920ea627316c62b93129c5f36ac94a825c980f301c5cc8e2f239a48f47084e39980e38bc70891eb1c72329a767cc071c2146568ca8f56981b30347ab4ce399c63d5a8efcc0723be38bc3268e73239a3b3c8e88e5d16f6329c0ee91d71a6e44944328ca1189e2eec6e781371946210475c8a6d0be61b7c6db91cf184633a46308e630de640cc2f091cb1ade47547128df9199e001c5748e3d23b2381a8e5d1cb23a635ac8e191e0a403301c90051e9980e1bfc73191e92195402e6038e5c99a333447ab4e859d0a402a8a4d1492015336e66d9052a007336c8014f039e06434a774cee91c95321e6038c86a02f301c80b501b980e406a80ccc07203141fe603907ea09f301c8274e35980e38d2982cc071c5d3926724900a9cd3301c73452a1980e33a294accc9167e3cfa6d5ccc916823cfa8dacdfb0922328a91cc5b708d132566038ce90886396486752ad9dd233248108dc918ba39b4725924b2406470c98e920d26430c3c79f52ed975a4bb27d6d00b194e3eb4773510ba01639246fa8e85261a32828c9d28f033202748c9525da016317460d91971d8e39248b0926f1c8a42a294fd089253d4b4e6038ce9088639646ff92e1219d3dc65d68f7aa2cf2ef45e09166a04f301c67484431cb237fc98d90cea1134084664810d1e7d42a68108cc9124e3cfa915cb31166a40aa965ccc92042062c08691c32595492e7748cc91bb237247368e4b2496) (q (ReplayFast.packedGroup 6 0x36ac72292031d8219041198c5d1c9249bc2688b25163e4a842218e592042364410a90e10f1237e489580151b62334c8678da713fa267a97ccca325d23ae471d5259a2d23b04734925899b333646008c8497db14ac7ca52d99802321270acc011909397662e925b1d8e39cc62791b925d9492e7e88eb91a6638ea66cd2a10886372462e8cd91b4e492c92d8ec7183639cc4848c4f1bfe397407684c7089e48346518d1125c24b4c67782331d8619043d18ec11c2a4b647364e5d9cba4a842218e591b922fb466290cf046619047608e451cda43646d5929525f1397662d8c57249639745d78eb91c7539769258cd91d8e39746518819241a18c46188dff18ba496c7398c4f183628242688e491b4e4a842218e59204236446e48cc919a22db45be8e6d1dd2474476090d92112464c320905104662ce480490cf1cfa1ddc7618de71ea2382c7ad8d411942476c35c8f391982374c6e7908d255533469258c5b18ae334495084431cb237245f69283249633647638e5d194620649068631186237fc62e925b1ce6313c66492c91836134444b8e491df2369c95084431cb240846c88dc923ae492c66c8819241a18c46188dff1d8e306c177881f09a239cc62e925b1c92369c9508443204236446e48cc903ba3bec98992f7174239b477491d119423b0486c90891ad637d46e3864120a23c3475582331eb61ddc80490451d86382c711852b23423b342348f3f1c5e33ec597899122563dfc6258bc91e753bee0ee8cff24963b1c60d8e7324b6372462e8bed226e49a46868d0f1a6634dc5918ca11e763bec925925b1d8e39cc62e8c1b03ba49a469b8dd318de34cc6509163226e336440c920d186213440788ef91b4e4a8422190211b22276c46884691efa2cac58d8e2f1c8a470c7608d6b0c823c34119877720124a640488e0a9df73bec9258cd9103248343188dff1d8e306c6d392a1088633247618e0b1062056496e8a09103e05b47a982250fd240a47c58f6d15921a3c7ca52dd9dd2474486c90891ad6371c96e90509df7402411986411d82391473690d9252a3bea8ebce7d1d2e08cc76186411e1e3b048c98e451cda436484491d720a232846b48b391b8e1ddc75590451eb6382c2958aed08d23cfc5b58b2f165634fc5ac8b5b1c5e44ac0e68c4b042231ec0ac8dcea507331486782330c823b047228e6d21b236ac94a92f899a33ae471d4f518a563d4297cd00725f139766ff8c5d2496496c7638e73189e306c4848cd91b4e4a842218c5b18ae36ec5c18e5d19a2492c62d8c5717523ae471d4cd19c623e1c67087a31a22373c75c920d198238ec1338bcd1d863a5c85a8cee9df7401c97c524b9992492c77d8d2719b23be468a8d291a3633449418f55201208cc3208ec11c8a43648288dc91c7a386460d8909229a328c7398c1122c230ec8108d911bfe49fc5998ae919ce3a3c0768c5d089e3cdc5af8ca124e249dc73a4e8f9d1e492a668d14d22c230ec62d8cd11bf64a2c07685212476338a668d197229a458461d90211b22332462e8cd122c248745c38da712123a3c2278b5f1bfe494c93f521d98ba465c7248dc91c7a33242c3914924de3c2c7348e451eaa436480490510466190470c8c3b204236445998ae919ce3cdc7474cd19d0a442c9628ca11e1a391457490d919ce41447478f37a042364429086f722e93bee66c8ef9249645348b08c3b16ce369c62e8c5b1df6492c6d08e8e9df74a2c076844f0a422d7c6ff927f16fa3bec9258b7d204236446648c4518b6310c62b8c1b18224a0c65189091eaa1e8c9388bad201237047188f37046636dc3208eb91d823344722927721b2422490e4efba32e338c724923b1df6465c5be8b6718ba316c65392c502da39147a98cd7044a38bc8668b11161a38fc5d792691a1e40a277dce850f462eb471889090d66288c04b926f1c4e39147a98cd7044a38bc5cd8b11161a44cc8cacd0f19bd48ee8cb90211b22332462e8c4518b6310c62b8db724763a149628e45232a4364844910b194248766b590511e1a1bdc90e800ca29b131c7474ef999b2372477c8e11229a39b477d8ed5098e3a3a76accd91df238446e4914d1cda2e1469090211992317476a8cd91df238446e4914d1cda3bec0768e8e9dab3b248fd8c1b1ce6328c5418c4f237243cc5ad8f3e9df73b1c9068efb1032328a8a6ce111b4e4534763920d1d82206407682670c8237fc651823316fe3b5277cccd92542110c72c8c5d1c8a3ba49018d21170a3924937816d15063be47638efb1d82328c3208819098e08cc6ff920d1cfa48bc98992ac9df331749018e4924de24245c292b1258a3a3c07684c7089e3b247428b5f1bfe49fc4238ef8a55b43cc05c8f5299b33364956924b24aa2fdc8da8cd9255a492c6c38e8f2042364461f8cd3002a3a2c6228c5b1886315c9048f131ed636bc4b98aa71b6e480493f92e516be45f47228e111d92306c89b8eb919a1495685492551c8942a666490d9215241428bed02118ba316c90192b11c92338c937878f0a5617c4504917d1f2a247c71a51b5a55a33646c390211b22332462e91b51d0a328c8cb92c51c8a436470890a920a23b248e48d4b10fe12e46f5909b18623c4a84dcc2119d14726747924aa29b45347348f55201208cc3208ec0a36b4ab49258e8f18623364956924b170a34846968d871992) (ReplayFast.packedGroup 6 0x3b0472292f1194235bc6ef92912042332484e92a10886396486782330c823b047228c01190a36ac6b992e119b230b49648c1b12122a0c6c88c5b18ae3c9c7538f5f24be3c3c7928cc525d64aec95084431b4e216c93952bba57649445d4920ea5773c9c5c18cd9185a351495084432042364495d8fe91d860e943d18c2b16f638c2948c8b9001a4b3c78790a911524a4298cd20d2372433c11951b99802321466492c919b240846c886411d82391494f8e1117ba3c3a978d0211992427495084431cb2433c11986411d82391479f8b5b180232146d592e1170633646168c5d1ce6313c9648d9125e246e498c8f0f1b4e4bec79292cf198a003442d8f2723363b0a939d2bb1d8549465c18da704ce494294fd29f19914b8693f909d970631747398c4f25f233648108d911992427497092b11c8a436494a92d924e6328479f8b5b237245845ee90511e4a3b8c9454f2599b2359c5fb8c2d2042364438e8f250802176c7c88f2ea373306c54191b9261734948795273a5b2427497092b11c8a33646168e7324e64a2c3f0909d25c239cc66c8c2d2562391496c927325164a5486c8bad17064be48108d9119924c2c62e8e73189e306c48491b91c2239bc7c3530ba2c22f747719050a4e733646b790211b22317449b871d24e6438437b8ea7215200348b0930d259d427696c909d261636ac5d68b8319b230b460d89091ce640846c88c5d01da350c38e92250a5e334c650877f263637cc9588b631c8a38c48548cd522c142769858dab19b230b460d89091ce631746228c431b6e4274650931b075649c45af8ab925b202cc38e90011ed5427666c8d6f0a5e49cc38e8c0119094c2e6d58cd9185a39cc6dd90211b2231749858c411ace4bec967800d0eee2ba484e8e5b1c524a2c9698db7149a3b1465052d39c524a2c3f08cd9204236446168c5d1ce64c2c97d92cf001a3d946208dab175a2e0c6278c1b121236ec6a28c571c6233846dc87a31b9e4b4c63d89651fc63d741d28c2a9c534b646dd8dab2616310466c8d6718ba39cc97d90211b2230b4967800d0eee2ba484e8e5b263632847628db71eca3c9c5d68b83189e306c48492a1088638a466c8c2d2542110c8108d911b4e250c3f0919b184938a67148e3119c23a5c6dc87a31b9e3b0c1338c469d8b3a9c66c8c2d1a8a315c62891f50cce41247f18c7b1afa3e8c7628fa0a577336461690211b22466c96c530b9706336462e8e73189e33249648c1b12122a0c6dd92a1088640846c8930b237249c495d8bad17064c6c692928b21e61f8452692e4a577328495d92ed1cba391474b8e15215233ac76152bb99b240846c892b116be391470a90a919d7099c1ad8ceaa5cb06e4718530ba2c23c3c985823296432a5c95352d397064a842218b5f1d8638a474b4dab98022fdc642530ba542110c72c930b1cf94bb695084431cb23b048e186411cba4a5a714ce2925d9311e6228c471b5538a65d68c5d1ce6313c60d89091b764bac6708e291b9e2f346604e2998b6315c85a920ea5d7316c62b92ea9b5725947f752e1a5c2483264dccff19354be660092f8a497347c92552f9a5f232145fb8dab1c8a38a47638ec10c8208cc95084431cb2433c9698dab1c8a480c7148ec71d82190411992a1088639648678dff190a402462e8e73189e3924937881f09a22c945908b1f25ca369c40c863125764832972cdab1c8a480c7148ec10c8208cc95084431cb2433c97c8c8517ee402462e8e4924de13445928b1f2042364462d8c5725ca3b0c6a18e7d043e3392969cca326164b4c73e920d01da350a95dcec32576330496a8dce99cb3ae471d8baf03ba192a6a1ccd9186e40846c88d42a5f332145fb8cd9186e36ac72292031c523b1c7608641046639cc95084431cb240846c88c5d188a310c97c8ca119ca39f438e90271946131c2f28de399a6378c7b54ce59b563914760864104664a842218e59219e36ac7228e291d8e480c7398c5d25f2328497b8e4924de316c62b91d11d7238ea8e8cd33216932ce66c8d6d186e131c65952f999922d047818dab1c8a38a497c905123a233948ff92cb2419474695084431cb236ac7228e291d8219041198c8523a239f45fb8cd11a224c2c8108d910c624b92688cc8519a24a842218e591b5639149018cc91c523b1c76086410466474473e8b411e064be48288cd91ade2fdc6b98c37201239cc62e8e4924de13445928b1f1a8a40846c88ec3043e344465182151b8e36ac7228e291d8e32148e88cd12542110c9018ec10c8208cc8048ec31cb239f410f8f5518ba39cc6278e4924de207c2688b2516422c7c3ce88b32485371e90692cb1b8e3c346fc800d18a237fc95d86671ba631bc61552439c164344921827b19823dbc50e8dce9a234a842218dab1c8a480c7148ec10c8208cc8048e591cfa3174724926f18b6315c688920d0f3a382c9748eb91c7534465d692a1088636ac72292031c523b1c7608641046640247618e591cfa087c62e8e73189e39249378c5b18ae34448fb920ea3a333646b78c371b5639147148ec71d821904119871d126e14bc924920d098e4b4c6514cd19b563914760864104664a842218e59219d4be66428dab1c8a480c7148ec71d821904119900918ba39249378cd92542110c72c8c5b18ae22a437b8d3f02aa39f470592f919b235bc6428bf7186e)))) (q (q (ReplayFast.packedGroup 6 0x30b46ff90211b2231748fd8cd91f4e22a46168dff204236446d58d3f1ebe1e247128df91966379c822912b06a2005410a91711eb63f94625831718de3fd2659cfa71a7e36ac6008d7319b222a46598d6d185a37fc6a290211b221e241ed8ea71bf23a3489590771be641ec45c83c3002a498c93a917516a23f948a98a4f09e60c5c1d290e91f3a412404884530ace327c825838119e13d7e6d58d7319b23e9c4548c2d1bfe35148108d9119724a9c7af866715e241240c891c0a3f720647a79263145226946434fa799b230b48108d911f4e47ec9068e45256242c48e19247259e4c3c0068ea72442361c62e92031d8e39cc6278cd91ace392493783dd185a40846c8914f21c23ce47a15221a442457497c8ee2a41b3e9c66c92f91992436494a929f20a2483486892471dc64a2a8fdcc5d23f64ac48588f2d238547ee722929f1d92434473991fb251d42c68108cc9061e062c968cf0320a13e9e7d392d12406496c85852d1a5a2206466c8c2d1b0e498c729921f1f4e33248e88e691b0e3e9c62e8e4924ba0f741778cc92592206497c8cd92542110c72c9021151e108c1158ce91d8e39cc40c927f19b230b495084432042364462e91c31d821904119900924f21b4c7f38f271bd618b48cf85e5042a4c3c65092f70c163fc47e08db100923d2293cc81924f2336461690211b2231746d58cd30efe3c9c6f5907b0c5a467c6268db7042a374c87c8ca099d3391494a90a919d23b8c78785e5252d33a666c8c2d18ba33a4931923f1bd6394c80c8c6f1d59474682890d91c8a31747348ec71ce6392492e927f19b2316c62b8db70bca08549878ca123a23ae471d521fa33e37ac90f4f55a0a22cfc781cc011e0539a66c38fa71032336461692f9204236448b090a91c8a45746d5922119a63b8c6f5928b0bca467a8aeccc922ba39a47aa900904661904760521f99b230b46ff90211b22487a8facc2d1ac247d28cfccd9185a31741a88ead1fee31bc16d9018a4f3336461690211b2249e292eccc924de49748cf4fa79032361c7d34c4da042364463d8c4ca4ff37fc8cc92a108863964664927f219e3b1c1198ca30c824b247608e45190a4b6493f8ec724b64a842218e59219e08cc3208ec11c8a31747398c4f19924b2460d83dd2332328c66c8c2d204236446e48e3d1906131c40c8cc5241a384494f8f0f115245cc8a7800d1c323a9c79c92a6990749fc76392a10886396486782330c823b047228cc9259246646518c8321523c3c6c38fa6990b32148dc920d1032320c8548f0f1b0e3e9a79ccdb7042a328479c924a990749fc763925b2542110c72c90cf046619047608e4519924b248cc8ca31ce637fc66c90211b2231746b688a91e9e3e9c98e8f0f1c224832987d2a10886396473e930ea1a34ac490690b0a5df12bc97752b198b64ac297bd2a1088639649018ec71d8219041198e7d1ce6317465092f71a4a40247aa8e4924de0f748688027190643e46604c8398ba480c724926f07ba4a842218e591d8e39cc7608c4f194219046e782330376402473e8f5525ee320a87cc02b21f14ac6671920d25614b16901919918ba328c7428ec72589492e35c8c5b18ae492a7a4cf491c1546668cc909d24b649fa8ccd2d9213a46646008f08a33347ec9018e4524b632bc6ff4f09a13a496c784928b23322eb49018e45232e306c484881f199237648108e8316b22d745ee82671bfe2d7c5c187a31f1600bc7184bdda04233246ec92031c8a3a0c5ab8b5b1b56496c5e28e691eaa40241198641232e306c3858bb519b2372471e8bdd1e3a364c157922497bb33249018e4524b63c24945929521b24be47719050a44b32c470c4f0999b230dc9018e4524b640846c880ed1b563c248b092252151466666c8c37213a480c722925b204236446d386630fc2250c73a928b16be46648548f0922c142c672290b0a2e7336461690211b22359c0d38f2ea16342a48b04c4586523e5284ed09d1d8e31747248dbb25f233648108d91180232146ff927f17062eb462290b10cc632bc722926f244224247c3917322c22f7479292a31dc64a2a858cc45213a3b1c93f8bad1bfe30046428b4b18ba39246648dd920423b248588da725fe099c07689090d66288c04b8b5f251649bc836905720ba1e8c7228e8316b22d747c58991173638bc0ee8b2b227611a469b8d3b21fd42c684e8ec91b0e42c2657cc01190a33648108d91253e38445ee9160a163311484e8ec724fe2eb46ff8b8319b230046428c371b5631747248dbb2042364462d8c5719a6498c3bf8af1002a3a346f690b120ee37cc6738caf16c645848b58c4519b230046428c371b5642747638c5d1c9240846c892251a8642a46d784390a5e391492c9200a2d74a2c3f08e31121249bc72290a9254e3c748b58ed6a4b349649378d251a6a04641ee8fd0988b33646008c85186e36ac84e8ec7204236446228c431b6e3f6c945871d1bc642747638dff180232147ed928b1e4a458466c871d1b6e49fc61b8c5d1c924b2c7088847254639146b6926f24922424227927116bd378e76480ed1bc54a8e6008cc9253e414472292a31e05427684e8dfe995f33646b38c01190a35cc61690211b2232bc967509da542110c72c909d25c24c6484e8cef1802321484e8cd9185a33249648e732542110c72c90211b22317486782330c82) (q (ReplayFast.packedGroup 6 0x47e48558edb1c4e22348fd8f0b22923b3c2218e591cbe19047608b4b24ae3c5c7638c5d1d0e3a1494f8f55130a3a648658dc117963b9c6be9095181e05b465391f921563b6c5e58ee718ba3a1c7428c6f1eaa26148a48e99219637042c38e27111a47ec7858d7d0b820c2c89850959f420d6c6644c5d98ba303c5bf8edb0246389c44690f51986348c68a816d194e47e48558bcb1dce161c8fd8f0b1afa3d5404b9095061e2d7486582911dc610fc81f8dbd19da36dc7bd8ba9205d3b8e742830b246931765a5925699db3e8c3c3901f98ae309a91acc57052235f465391491d9e110c72c8e5f0c823b0494f8cc9262e0d6c91a4edb98ae303c0b68ca723f2452476784431cb2397c3208ec11eaa42ac713888d130a3aec76d901f1bfe33b462e8bd1238e3b8c0b68ca723f245244c28edb18ba2f545e88dff16fe42ac713888d02ce34b490d8c57181e37fc713888d02da329c8fc9149130a3b6c62e8bd1238e2f545e99321203e3b3c2218e591cbe19047608ced16fe42ac75d8e4521b23d5404b9095127e3804865928518ae0c6c72f864123f20d6c9458db71f0e39cc81789d5225248dc47590cf1d614a16828904ca437495c5a98b5521ea486c68492849dc73a14420929f1696495c927830f1992432c1ad928ba09a4a6e62b8dd921ae38f470c812b1e42309c3c34c5d9bfe2dfc0b68ca723f245244c28edb2156389c44690c11696495c49f8b7118ba315c6078b4b24ae05b465391f922923b3c2218e591cbe19047609321203e33b476390ab1d763d54420929f25360c3c27590cb19920d6c76e82db1ce617cc79087871d4e387c8ea8ff71cda206497c529b9696315c607816d194e3d544c291f92292495c713888d1bfe493c74c90cb16fe24fc8788ced21563aec80f8ecf0886396472f86411d82338c1ad8e7318ae4a7c4208ca722923b3c2218e591cbe19048fc90ab0b0e17cc79087871d4e4a6c6674c5d9d0a3a1c5d59036a5f3435c94acdd917d1332672290d920a24132671ce4521b2451294fcca7092a39ca624cc4921ad32be6198ff496e334345e690f299db37fc5bf816d194e47e48a489851db642ac713888d0b0e42540b38d2d258e3c2c8e38d251a6233b459a90f316b6495c5a78b531a262dc481d525798ae05b465391491d9e110c72c8e5f0c823b04722912f130a36ac8384ec79ae235bc8b6cccb1cda435a80fcb4b18ae05b48978ca722923b3c2218e591c4e22348608dff1e2e407c8b68b069b572cfc6d55321a09a315c607816d194e47e48a48ecf0886396472f86411d8239146908b851eaa42ac9908c5702da329c8a48ecf0886396472f86411d8239147635321a1964c8492b4ec9852235f46b8835b18c94b166538c531ce53b1e713888d21b23cfc7638c5702da329c61388b91a422e148fc90ab1c4e22346c88b5b124e43cc8a292c71ae20d6c6c391749d8f3d2c6ff512f98ae329c8a48ecf088639647e78ee49b573cfc58351f9981e2e648f7cf5523de39ca62dca7d18b542ae8558e48a33331ec63e8ebb1c9142ae62c8e729e0b2efc8ed8ca71d9d325e5c88b970ac943366039135977e2f0c91451b398de066461e8eaca043408462c8d0123662e6465091691d9d34066078c5918a638ec8058dd11ea93f167908fa10a0e35447e2518f985e316425d904f18de06647fa4c9d97d246a41aa824319394a965a192a49e9f37fc6b68f4e995b366c6dd8cac99572ef45df8caa9d6f30bc14f8eb69d233a445df918e99c32e0c6dd8ce0a007375480150a19a660774850513f96fe44fa983cd6d186e4c1a802cdd52009489e5a39226a273340489c51179a02445a891cbb922452cd659a9134a25b2ff48964da397ea368a6d4cb95176e36a2651d02119464332739d0211ce6433296ccca30c993d56739864ca5373b0494d531186364c428dfc7d3237d466e618919aa57b35fc95e52b3986e4aca7f5cb831fd5482e062920a9e3330ec78c52239652488a960c93525814a1e2029286a3ab30b48ea51c796fe471a8c9d1930ec94b3e61a92cea5eb30d497a4b33985e2cca98bc7d3262d45167aa9144a2bf366c8af5157986a455a7aacf55160d437e77290dea09b3b949134c5b98ae1bdc4208c8118b6308c63682db1fee18444b4904d1cb64b6262dcc571ae21bdc4208c8118b6325c7828c3321554b662f98f20992f210412081e31ff2325c7904c5b908229b42f98ff91c423c827d3c6df21693c0e781900699b34c447fb4def97f62ff46f74df7a60a37dc805520f981e315462c920ea39b4c1432691cd1ba639ca5a8cd6d185a2d442ed8dfe96a332e43c48ea711722d4462b8bf117f6411a5a8cd3f16a13ad66dd8eb4a0433b64607cc0f18af315c8108d9119b235146ff8c2d1f4e316c96c919923f2176c1d28f231ae636ac69f8789225e44aa8fcccd918b64b644548fa7185a37fc6a290211b22315c6b98dab1a7e3f9495991f915e2199c8975199a3323e9c6518ec7258a39146ff8caf1d9144be185912f2091316e62d91991f4e328c9628e45253e338c66490d920a24b64763929525f231740768ee32515317662e91991f4e3a146518ec7232e33648108d91185a316c9628e45253e338c854916125f64b3c6f692d91b0e498a7d3cfa725b132ce2f28b209ebf2ba472d8fa0a3f734940dd8cc29f4f33647d388a91ada) (ReplayFast.packedGroup 6 0x2f0c77191451ba239f40a590049c8f44bc8a4810d1c8d2f0e58584431cb2397c3208ec11c8a43648b88e7d01a63792674cb0b0886396472f86411d82466a5f6cb0b088639646b58d6f164e331a723c09520e1484e6b78b0b088639643c380071d4e3b2c6678e3d164e30d497a840121dd311679c8bad1616110c6538f551b5e14bc30d872b2196382c7a2858d0cc63fac2958105218a31128e8cb0b0886396472f86411d82466a90fcca7243d438e73490e3248e4742871ce6921c6329c8fc91991e722eb465692131ae235f465391f923323ce45d68cad1616110c72c8e5f0c823b0437b8fa10f0e001c7538ecb1ce647547368cc71c8e2c9a909d2131e722eb465391f923322c2c2218e591eaa381c5938eb1201239f43f08ce1218a0ca48618daf06b601940aa90cb1e8a382c2c6810517d9484e71e9212a3a32c2c2218e591cbe1904760919aa32b363c7a05213a1ae376482650c39ae235f47d080071d9630bc3778b38995b048c6564e479b1e30bc7a08b38981f391c6074c5798ae430a7e7cc571f9d460662b9180a57f4afc6075205a40a303a584cc5716112c9e62b8b269a07315c681530198ae4c028c6cc57231947c662b91f0a3cb315c8f24c2798ae309a86ad0d5181d427e62b909e9d3f315c74f4dd798ae375a865d0cb181d397e62b8e5ea027315c80950ad98ae42b262fcc5718bd38ee71d8c0e9a7b315c69e4e2b98ae38aa823cc57208d2f5662b8b97172245446eb4eb198ae3ac2799cc571e65438e62b8ca723f2466421f8f39175a2c2c2218e591b824c3c7bd8649212e330c584904ca10f35148438bfd21c539a66078587194e47e485591991cd23c2c6ca843f1e722eb47aa925d17aa303c62b8587194e47e485591991cd23c2c5b3843f1e722eb458584431cb23d548a48dc1261e0a447bd90cb1446025c32486632426425c7a98cd7198608945848e6121be0fb489d8b2b23292f565ea8c5716ce10fc79c8bad194e47e458584431cb2397c3208ec11c8a4364803912f2292198c7f592131446025c7a98cd7044a398467491d097ab432c1ad8bd518ae2d9c79c8ca71446025c7138f5319ae08947308e7319d23b248f2800697ab38c47bd8da70fc23a1c5ea8c571e722c2c2218e591e662f0c8c88e7c99d32cac5888cdf1a1e44ea950ce3d1f39497662b8b0b0886396472f86411d82391486c8dd11c023792734cc57087e3ce45d68b0b0886396472f86411d82391486c9007225e19ac7bd8a23012e389c66b8e611a6644cc58891d19ba240126c4cca723f23624855512da25a412a90fc66f1ce5394e65387ef1ce53bf665391f921563a1c69292b121e63bf47bd525b92623e32624cc49199543766078ca723f2466458584431eaa4a3c68b8d351a66382c71d8a1518e24372947cd131f56296459a52e7994e47e497390aa9e5b21947304f5b9eb63f42868c291253145768df8ee69e732c2c2218e59219e45c2937c58d1ef5480e04d89cf1a663f42910c3411cc14c3e65391f921561aec3298ee6a48f329c4ea8e729def30bc16d91791dee3fd2702d1d51c0a3fd2858ce2520293a4e5d48d331ef63eac85f8096980330043778d691a7e2ccc74952b192b23982894cb772251483628a8e60a383315c58584431cb2397c3208ec11c8a4364803912f06aa090c8024e0198ae2c2c2218e591cbe19047608e4521b2401c897896b1c01327e5889004a2c3315c8b04f9da1ae43a66ec904ca2a7315c58584431cb2397c3208ec11c8a13ac62e508598ae300c6029084a4eb329c0de8e72a0f739cc83bc5f31dcd3a368a08b0498970c3c9274f5b9a6639828b8cc5717d6384c681927aa08b3e1c5d48e60a4c704dc7305161980a300c84252e78fa64b9a7d6cdbb194e47e4855809d1f5942a641b8e80a32f0d04907528598b2328a6fbd2851bed47be8f78c0ea50b303c5df91ee9cc3303c65392c51eaa38ea5e2cc57178a2e647608df71cc1380653090049617329c8a48ecea33739b486b8dd920994646076887f0cfa46428a2d0d922893796828904c9ba32cfc62e519198ae0c2c7dd8c270c59398673086409c931d948fc8e4897a7315c6e08db718fa31ec33789370a661d547399211189e373c5ec858d118e2f4c8c88dd11ad63c64856800c9ba3315c739900b088639646538909175a2c9c6638b871e6638c48048da712863b0c253830b1ba230a46f24dd198ae35f463e8dd09bcb3eec6f2919a9ba342b488d5191a322303a5e9c66f0eaa39cc80584431cb2329c48489371b6e2f0c33787551ce631ec63e9211189e373c6538909175a36dc5e987550cde39cc2998db718fa369c0d686631ba22f2463d8ca712122efc6db93051d3a373c75c8df70fde19bc5d78ced204219ac6ff8b83161537462218dd097a733846ff500b977e40bc8055211a422303a6e8ce73194e3ae46078c5717d238ec865913725923ac48048e0b12461ffc6e8521b98ae397a5eac30b0ffe37466be8fbb0a861ebc7659131184635225e1cc57175a2c9c6638b871c6206b45848be8977f1d945df8bc31ba231f46409228a05f1d9475c93051ba231f464090cc99db3a1496c8dd126093fb63b781ab1b463fb2771cc571d624b247e6509597822f2c74ccca71dce42aa62ecf3f2099495e79f904ca6434c846ff4edba3ea3862990cc0f18ae05b465393210b0e))) (q (ReplayFast.packedGroup 6 0x329c8fc90ab06360a447735077994e41dc7394e819bd64b9c94f8b0b0886396472f86411d823914740893f24ad3a067408d210a822dfc65391f91eaa42ac7f390f3248a432c8188f17171e39cc83b901f0f0d40c658584431cb2397c3208ec11c8a495a6f5cb0b0886396472f86411d8239142a08b7f1fce24fc92b4c499616110c72c8e5f0c8235c46b28c48a55f329c8fc90ab237e3ab49888ee69d032c2c2218e591cbe19047608e450a823a0478b92569d032c2c2218e591cbe19047608e451d0224fc92b4e819d024abc6538f551bd640c48658ab30a822dfc58584431cb2397c3208ec11c8a43c47f38d1518ba3ee61ad8f391652329c8fc90ab1f72369c812835b18660b6c52e8cd8a04b3b9c61991be9d032c2c2218e591cbe19047608e4521b23792957cca71eaa37ac81890cb255e2c2c2218e591cbe1904760854116fe3a0449f90f11fce34548128cc8a537129c5f4502594ba0d6c65391f91616110c72c8e5f0c8242ac8128be925363b9c1859234a04b0d6c65391f9215630fc40c902522b93a0658584431cb2397c3208ec11c8a3cfc740917b17d239b440c867d1e9d40c665391f91616110c72c8e5f0c823b047228b4b1b5615045bf90ab1e7244bc8a49245189643dc87a8b491a1a048c8184deb8a82329c8fc8b0b0886396472f86411d8239147aa90ab1bd62d2c8a98ca70c1e15045bf8db51d3624fc7f3927f1ce537ae8659245189631727f3cca723f242ac2c38f0b258e4c2a957cca70a8244fc8fc90ab238e4b1c9578e7324ff329c58584431cb2397c3208ec11eaa432c6649077203e1e1a957c5411616110c72c8e5f0c823b047228f1718b941de1ad8ca723f242ac76490771e413efe65391f91616110c72c8e5f0c823b0472290ab228a466c7398fbf1616110c72c8e5f0c823b04722914506b6466c94f85f31e424abc3c34fbf9dce31bc76487871c3e3efa957cea721b940961ad929f194e30fc40c93111fee29b47394d6196fe329c8fc90ab1e721f849318e87208943766b791d49faf35ac8bc4d5d994e3ce42db858723f242ac6ae91991b9634c45d88f2d1ef239826aecdff24f33cb479c8ca724f23a145d691c5144631147305279a12a31bc7308f3903ba34cc7968baf226615048fd87b5194e39cc84a8b0b0886396472f86411d8239147aa92a1194a2f5c93c8daf0d7211bc27a802716fa432c8a28d5d233532967d68c3d1616110c72c8e5f0c823b0468a8d291a3e466c15d8ccf1c7a38642c28c51211f38941a88fbea38b2e0c8e24fbf857630e425d8ff4988b2ebc6225139907e3fd2950cb0b0886396459392a097af3f445eb8f8e9d27335c8025279994e47e48cc8f391616110c72c92791d2638f459391fb0a8231147304d5d9a8a329c8fc90ab1e2a31bc6b68d5d201245c26aecd751616110c7058f451b0a248c8388d41223a447c0d18d5d17fa44e40278a5d1f7d3a4e86b8dd920992e3e58584431cb2397c3208ec11c8a451293ccca723f242ac7348e851eaa1ae48658f1509ea11bc6378c3d24f21ffc58584431e1a1ddc8388e0b20123b8a838cd85124644c293ccb0b0886396472f86411d8239146b491449eb72c2c2218e591cbe19046b48d5f189139a665391f923323ce458584431cb2397c3208ec11eaa42ac2c38bad087e39a465690e31e1619ac7bd8097217e47448658f5b24f2368465391f92332161c85590e31e16474479c8bad087e19ac7bd8097217e42f451186b320e22e3c7498e60a0e339a458584431cb2397c3208ec12336329c8fc9199225e3ce45d6843f0b0e42ac8718f0b0cd63dec3598b0b0886396472f86411d8239146d5914920e228e46d091d1012e42fc85e908f144632b493a8ca514b23f5c6b38d6121b93f5e51c8ca71eaa432c79c8b0b0886396472f86411d82391486c9007225e2f7c52c86eb1cc239cc69991331fa20fb45768fd7200a3e741a381d71c7a40945938e191b22362461a8585255e3c3293cd00922e13d6e7ad919b1616110c72c919124f23ce45d68ca723f2466421f866b1ef6288c58584431cb249fc73e9170a4f32c9c71e8ccea4ff362479c8ca71616110c7aa84f51c1636144918c451c7631c489887770ffe4b3a622cd3319e707748994f5b8cd63d6a8c8d0091dc52e3e5c791911e72329c8fc86eb1cc234cc8998fd1251e2bb46798fd6969f34cc1f69132a1bb3c3c7164ca5994e47e48cc866b1e722eb47bd8097217e46448628a230d662c2c2218f551d263ca47d58ca5207a38ec6d78d0f1a6a117c3e290dd1c163d14761835f142a18046c38fb6a3a33ce45d68ca723f2466421f85872156438c785866b1ef6025c85f8a230d6639a46ba8b0b0886396472f86411d823914897914923a23ce43318ca723f246642c390ab21c63c2c3358bad087e3dec04b90bf232243141948a230d662e3c5318b4f251e34cc73051d19b5641c451c86af1ee629643758b351cc239cc699913324063f446ce81dd15da36bc77191451cfa466c8048d6d152e49d47a28e0b0a2636146a08fb7210e12e25a7cca5169e2f7c7c0519199fe3982871cca723f2466479c8bad195a2c2c2218e5921c64c3c584904ca1c7438c58584431cb2397c3208ec11c8a4364803912f232239a465391f923323ce45d68cad243e35f465391f9233247446b792131f4231148048ee2a323) (q (ReplayFast.packedGroup 6 0x2dc2990cfa10b820c2c94c4d61a25e36ac6f5914920c224fc6538f5521962dfc58584431cb2397c3208ec11ac24c8474292e7253e3d3c62d835509d643d41b58f3510f23b1c7dc8ce298b7316c7a78ca71ac23a148978dab1bd645248308b0b210a4984957928b14c24be494d8d6f18724a7c58584431cb2329c8fc90ab1e72161c8048e7d14fa49fc8df8bb11b954a6e681929aa55f2c2c8978dab1bd645248308c5b194e3584742908524c23d3c2218e591cbe19047608e4521b24abc6b78b711bc94abe6538d611d0a421494f92e71bd62c2c2218e591cbe19047608e4521b246f45f48dd920a2340c86b8a61201239f47368a7d18724aba839cca723f242ac9638e871d0a42146e0893f1b562c2c2218e591cbe19047608e4521b2401c8979005228a0d1c78b892712d6075c0b0919b20e62f6c75d929f1616110c72c8e5f0c823b0472290d9200e30146019161160a0d448a08819206d416682c905b1616110c65391f921563ce42c38d811afa382c6e5801119f232aa97ccb0b0886396472f86411d8239b425392f8a5172c2c2218e591cbe19047608e4521b2414494d4b719616110c72c8e5f0c823b04530919aa4c3110c72c8daf0a5e1e744598e7d1d2e382c7a2918d19ee23cc6918f17124e49828ded29f25ce329c8fc90ab187e20648df8e731dce29b49888ff6a55f49fc5bd92aea10b4a7c9739077203e1e1a62dcf4f0956034c8a9cb0b0886396472f86411d82466c8a98e809e9f329c6b08e8525ce2c2c2218e591dc63d3c7fc8ca71dc640248978dab23f22c2c2218e591cbe19047608e4521b2401c8028d611d0a4a7c9738deb21563ce42c3852f14fa316c53e852f1ff24a7c61991be98b73b9c6e58c5b176245148ae896b1f42466c3c38e1f206d3d3e73e8f4f18de35f48424f4f9ff2329c77190091ac23a1494f92e71bd6416c8fc90ab1e72161c6e58bb122ba3d3c7d08c270f0d3d3e77190091616110c72c8e5f0c823b047228f391b5e0d6c3ce91451c1633dc9774f2da53e4b9c6538fa10f0e387c7fb8a6d1ce53fe68978dab1616110c72c8e5f0c823b0472290d9200e40146b88d6f228a25ac8cd5085984e0c2c88d4dab9616110c72c8e5f0c823b047228daaa6433ce49908baf1cc14c867f3836b0b0e329c8fc90ab1e163d548658d611d0a37ac8a49321111a42fc0b08ca723f242ac7aa90cb1ac23a1478a8b0b0886396472f86411d82425493c8c6f251e3b8c8cd8e7d1872394c53e8ead22c20d42990cebb20c634c49908d5d22e22c2c2218e591cfa37ac79c8e6107da44cc1a09084a64334946538d611d0a2dfc9908b0b0886396472f86411d82391486c9007225e3b8c8028ff91bd63ce47968c451cc13fe673e8ff9194e47e48558f151ca629f481b916106a13fe68cd8cd7068239827fbcff718463fe2842ca7d1ca6329c8fc90ab1e2a2c2c2218e591cbe1904760919b206e45841a8503798720b6c7fb528f9a4a37ac5bf93211a5a329c8fc8b0b0886396472f86411d82391486c9007225e2d9c73083411a66335c9478b53961e40127f3c587194e47e48558f0b1a4a37ac5bf8f39225e45247f391fb21ee24fc8319061176234c45a9905e9ac337ac5bf8ca723f22c2c2218e591cbe19047608e4521563ce489791490b0e2eb46b08649218a425c81b8b7f26422c2c2218e591cbe19047608e4521b2401c89790851e9e42146b08649212e3ce45d68deb16fe34b458584431cb2397c3208ec119fa2cac66f919b16fe4c84690920d237a43ca7a7cdd123363d3c80250379e163f9c8fd893f20c634c481b86851b564182842d1712012491c8188f39175a37ac5bf8ca723f22c2c2218e591cbe19047608e452156161c93f8e7d24c6421458584431cb237ac79c8bad1ac2192484b8b7f1cbe19047608e4516e2329c8fc90ab17923b9c8b890091616110c72c8e5f0c82491c81891c71e7212bc705879d25152dc682f8b71127e495a842cdcb21c6348c84291449d032c2c2218e591cbe19047608e4521b237928a9d2472062421683b9085000d358679c8bad1bd62dfc65391f91616110c72c8e5f0c823b0472290d9200e42ac89785871ac2454c6b08f39175a2dfc65391f91616110c72c8e5f0c823b0485585871d024254091843f1dfa3dec7858db7241a35f491a919a9d032c446f59149194e47e48318d611d02161c65391f921564ac47859031241a36dc8a490631d763ce45d68b0b0886396472f86411d8239847398ba10be6417c257919b1ade475475387871f463c846c0852f2361454e7718dd1201239f480291532336467c79c8bad1bd62dfc65391f922924ac482291c51cc2418c69b905f11d63a028cfd2751e1649fe8ae8cd8a2a74c847a7cd21241a335a8aecb0b0886329c8fc90ab1e72161c68b8d811afa382c6e584af20bd48d658584431cb2336473e917099b335bc818852f1f42421400350259616110c72c8e5f0c823b048cd4e819e722eb46f58e611a6e44ca6f5cb0b088639646538f55144637ac7408e851ac2409465391f921563a047428e871616110c72c8e5f0c823b0472285411896495a812d0cb2062409490f8e7d1dc540962a08ca723f242ac7408e851d0e37ac58584431cb2397c3208ec11c8a43647aa90251e2e312c8658de520ee407c3c350259616110c72c8e5f0c823b047229256a063) (ReplayFast.packedGroup 6 0x4a8473e8fd70a5e3d7a679ce7d1dc52d7658584431cb22d728d8c52f0f3a46c2832cca723f245248318f3924c639840ee92da9ce3329c8fc91491ce2163420290629ce33ce45c18bad194e47e485585871ce21bcc6e5906524c639a46868cf31cc141965c18f390cc639c48a48ca723f21bcc831912f1b56298c830843f175a3fac35990650d5e431451c903d065241bc2c390ab1b96415c82a90bd021a3e6c04d8ac112aa47447308d85174616c48d18e770c9536165da8dbd11b142f65c18f390cc644bc6d591491ce2298c8308bad194e47e437990631fd6192421f86b3012e419435790c5147240f46de8329217a161c8558dcb0a5637ac58584431cb2397c3208ec11c8a43648b890091cfa382c6c292a11bca35a44b9906d1cd234246838cdf1eea161c65391f921563ce473886f31b962e0c8a49063225e36ac53190610d5e198c5d68feb218a10fc51c903d1b7a14ac58584431c1636146f592a11ad225cc8368e691f3a38f472c8e5f0c823b046c8928112e64c3c90f90c2a5033c2c52c8d291ce638648cd858525013dd64308f390cc62e0c7ba8f9b02e23f649588a3f1cd13dd6073820b1ee9395e6d58b0b0886396472f86411d82391486c9007225e12ac7c0c527200941b66f592a1194e47e458584431cb2397c3208ec12156161c6db920d2562466c785930f24263f2a832d065147236ac58584431cb2397c3208ec11c8a43648038f39225e2dac5959005068e2c641084e719e72198c82b905517062eb46f58dab194e47e458584431cb2397c3208ec11c8a4364803912f229239c48318feb087e1acc832906d1cc23e046c88e471cae2dac5968b2b20c23b8c802914514722d649508f9d042238f40e68b1d15b6466c9058e19229e39dc54b915103ba39f272bcdab229244bc72b8e611e72425c5d68587194e47e48558e711b962e0c7348d0d22662bb40ee86632292418c7f586b31b563e0472390c50652025c85e906d087e415c82a912f14723e0c357903d147e3f6431b920b1cee0a3272bcb4b20c1425e79c8663175a398482b8ba308d13e0679c8663175a452465391f91ce2418c7f590c5065236ac8978f810d5e2d2c8304e719e722eb482f8d371cc12d7690f92471cfa331c7588e069f073e0c5ae8f94a48b30ec7864d619f42324c7e54deb994e47e48558f3922922dfc6f58d61248a39c41b590971cae37ac6d5912f22922d3484b8db5194e47e48558d61248a37ac79c91491e8e3584187893f015636d47f392e7253e329c8fc90ab248a42548d786af18de36bc7c08da7207e44bc6f590551ac23ce42f88e771b4e3f9c84a8d7d1b6a4b9c94f90571b723fdc7308969175e396c7d08ff916560fb43e7503fa07e36f479087871c3e30cc7564f47a0c63d1c69b8e60969b2d2c8304e57a18a3a145d686631fd63e1c8318e611742395a738cca723f242ac6b092451bd636ac897914918962d2c8304db59fce4b9c94f8ca723f242ac6b092451b6a37ac6cd8dab1e7244bc8a485871b621bcc4578a631b96418c8308c6f1afa39c498b81230d5e2d34625830f254a142430885c102c236bc7d08f211aa235c46de8f731b723fd46108c3f1f3e44527f3cca723f242ac6b092451bd636ac79c912f2292161c7858fe71a4a05841b5888d1e6a431c85f8b4b20c20c3c6ab8aff165642dc7cc86f3115e418c6ae8c7f251e3d9a7cccd61194e47e485592450b0e3c2c6d58fe71a4a0c3c85b8f3915fe425c055888d217e0dac86381611bd63e6493c928f0d5e3d8c7b34d579ac244bc6d58deb22922d2c830830f194e47e485592451fce05842c38f0b1616110c72c8e5f0c823b0472290d9200e3ce480283471aae329c77190091616110c6b091f9215649146d58fe7212e44bc6f59149169641848ce8e0b1cb2397c3208ec11c8a43648039005068e0c3c44690bf02c2161c7858f391a824adc37988af20c64a9493c8d8ca56f329c8fc90ab1ac249146d58fe71bd63ce48a492b7194e3b8c8048b0b088635848fc90ab248a36ac7f39097225e37ac8a48b4b20c246747058d411cb2397c3208ec11c8a43648039005068e0c3c055888d217e05842c38f0b24f236348d74d57a28a075c04d8d57254a466483188af23113e6665391f921563ce48a492b6a16f425c055888d216e329c8fc8f3919ea026c7cc92a516c222bc7c952b7a33246248314d8da51e355c73e8daf233636347298a97187235b495b8fbca33b0c3c0558587194e47e48558f0b248a3ce4295919d126246bc8cc4d619696329c7aa90cb1bd636ac8fc8b0b0886396472f86411d8242ac897914920c235846e092c71d0e3a14842912f1b562c2c2218e591cbe19047608e4521b2401c7df929f238241dc80f8786a3832c2c2218e591cbe190476088791c8a43646f24fbfa00a1e5c7df8dab238142168429073264249840698cc8a64341cc65391f921564b1c7438e85210a4a7c6e0858726423ce48398ca723f242ac9638e871d0a421494f8dc11616110c72c8e5f0c823b0472290d917922ec45e88ee716e229848288be91032129c98882db1fed2dc68428deb1616110c72c8e5f0c823b045b88d6f237a35bc79c8b2b253e415c58584431cb2402482c8cd91e5a39f46d39238a37b340c5f484a723792dc673690d716e2332a990cdcb18de35f49908a61171d4c868a993211ade))))) (q (q (q (ReplayFast.packedGroup 6 0x329c8fc90a7233210fc7388a2317063ce45d68b0b088639647aa8d7d21c6498c6708f7b0cc61f846e090cb22e239f45e9852f1f4237ac81e92a0a5633c2c95891c4a4c7429c8718d7d194e47e48cc8f5524c616348658d391caa3b8a931d263241a36dc85390e31afa329c8fc9199087e39c45118b831e723d5477a90cb1a7239547589235246d34e66f5903d2541429e7388a2317063ce45d68ca723f23d54855912f0b0e372c85384af1a723cc43a892b120753cc67858f3122e22c2c2218e59224e39f490f852f2062329c8fc90ab1dce37ac81c800725423b2c7eb4f31a196198c79884050f4640ec81a8e171cc241ac2198ba31cee454281cd031194e40e479051278b0e329c8fc90ab1b96429c69c8f39095e39c40b38b83175a36ac58584431cb2397c3208ec11c8a4364803912f24c627f473091271ef241a43528e911a1633e467b900519ae454a853c587194e47e48558dcb1dce39c45118b831e722eb47aa912f214e37042028bcd17a21d448658f0b16ba37045858443194e36dc93191b116ee37ac9068bed000e4a84765917896bb2d743f08e310f4639840ee913b153a14d473b915096bb2d7479c8b831ce2288c5d68e971c62250c6d38b0b088646c40b38deb1b563964700918b189245c48048e7d1c163b0c90f8d8112ca3e8485989831f821ffc9504b5d96ba40948b88b0b088639648048e7d1c16360466c50a78b0e329c8fc90ab1b9640ec79c8e71144649c42c38ca723f242ac6e58ee7175a37ac7aa912f214e48342c38ca723f242ac9588f0b17da4a842c38ca723f242ac9588f0b20622c2c22191712012382c6c08e55000e3b2c8bc50a7a196198c3798e611a6e2e8c81a8e1720d610cc73b91509d2f2c2c22191b11ce2059c6538db90f4639cc2f98e970f0e429c7b291711cb2402473e8ec312ca2ae44ab8da31fdd3a5e6f58dab1616110c72c8f21243e2d7474b8e7d1c02462c7058f331eb636046324b779e4240e62f98e72a07734bc7388a2317063ce45d68f871ef6398467f8d3725b640ec81c913b0ee20cec5bb52db99fe2eb45c18f8725b60ff447591289ce3329c8fc8f552156161c73890cb1d76484c95a8db7241a498c9588f0b22ba36245e1515d9dce45c42c38ca723f242ac9588f0b1ad6362479c8bad2012457472a80071d9645e295acca71eaa39c486592131b1236ac8fc8b0b0886396472f86411d8239148558587256a3c2c6b5905520be38048328ee3228a39f490f9076a0bf41542c38ca723f242ac82f914920c64ad47858f551ce2432c9098d89207a431282ad149194e47e482f90630b0e42ac95a8f0b1eaa39c486592131b1241549238e5719d1417e82f8d371cc1417e65391f921562f247738587256a3c2c7aa8e712196484c6c48ebb1e722eb4585844320be36c42578e612266077477191b120123f5c8ae8d6b1b122ba46f68e5b130632fc64c87ff1f854ad675d8b831e722eb465391f922924ad46538f551ce2432c9098d891d762e0c79c8bad23f242ac8a485871c9a329c7aa8e712196484c5c191f91616110c72c8e5f0c823b0485591490b0e39a46d88ebb194e47e48558f39179234c42578ee7177642fc6538f551ce2432c58584431cb23ce46958bff2322382c21c824d231a39f46228e60a17f3aec5dd8ca723f242ac5e48ee71e7234c404b90bf24263d5473890cb1616110c72c8e5f0c823b047d58fd11b7a1b647308e73188a3b8c8cd90091cfa3b740ea8579138a359c7a292750a26389c7804e699b96418c73492791a521ffc8cd8d89259e00347538cf29c9b39346e590631cd249e487e87ff259e00347538cf2a1fb2c2c2218e591cbe19047608d2923354ad67c391c51cc2418c69b913311d63936698905e99e72c2c2218e59194e39cc4e292f519e52ffe9098ca71eaa39c486587ff1616110c72c8e5f0c823b048cd8ca71eaa39c486592131b123ce45d692cf0eee37b48218de713063f0c11d8bff1cc22c2c22191331b3a393495a8ee29c4f3b2c80a4bbb9a622eec04b90bf1c4e1acc8378d2923163eac7e886d921f9484e6f592a0a5b72e0c5d6833b1ef539568188b0b088639646db92631caa3e82871cb831bd634545f6920d21c53aee6538f551ce2432c6f58b0b088639648fc90ab0b0e370475d90950cd63c2c6be92db1b6e48349318bed17862c9c7998cc71cfa14bc9098fa0a5b7161c65391f921563aec3358f0b1b823d5473890cb25b6415c82a92471cae33a296dcebb212a2e0c7348587194e47e4855866b1e1637047aa8e71219637ac96d90c5207a4a825e1cdeb17da35f458584431cb240f47d0852f1cfa3b8a923cda11b562c2c2218e591cbe19047608e4521b2401c897924720ee2f0c802814b2289415684a8b831cd2345483250579bd64a82862cb5d212a2e0c7348d151afa2c2c2218e591f4214bc73e8ee2a07b001c7658c2f0ffe352296dcd151b822c2c2218e59194e349c96d8e7d1d623ccc70690651d9239ca96dcd7d1b823ce45e9852f1f42407c3c35065800e3b2c3ff8c2f1e193aee6e08ca71eaa39c48658deb1616110c72c91f921563ce48a485871d76418c3a88f0b20ca398496d8ca71ce617cc58584431cb236dc7718e7d0a5e40f479052dba5b62bb477192a1201239f46b58e0b243e3604862503d800e4a847658fd6a18b2c2c2218e591dc6) (q (ReplayFast.packedGroup 6 0x1c2c5dc8bb516ae3f1a68dcd1b173239843858bb9176a278442b8eea9d032e7c7d08f211afa04ac80c4c17965220dc65e4d618be60c6c7904bed97da1e247538d610f0e35f46bf904f24220c6c7c24bed9dce47d26b0cb9f0f123a9c3c38fa11ac20a448274ee793aa2b2c9084fad973239841778bb7176600442958ffca3532fac7098eb1259246a45824cdd973e39245e08bbd0d76194c91450498b2212549084e3b9732328c96c8c531c7530267718a831e2d35ee6b2812b1f454af695e86f702aa35ea605cc0b181234f25f9cbf317de412283dc579185e43b2973ce1b21dd316662c8e719bee2cee8178e7297eb2fd45f88b3a96172c2c6fb8b99214240848058eb9215645a49824ca7a1ae37648265295a1ae129c94a4f0ba60a3a748f58dcea2b739b46eb915a9bd719bc3aa900b1ce54a867608ee302da38f4736918b1c31356668c821d1ab13b8e7718deb25413b8e7718f0b1ad6329c7388e8525ce47e4855907b000e3b2c66e8fad1fae3b9a83dcf0b1ad62c2c2218e5920f62fb460b8f0b0dee3a025f6ce7d17da36ac58584431cb2397c3208ec11c8a4364803912f09563e025f6cf0b1bd62fb479c9095194e39c474291f921564a7c0068bb09e73329c8fc90ab1dce3ce484a4bb19f5a337294fcca71ce23a1461e8f0b18de4b9c94f8e1f1fea12ec73950959bd64a8279ccca71ce23a1478592e7253e2c2c2218e591cbe19047608e731bba466a60bcdeb2542329c7388e851e164b9c8fc90ab1ad6305c7858d6b194e39c47428c3d25ce4a7c0068ae91c3e396c79c8c6f1afa3fd47d18c691ce53ce67858d6b15d2396c83d8daf001a387c1e58ca71ce23a14771900925ce4a7c6df8deb1b562c2c2218f5523f242ac79c85871dce42546e58bb122e23e8c68b8d811afe382c7398e3b095e33dc5368aed1fee3b346d384d5141a39e48488e1710a615e47d28cf11c8e36cc7cb4c1799ba3eb47eb8ee69f5b3c2c6b58ca71ce23a14973929f18f635f47398fad194e39cc7858e711d0a31bc61e92e7253e31a47fa8611182e4c5a7d6cfa30f0e170470f918ea2e3329c78585f31ce541ee6538e711d0a3c2c973929f23f242ac7d08f211afa41ea8cccea7001a43ba785c587194e47e48558f0b233239c47428deb254245c465391f921563b9c7d68ca71ce60aec6ee5171a2e240245858443194e3d5472c8e5f0c8247e4760919b258a38ec79c8587215646646e58d3124422ec47bc816722662bb4705912f1b56391486c9007169e40140e68d9d130a419c8608e711d0a2df46228e7d1ca63b9c7398d2916ce37ac9508fad1a5e45246c3896b162e3a046b48973169641847ee8d132246215c65887f91e8a144c7db84b91d9645e27bcd2211a522df45b38587194e47e485591991b9634c479c8bb11a5e36ac58584431cb2397c3208ec11c8a4364803912f2316335c8028b0f16223de4891902c988b48846948dab1616110c72c8e5f0c823b0472290d9200e3ce48978c450956059c7494ddd9ace45e46ee91d4a33337ac9508b0b088646649108ca71ce6396472f86411d82466c6538e711d0a3eb461e91991b6e359c8478d8721c1423e637908ea4f3026c7c64e05897638128cccf3923322ebc7305199994e47e48cc92791ce23a146378b0b088639647aa9203187a3eb477190091cfa394c9588e0b1ce612ec8538ca723f246649018d831616110c72c8e5f0c823b046b38d6924ba466a6c1c9cf1eaa49e458584431cb23b8c73e90092562382c6c18e3b1a6639c47428c6f1ce632947298fad187a12ec7fa83511c4a3b2c6678e3d194e39c47428fad187a2c2c2218e591cbe190476090ef23aa386c8cd8a59231637f47d550a79fea432c8388610a5634ac46538f551e7234d49628e3b15da44ca6a3ce1f2235360e6c18ca71ce23a147d68c6f1ca628546a380912235480e6f592a0a563329c8fc91991bd62c2c2218e591cbe3d540b387b52562432c90190a71eb62c9c7878e0d1ac635b4716918b198d429e65391f923321ed47aa92b12196480c4e78ab302ce49e47388e851616110c72c8e5f0c82429c5be8d2923163d4c7308e731b26361c6998bd71f5636bc3a689311b7a45b47a08e3d1c0e386475890091cfa3d147058e5324ba144c0278d411f7a12ec83e89b29e83329c8fc90ab21ae3d0466591751d4233728b6cdeb25413d6e58584431cb2397c3208ec11eb6359c6b4918b22d9429e6538e711d0a37ac58584431cb245c473e90a71f5a4a82853cca71ce23a147298c6f1bd62c2c2218e591cbe19047608e4521b2429c6ec8b0920a2435c89c8e6ca14f429c7408ca71ce23a147299171201231bc8fc8b0b0886396472f86411d8242ac79c91391cda465466e800d1c3e46cc263807917d23b0c8549222a27330f45908ea71c4a00341a8913921dd480e69592031cc14ac68b887b502ce329c8fc919924f237ac6d58b0b0886396472f90091cfa4ac478a8e0123163d6c78792e31c194ac66538e711d0a47e48cc92791616110c72c8e7d14fa394c85391b306a23b2c9584f15994e39c47428a7d1ca637ac9508d15194e47e48558f1518de466458584431cb2397c3208ec12366359c6b486111cda41c486b8e0b19960c6469a8bd6a563329c8fc90ab0ffe3372853cdeb254139c665391f921563ce42c38bad1ce2288c85391992562) (ReplayFast.packedGroup 6 0x37fc6d6873b1b2641243c44b539cda36ac66b8b3116a5365e8288d97209a376486b8bc51cda36ac5988cf512d6425276dce3b02322e2c5ad8f3e9b2f376486b8e3d173237dc2218e591cbe19045e28e451cc21c2c5dc8bb51e7e41246cb87891db5364e5cc8df70886396472f86411cc21c2c5dc8bb518a247d46c98eeb1c3136b65cc8b9f1c924b3c8b38d25178a39147308a8321e224fc79f5217a09a376486b8cdd1b562c848248788a2872e7c72492cf22ce34945e28e451732398454184f922862dfc6ff514396b63cfa5bccbc5173239840b68db7160e335c7364ead9d5a3fdc63684bb24212c1e15d83af2421337666e8b0719ba2e7c72492cf22ce34945bc8bc51c8a2e647308a831e7e2d6c08c8c331c752c1e5838c2d173e392496791671a4a2de45cc8bc51cc205b48a18b9f1c924b3c8b38d251a5a2e647308cfd161e485a8a1d0952336335c05e8c331c7533765cc8df7088639645938e3d21d13b9e3778f0c96b72d6c87b4cb19ae205547d052cfa59e2c3c65850e9a1ae43a2967ccb11a162cc484a92cf173237dc2218e591cbe19046538e3d1a323862824cc03180a411a68ccb991cc21c2c5dc8bb5162e346284acbc51c8a43648038b991bee110c72c91a8a59f32c45988bc51c8a43648038b991bee110c72c92cf20924252967d2cf178a39146588c5d173237dc2218ca71cb2397c3208ee72336342c7308a831b8233748a18b8516b64902967d2cf1b5a35947d08f211afe3c5a84acb0f235340147e790de96b72d6c8794ee79b5a35946588d0b173e2f147228b991cc22a0c77391a90f123a9c84a8d1d1b82337495f8c5d22860c3c87b8b8b1da238ea8d4cee723e93b463e98841209d3ce67698b04a09332c46858b99178a39840b68db720923b9c71d919b170e335a967cc270f0d3c5e42e92109b5b32c45cc8df7088636b478b8b9906b64afc0328dad1b5e32c45988bc51c8a43648038df7088639843508bb5176e4b3c7a28e0b19f23ce492b52cfa0123ac49648fcc9e2f3c5c67b8e0b2012460278bcbc51c8a45126d6c15519622cc45e28e4517da33d462e8dad230134765cf831b0522405a922c0d1248932c69838cb117da347478b8cfd259e3b446b291a9173237dc2218e5901a639f47c0914319ba3a0496f4d1d9e2e33f49678b991bee110c72c8e5f0c822f147228e610e162ee45da8e3d164e38646b58cdd1a3a31742d88f591f52361c5308d991b26466c9798c3523314c1e86b8dd920992fb65e28e4521b2414482652df985e4b7a740cd6515d23b2c72d8e80a59f2e647308d2d1a46485a8a1cb991bee110c72c8b0920993b4678b91a920122e646fb84431cb239841778bb7176636bc76880d31e2d3b4673e861b1c162c447684f17978a39146e88cb121b2401c5cc8df7088639648a28c5d168240146538e3d1e2e36444938b27178a450c66e92cf184e00328a1c96b23353c5e5e28e451ba243648038c5d168240146538e3d173237dc2218e591cbe190465891451e2e38648a18e7523522fb46918d27164e466c66e8c351dce35945cc8df7088639646c3814b21c239f4297909497db2e7c5e28e451ba243648038c5d168240146538e3d173237dc2218e591cbe190465891451e2e38646b291431cea46a4730826d1e2236bc4b5814b233639f47738bec9e2f075c5cc8e610e162ee45da8d1d1a332c647d45143978a391492b8b991bee110c8d4900919622f147229145228604547058e59144e39f468c8ca71e2e35ac6b78daa9e2f38f46c08b991bee110c72c8e6115063c5c7c08cdd1f42309c3c34f17964e3c5c6ff51439a3232c45e28e45228a37448d490d9200e2e646fb84431cb2397c3208e6104da31745a0810d200a3c440a58ca71a2a348c6938d1d1cfa38f47368f811b0e2c9c70c914319ba438484acea71c4a425268cccb1178a39148a28dd12352495c6d6cdaf20122f1472290d9200e2e646fb84431cb239843508bb5176e2d04802814b03ae39f43958b1b1b5a3d12658d1a920122f1472290d9200e2e646fb84431cb2398435082ef176a2edc5d98cb11b5e01941ad86f702aa3d1495f8e7d1c163b441e892571ba23ce65a084e7200a0fa47354cb1a09a34fc6018c051ae22f1472290d9200e2e646fb84431cb239843db8dd91f9e3cfc86b8b3f1962376486b8e3d178a391479f8d71173237dc2218e591cbe19047308a8319fa3ce46c886ef161236ac6968ee7242e346470c93071bb2435c71e8b991bee110c72c8e5f0c823ce43778b0919fa398469692171a3238646d58ee714ba4afc6c88bc51c8a3cfc69f8d731ae246a48048a831772361c7d68e0b1b0237fc843924f000e370474053079bd247d49278ea71c4a370484a4cb19b862c1484f904715d2068c3c48cb1260e300c6029047034635c43778d8722e94c1e5848dab1dce4c1c8a08235165213ac5c48f771b0e270c94f8fae996338f46b88b991bee110c72c8e5f0c822f146f48cb11cda36ac68d86ef16654a7e52e8e7496672ccc70c4cb19bd22e646fb84431cb2397c3208e610e162ed47738c2d23ea314470c8d9310ae002c65850958f0e3a0279ccd3f1ae2361c7d78c27117136ae5e28b991bee110c72c8e3d1cda36ac5934f818eaa19bc908512f859a49126d5cb67173239846968d21242d327664e824306aa37527e3cb991cc2))) (q (ReplayFast.packedGroup 6 0x1904760919a9f93382c6a08c559ae231d46398c7718aa05547e587870b8242946f38d791f91333e63e8c811d3242849074e4f9c9e47e46078c7d1902333c9168d711b0e483c62c84431cb2177463e8c811d3214ac72f86411d823914667922d0906282463a8c73226e4ba46db928518ba30e45f78f829c9f483c62c84431cb231f46408e991cbe190476091370dbe466a5f7d0e11d4e37043c38fa2999f31f46408e992142483a8fccc7d19023a648fc835b245a428490751f998fa320474c91f9245a428490751679cbe19047608e4521b2401c6e891a8987f31642218e59161241325e2cc032282301458251f99ae247e462c84431cb22f1461d8c3f250a1f848b38ccf24da2fba5e2c67d1ae22f143c380071c9e361c79351f9a3f2309c3c351f998b2110c72c8c7d19023a644848c7518e63f2c65f8db7014637043939285175a1f849368f87171a486c5f48f0f25912fbe5938e3c9e4f3c9c5fc8fae978b35c463a8c73178a32fa8fed1fd25093c9e7938d3d17de2fc47f24bc598fa320474c89091b8222c49428bad0fc2459c7c38b831bfd459e09b920ea4db31f46408e9912122eb45c5926d1f0e2f64795c2131db5485663e8c81245a3cac90a52cf939e2b1476d5245801a1ffc97e4edb9b9e372a8e6d1cd08d140367718a83189e32848fd8dcea39b187c3e750d1a3d245a48688d969db3397c320513598f632046e952539dc6242492950aba26a42aa866d0cd215543a68748ed9239a134464b4ed98dfe3b642c3900d1d39458e8749162a42b4854855510ba1d2442a981d303215545968749164a45b48b48554ddfa1d2377a93bd27721554c36874930ca5f743a497d4df59bea42aa98ed0e92639374e8748dd29b97372c8554c4fa1d2313a59ad0e9166932868748ca09c9335f41858c6f2235443e459910e973f194c61790ee9a6b357c96f525b9a6a496a7cdcd25171243da8d7c6af235e22bc7cd50c9920610240649105219244026a3cd471fe940868e18e451e7d45a6855916920423ae49824b999a8a30d48074d97a1d24732855d0e90eca42aa74cce9921d343a46cb8c270019365e6cb8e3d173237dc2218e591cbe19045cf8e491db649146af8e19259e459c5e28d2923f22f0471d9193187a39843858bb9176a43b46cc8eeb13c237fa6cbcedb01a2365a922d1f9173e3b6c5e08e3b232649146cb4bc5a3f22e7c76d8bc11c76464c5e290e91cda359c613800d248a365a5e0cd8717822ce46cb8bf71db630ec93c8e751d1a2e7c72492cf22ce2e646fb84431cb2334c0768bed230234ac7c78e7c9783365c5fb92791cea2f0476d8c3b1d1a2e7c57882011bda3c346a8912b061641ec8274b39a4f239d45e08edb1b2e30ec7468b39184e00325e0cedb173e39245e08bbd08e248a2746c7ff1db548a62b692289b2f30146cb8c03178a391486c90071d1949e65cf8e49259e49dc93c8bed259e2e7c72492771f562f148cd8b03257e22a476d92cf173e392493b92791a32459c5cc8df70886396472f86411cc20f745da8bb31c0e3ac49088f8d1a3e453c70c4b039c7a2c0c6e252bfa59e2e7c72492771f5649e468c8d971db6459c5cc8df70886396472f8641178a39841ee8bb517662fa46ec92c921ae3ac471e8e6d24223e347948d1f149a386473e8a97229d484676d8c35201235a45cf8e49259e459c5cc8df70886396435c89311cfa48447054fab973e39249679167173239841ee8bb5176634a405e8faa9a33365c76d8bc51c8a436468c905101a22fa293ccb9f1c924b3c8b38b991cc20f745da8bb31a5649e268cc6ef1db5365e5cc8d971db634644f292bf1bee110c72c8bc51c8a37449539095194e38f47038eb11cc21edc6c88b151702433c5948cbc97032e046ff4d19973e39245e28ca71c7a2e646fb84431cb2397c32092cf22ce346468f8e192572340c8cd4d199db62f145cc8df70886396472f86412572466c7228dd1254e42546538e3d1b0e34648a78e189a073b6c5e28e451ba24a9c84a8ca71c7a381c7588d97173237dc2218e59229e2a5c30a8e7ca5732f147228dd1254e090c84a5211a4222a5c95c8b20a4f72fac7098d0324f54a9e5e291811b2e3b6c5cc8df7088639646c386f106aa39f48cd8c3524224a9c82487889b2f2fb45e28e451ba21e5c43c90949db72e646fb84431cb23b6c584904ca42306f401892109f1f2e7c72492cf22ce2e6473083dd176a2ecc2378a4d1f1d3b6e5cf8e49259e459c5e28e45173239845418d25209a3b6c6cb8b7f1bfd365e8268dd921ae2e7c72492cf22ce34946cb8b0716f236ac5988b0f2129365e8268bc51c8a43646cb904d1bb2435c5cc8df7088639645cf8e491f9e4b3c8b38d2519ba2f1472290d9200e39841ee816d176a2ecc5a98cdd209a4b247588dd921ae38f45cf8e49259e459c6928bc5173237dc2218e591cc20f745da8bb31b5a337482691431cea2e7c72492cf22ce34945cc8e61150621fc53e92171b2633ec9648eb12012376486b8e3d173e392496791671a4a2e646fb84431cb2397c3208bc51c8a39843508a83176a2edc6c88f3f16b63c7c7e38b571b820aa47358e191d5a3d146b1804f21160d426c9d0f71b823ab482486109b5b39f43f585731cda3e346b68dff1b5a1cec6c990490f112d4e7d58b531bb2435c71e8b9f1c924b3c8b38d251ada) (q (ReplayFast.packedGroup 6 0x35847068d6f21d6405a706ce4f0f0e35847068291202d38367278e0d0f0e3584790885d18d22fac72787871cbe405c72c8ec923e2110a5f5c6411c162fac70587871e42217436f8cb697d7405c65b8ec90a2a3a148838c3318de3b3c7fa84430c22396473e8bea9c83217472052899dc62ea43bd9288a1d735f41488fa0a3e3441c9824cb7a60e4a846ff4e0ba60e3b047364e0d9c9e1e1c6b08e0d0522405a706ce0d0f0e35847058cb70886396473e8e4f1cbe19043c390171afa3e840698ec11d8d32de63a930517222e5c8bb8e6d1d8219046eb8baf1a3f2cac1f687ce9c171e1c6b084ab1c5639f43208e5908864c148668ec116863b247228a6122f5383675892371c9e1e1c6b08a61202e3b247064bf597ea382c2219305260239fc5768d1e9c173b8c98390091cb2382c72f8e7d226e190436f8ec11cd92fd65fa8cb7250a433a5fad1071d9e110c72c90ce9be7034c8285107a28e47b48a5896b1dd141e6727878713da35bc8ea8789183e447c1358d7d202e07541ed9079116638944e29015220e25946f98bf51c9e35bc8ea878923e20f6c7218df9138a30b46a289ed0f0e00344de86d11a9243ac83a8d6f23aa37e43c48c2d1a8a27b4629878718f617cc7d18d5522322fcc6019046a1d7413c8758d751afa2fc47d1904710ba2fe48964bf597ea300c823511f9c9e35bc6a28fa30be621748278d752259307e5fc8c05208d43ae727878706d243ac8278d7d1f4543ae727885d18d209ac875864f183e447c82750759ade47543c491f11c4a0d441ed8e4320ea271461689ed001a0da425d8ff51fee307c40c89bd0f66352487391dd0c9e17cc42e90eaa3bb30cc4ea91dc9a3f396473f8d1f088633dc8f6930497d72fac7099046a50b39fc67c8d1f9bea396473f84431a764c145c88ecca42b0f74771522d92123b8a759ca091dc53cae3508ee29beb0bbc7714c37903e3b8a63ac4d11dc531ce5418ee298fb225c7714c8182da3b8a74fc26d1dc530fe3db8ee29ab3414464e4ee39dc637fa6b4cecb1ad23b9a62ccd6b0ca63c328b3d0cd1bed2e7e753800d1ae6194c5cf8c1325f9376635d9178973f3a9c00687891afa2e7c14f912c9c9f393c86b8dd92099393e727916718b2110c72c8e5f0c823b047368d59187e309c0064c3f9bfe30fc6b38c351b0e300c6028bf701a23a7c797877f09e63f926accc590886396472f86411d82356472290d9200e2f12727ce4f18b2110c72c8e5f0c823b047229144a2cf29844b59166987f37fc61f8c811c9e31642218e591cbe19047608e452289320662c84431cb2397c3208ec11c8a302462e4d599c9e356462c84431cb2397c3208ec11c8a45126acc8790f2e459e62c84431cb2459a788cecb23ca3c346c88f1097132e246ac4e4f9c9e435c6ec904ca25f35a48974e4f9bfe393c62c84431cb238f47038eb11cfa397c3208c8118fa31cc63a8d451ada2a5c61b8df51c323cac759922d242a2c9c6208d1f250a179487087891a7e44b263ace4f18b2110c72c8e3d1c0e3ac473e8e5f0c823b046408c7d18ea31cc7368c77254236dc8cb922d1ae21bdc7e5901f0f0d347e68f8c791db62ea49074edb9db62e0c63e8c811d320f74484920f19fe256469991a71ef63e1c7e891c50676373c6e58d2f262a40a45aa8b13219131e676d8b8318b2110c72c8e5f0c823b0472290d9200e31f46408e9912122eb490789591f0e06b45e2521598fa320474c8a83242a471a795cc590886396463e8c811d322a0c61a8c39164e4a1479591c69beb30b47278c59088639647038eb11cfa2a5c6fa82af07b63bc43c48d6d18f231d47ea8bfb180a411a6fac2af197130de7278c59088639647038eb11cfa31f46408e99150630dc759922d1bea0b3463e8c811c9e31642218e591c0e3ac473e8c371d6648b454b8d6d1a8a402472f86411d320f747778c4118f231cc0d18d3f20953bbe77790931c1621fc5538c0f1e8a4b3c6678bc11c31424e54b8d6d212537d65938b7f1a4a48545ad8c590886396472f86411d82391462e4ccf9a3e1fe492d4eb3952e35b463a8c730dee24dc7e58eb321c1424e3779174993b32745f44c7796fa381c7588c7d19023a640b68c771ac62df47278c59088639647038eb11cfa31d463986f72126309c3c35093997e3f2c6e08db721262c9c6fa8cce98ef48b4694920f0682335c6678d330682393c62c84431cb239f48048c7d19023a646398c77226e4b349348e0b23ca36746a0897324c937d663a8c731f9632fc0519285175a37d2667cc590886396470390cf1d61424e5be8c7d19023a64541816d1a4243cc05c8f529beb31f46408e99121231d46398dbf197e3f2c6e087271bea36dc607909325092f066208c2d1ada351463c8c7518e60abc14f8e410582126c7788ea720960f2c65c89391e5d3cae6408c7d118e3caa727ce4f18b2110c72c90cf1d622f0276dcc8118fa19ac3a88edaa59f320463e92ce9c9f368462c8443190231f47278ccf245a2f0475891f9201236dc7e451f998fa32048fc8c0f199e48b46b88e4f0906368462c84431cb2397c63c8c731d6240247058d411af231f46408ccf245a35c46d08e99121231d46398d4102aa31545f78cbf1b82028c8fe4d7998aa35e410a8d45250a49b47878c41184e40425e0d2c920992fbe61387869af331642218e591cbe) (ReplayFast.packedGroup 6 0x3b048cd89c513aa444c83c8788991f393c9168c75183e47a46ff8c6f1bee33b45c18c8f191632445e48c7b16f642ec7278ee3167631bc6fb8ced184627147448e4f245a307c8f48dff18de37dc6768b8317922dec5d18d8f1c9e3b8c9168df717462e9c59d89c5183e47a46ff8c6f19da2e0c6478c8b19222f2463d8c2316f644dc85a86631fd63e1c6e792771d3a27548899301228e1e247538e7f1c8a410c6f387871d823f14320861b1c55363e6eb86411d8239148a3926e9d13469c8b489d5222641e43c450bba176198c8058feb1b3a2e8c5768dcf1f0e3a7493b884717222e5c9809147220e3a2473f8e451b1e35c46a081552386457c71950bb9c9e31bc6fb8ced2176375c3208e0aa44f2fac913500ba45a31d46ff86631fd6373c74e8b91172e4542937d3051d6210fc9374c1f9c9e3b8c9168c6f1bee33b46ff8bc918f62dec60f916912b2469c8e28dcf1d3a2d0c62e8e451d8219046eb83ed201631c47278ee3245a31cc8058dff18de37dc6768b83191e322c5e48c7b16f632b46e78c4f1d3a39cc98091471c8a3ba476086411bae44dc73f915522d204646928f7b037243ca638cee91d5e48b47278dd718de31c46768dff18f62dec8b48b0b238a38ac6e78c4f1ce6271497a90790f11307e6138c1e9c1b393c7718dff18de37dc6768b8319fe2dec8e690bb162244945958ba4983f393c59d8c1f18f638346278dcf18de37dc6768dff191e322c6488b7b05f225443168787260e30a472793071c7a381c59d8787183e31ec7068c4f1b9e2efc6378df719da37fc6478c8b16f63544632852f0f3a39dc8ef92451c5619047878ec121ae32b2614cc29260e14bc63290f51f0a35ac8e18eaf21ae4a82614cc290f3a3f1463290f51b6e35946b58eaf2541435e28a919a9853393c93d8ee316761e1c7648c1f22b638345df8c6f1bee33b46488c291cee477c7158e7d0c8239fc76091370a2a39b486b8ccb10f24a548884c1f991e322c61189c513aa444c3c48ea70f0e307c88f515b9676323c6458c2322b627144ea91130f123a9c3c38c1f223d456e7279307201631ec7068c4f1b9e2efc59d8c6f19da37fc6478c8b1c1639b43208dd723be38ac2979177184e1e1a87ad22d18e610fc5c18123118e3e2487a8da71b223eea8bbcc7318ca3e146b58f431d5e231c8e34e0d9c9e2cec6378df719da323c6458c2316f63b3c706917720163ba48a35177a2ee347c8d0915a9a3f31d45cb8b911a3d39de93d8ee3219e39dc7284e0d938a35bc4ea91131d4e1e1c706852f18c92cee59d8df6a2ab275486e8d6f0f3a4552656d22d170610fc4638f7aa017393c6408dff18de33b45c18bc916f647348058d2119ae32b48a58f0aa017393c6408ee31bfe31bc6fb8ced239a462c85d8b83191e322c8058bbf2296451c7398cd71c8a343469490b5181645a2805ce4f245a32046ff8c6f18e237dc67691cd231642ec6478c8b17922dec767930523be402c75891c522d2302c72290d91ba2309c80387871d9245144b5900516823172605d1c31e863b046af92df10ba19045748e2b1cb614bc65f50bb990248b428a8b9d170e36545bd8de923164c1c71e8e0721762f246458c8f1bae190476092a11c8a451c767930520163ac43a291c5087e45a47bd8d6510ba163446391e91e1e4b7c70d800d15d2302c70490991cb63f4c65f8ec9221d42ee640922d1dc646846f48515170e2d9c6dd8b7b22ce42ec58f922d19023b8c5bd90bb0a2a37a48c591a1170e365486f85830e86261c7bd82b506763d4c6868d291a4e380c8928bcb20664a1c43e8fde97973cac8b38bcb226a365c7398b93172a2cf498091072296451c8f98a430e8a448472c8b17163641bc72250dfa45a32047718f2b22ce2f2c5bd90bb0a2a37a48c591a1170e36547188f87056a0cec20289351ea644d46cb8d271c0639cc5c98b95167a4c04883914b228e47cc52187451cb22c5c58d82431c8a41bc8904b1fa3d22c7c7718c81173a459c8c58b6716f634546838d291a4e2c8c8b4831b21be149c6c38fe31c9e0c6c5ce91c31e863b046ec8641001a2ba471590ad1cb614bc7c24fe39c8a451c8a28ecf06b629748058fe31ab5437e86f8dd500e2370c69e8b3f248a408258fcf5319ae089415a914b1baa38e47bd8d97163e2dcc5e6922b1b85356e45c87871f5e356c6324fdf9fbe42e48824fdf963e2a4c7ef506fa38641bc8af8eb72206013c7338e64a17732049168b870a2a348466b8f531bd2468415a914b1ef6084c6cb4e77a5d239fa8e6c5151bed3ff66398d251bfe2dfc5ad8e5f0c823b047229256a037393c16d901aa3433b8c5d48de9170633f428a8b11224a2c345d2cd0d1a1e2e925ecd22d1f0e2f647184b019bea31d467c8b2b160234ec5768baf0a5646843e78ffd239a272473b90bb1b51342e6fa8d0d1a163b3291bcf0f246d3ec66358fb098bf393c337875518bd30fe61f8c16a013402493d4cb784263ac27d9ce4f22ca211c74251ab9dc634b45c591aa9d63393c7588f54974b3b8c6408ba517423eca6e6cc731b9947c68658e4f19423d525f5cb431e7d31a6727931d14fa3fda7cdcc730ac23e6a964c9591bed3f366038df69d63313c5fad1351b9d41e66028c03208d325e63a8c969c1b393c8f78f550f0e38348f78f551b5e1e741ad907917ea3ac49648fcc9c1b)))) (q (q (ReplayFast.packedGroup 6 0x40128afcdf71b824af41488ee323d22e2c5d4926f0b063e1a804ce7f19e333e40fe8b8d9a763b32633d0e118ce439277bc52f1ac13b6676c90d898cb397c3208ec11c8a436280ecc2f1ace271480e4c3d980e2c2a76cced91c8947c675792069c7b38f49834ed99db23b02776c0111dd93ace0868eb2a27b163489e4feb975a198c7f54c87a16635847648c86a0672ebc69b86f320653ace782809b1d62273c7594d3f9a7e35c437b8faea4ef2eb46eb5101a60a3b8c88091e8a4a7250c9299271075649dc8f84dd39286494a96ccfb321963cfc96c4e85a5b23a148658ca123b6374a91bcd291a4a48da603d24d225e34f48c98b3b231f43746ee87891c4a0d448c7512f9bee44bc77491471d9e313c5ce902f180e477c9268b0b25de35ac8c98c3d0976319477b8ff51b5e459c6e783510c224a647658db11e1a364405891e909063a92603d12f260e39b47608dd70c8131969778b3b232630f425d8ef71fea459c4b48d7d1cb63192897c4ab1bee44bc92691930dbe149c6ea800d1bfe462c7a18d5f25bd44be722912f13ce4512897ce450956374486c9007249a464c29386811baa3ce4006912ea49b3b8c9268c071ad633346fb4c3b8ea23ac2603cc071bed3ce66028c031e71301e60390d9200e49347678c4f260a30ec771926f175240bc9748ccd261a2f145c6839d1c623e1c5ec8db91d62373c84184051fae15e42f98de923d22ba41e58cf10f46396c4b2915f2011301e9268ee31c8a3b043208df7199a301c613800c980f397c77192e91cfe49347679305261a3f5c6038c1f1e9a248c8f491011bfd3d366c08c27223533365d48b9d260a49bc8b48b0b1bd22e0c88091c5199a3ac41ce8f4c9727452c8a38cd71dd142ae2b684712155493661d8b431e062d1c5a28c0518062c149268ed298773b8c61d8b931722456c8268c3b17d63c648268c3b17d6391476086411cbe3b8c85d90b5197e406278cce451d82375c320515ba3d2456c78c8c270019456e8ad9168987737dc9828ee324de2ea461d87e121063ac46708dfe98773b3c81793051876362c6d08de9220247a466692fb03a245a46b58d4915d2396c73b915f9b021e746325101a4de160c8808ba91bed44065c18feb1f0e44f62028eb0999b3b3c62793051bd22e0c9378cff199a2ea497491c51d62373c3a893151ef60cec71c8b55227a0fd4880515b8b06456a78cccbf1ad62e445c98c3b1b163c3478c8d9122be47a451385831f2d32fe35d8653215542d68b490a11bed456e35c92771f2940666b5926f1e322ba47658e5b20321ddc8ad90711d1237da80cd0191bee2cec85a91370be6345c73f879d197d3a2689b8e7ea1773b8c93787e1165616dc65a8c752609420e69b90b498eb2eb46ff8b8319c23e1c7588c75210549be09b8df69fff38ac3204eed99f23bb264ecc9d095629848288e2b21b249ee3208ec11c893bb62578eeca5df125459d4c599d4e1e1c71290eb2032358459d52bd8fa621048b350db96863b3c74a910898db001c1168d7f0b2231b495e90da9ebf194c7af8c58a5b71fbc59d5193a326066404e90ab1d9d49a61f692689a7b0aec59d4e71837a39c28aacd8122a937560388dd51a79496e6049256a35f45a4806802b22693cfe10988c71d612fa679f8be8a457470c8e38f4296272ea46f48b8319fa469c4ac8b131ef60cec8144c9f99fe2df41a08d2919ae2c8c892922b193d3a7e69989590ea23f42788ce9f1e212e266398b88a01b393c8064eb39d6646ba7c1ceb31f052d6e6398b5aa42b485492d522da45a4b6a985cc732615471691691c4a38f31cc8e34ee39c9e33b27d3cfa71dc548ae9158ee2a62b4c5477151fb98e647ea884cc731895326e64d8ee296472c8c77151639c9e458a935d26b1dc549a69348ee2a59b4b347715137a26e3b8a666cccd1dc52f1e5e38ee2a143428477151a7a34e3b8a77ad22d1de94ba69748ee298af393c62b4c81990244228b7cc7322dd37d66fa92eea217393c88550b5a16a3b8a8c9ce4f2325462e640918aa4e348b4938513f98e644fa886cc7322193d2e6398f4a9d2b393c8b24e039c063b8a8c3cc75230d3fae9168fea9bbf393c6ef530d9c9e4c3297dce4f25f54b069608ee2a48331cc92051e3a3c63b8a8edd1db1dc54c76727931c9ba7393c6e95125a24a3b8a804ce952011330e6398cc2a19f433c93d4e519ca249ea643ce4f190d405e7279016a033393c80c504f9c9e413a809ce4f202542b672790ac9d873b0c8044e7d9cfa49ea627ce4f189d2f5663a8bd4a05740ac7715033a0663b8a814d0291dc532867278ca09e9b48b47a64ce1a45a33827a9cc811ea532d663a8cb49ddb37d47764ea59d663a92795cf2b1ffd335e6408cd6a1ef31cc87b4fd1a42a3f42879cc7321e543c663990f0a2a331d48a84c9198ea159261bcc750f9d3ca690a8f289d9b37d47664f979d663e5a7caceb31f29383e6fa8e0e9f1730dc7c54f89a45a3e227c3d22d1f0d3dee9168f7a9c6348b47184c7d98fa08428d0d1a11bed38369168c731dc637a45bf8d2d19fe3dec0dc833b21e640a46868b132249323e93d8a7d103239443788be8a16317cc8589112983f393c7718c1f23d22cec6378df719da2f2463d8c2316f6323c7068c91245a37fc5c18ba307da375c3208ec11c8a489c9374c91a34e402c8b48dd70c82) (q (ReplayFast.packedGroup 6 0x335c7a64ffd983e458c8b4930323d2464c6e08da70be24c747fe91bb1c7a4c1c7b48e071b6e34f496d8e2b0c823c3c91b8ec1248239b42cb8b851e522f846e64ffd9c7a45a46548ffd164d4c768b08350a6074c0c98e8ece9ed33da49378ee31d8e120c8f48ccd2606325a666d26f1dc6333497790a0999b333476086411cbe3da4763821f1952369c9378ee3225e3fdc0718b3aa25f45841a84ec7999a3b1c89791c31d82190472f8f691e064c1479e8fa71d623b246858f0321423e9c6cb8d7d1d924c147588f3d24de3b8c9778c971ed2477c6668ec7225e470c66185c1012244c2661ccb1198637fa685ce7f13fa17742958d0b1c1e3a947ca8f83166e0a245f3810521e636a45b78b6d0b7e32445928b48998744248b78cc31a423ba48bd4fa79e7a3da47d38ccd1d82190472f8f3d1ed249ac73f8f0317923f349378ee321424bbc64b91df0f3a2cec5368d611c4232ba7d3d1e9206637da79ecf031d9e3334763912f23863a547648bc91f9a49bc77190a125de325c7b491df260a3ae45368caf22c20d42764d1e924de3b8c78190a125de36fc64b8f6923be4c147638ccd1d82190472f8e591b2e37dc75c81dd097632bc308896921a241c472d8db11cfe3b2479e8d3b1cca3e9c0da8ee91d9a33dc6a650a19ed245a48508df6992f3b3c9378ee31ed2458c8b490a11bed3c0e7b48f03165616dc64b8baf1bed3c0e5a18f03168e2d147639005228e149c774526fa60e3334763912f23863da49378bad0fc2479c5ec8f8704263ac49828cb51726451c6908ee89d8f333476086411cbe3da47638df7167630f45d791c325d23da47638b0b1ade2cec4ea8df703ba33347608641257a38147638f69161630e46b78b3b1c4a361c6334e0586a23744847916714da38148ef8ff71b4e2f52974cee324de1f849748b8b1cfe3e1c6dd8dc11f6604648f4915522d137464ea90dc9d8f2e746fb4ccda60e3da472290d9200e33347639147168237448ef90051bfe31d47368d6f1a02052c8a2835b1c0a4402680d307199a31d47368d6f1c8a43648038ec71ba23da45a090051bfe185479c8c31228e477c59d89c513aa38148898c59220131d67638e4521b2401c6e88b410a4e4012763cf69165616dc7638ee324de32d43f08c752609438662c90e09d8f4c1c66680d309563b1c7368b3b1ed234047028baf2105381661c8d3d16764af47024ccd9ed245a48508df69a9b43646f24b419682495a7b4cdf71ed23b8c6a68e45199a38f46a68e451bd23da47718df724de2ea49268e07228e3b3c62791a918f6373c6568dd71e1d46a69838d4d1c8a37dc8d491471d9e37a47b491011bbe374486c90071dc62e0c9748ba9167633fc6cb8d2f164640142938e6d22aa39fc8674ccda28e33326a6cec11bae1902720cb831a4a046487981b91ef544fe89f8f429ed33da47608dd70c8135ee3a28d7b1aca1cdc6a68e409ed34c1c6fb8f6922d24af49778b3b097630cc67f8de91b4239148d490d9200e37446038d2d16fe31cc9838e2523ca43742938e6c98e70d440038ff516f631bc5919167200a17cc2938f211cda43746398e4f138a307c8b381d51846489c7678d9722ca084c01591e919da45a48898ea71c4a1e1c1a88d6118d241d2639cea720ea47a46398c4b24ad301e71e8f6922d2301c7038dd71e1d3da671e8b3b1c0e3da46378dd722ce19047068ec11a7a39148048f0f232637727b4cb3b1ed20aec6eb8e0ca01337a46928b7f1b7e451c76791af16b6495a7b4cf691bae383671e9307225e37dc4328dbf1bd2381c3208f0f246e3b045bf8e451cda3d4c8a380b91d9e46bc9854f6998662cec4e28f691bf2361c70e4f699c7a37dc59d88651a6612ec6198e0712d23fd47b48dc123260f548f486b91fa234946eb8f0e9743231c66151a9a60e39142558e6d2352433c6d88b3b13aa43746b78df7174231647068daf20112e866d88df723d22e8471e91e91676275486e8ea70f0e35bc6f48c071c0e36046eb86411e1e44fc70c885d1f463f2c6e092bd02aa45bc8c19100a3534c1c2558e6d1ade36848d48dd71c7a301c70386411e1e3b048ad4ba19cfe17746784e0d8f3a31628add3071bee12ac59d8e4522b639b486c8e0d24de2e847718c3925124af46fb877b16761e247538e25262e1e1c1a891670be629b47d18f211fee36046d78e7f250a33e476691eb1bea21f48f4835b1be6323a944cd8718cd38369838df7095639b459d915b0ef638349838df7095639b459d915b23aa37dc9448d171d4e38943c38d37183e457c88e4e0d9dc64af461c8e0d0f124c5c8b385f314da478a706cd8718cd34de6fb92891a6e345c5d48b3b22ce365c2f98cb51f46370470651a99c7a2cec6fb8e5f1cfa19046038ec1164e39148d48c1f1afa457c8b0911ca353459c8d48beb1c7a397c3208ec11bee2cec8b391a90956301c593915b257a466a5f5cee3251234dc9138d96a3c73a9c712878706a23e8c7fa8d1716f64492841cd1f23bd466e9838e5f0c823b047368c3914da391491390cf23be3fd48b08350a35338f472f86411d82301c593915b1c8a436480391471ba23b3c6cb91a91a6e149c8cd90cf2106477c8f1926f23d23b8c6ef8a6d18723fd41a88e2523a9456e9838e4521b2401c6968cff1b6e12544ea8ee31cda2e2c5d48d210956335c5918f4d9ba2) (ReplayFast.packedGroup 6 0x394432091db1d8239147a68e6d230e423c8a38d969c172cec97791691bfe3da415d87ef1c5639443208ec11c1639147a64e899d122cec25d919324fa29f47fb8e1f0c5a297412681091f7549f69838e8916764bbc8b48dff1ed238ac72886411d8239147a68e6d230e3a9c45c8d6d14ba361c93e4e89a60e37dc59d92ef22d2464c7b48e89195e21fc73e8e2b1ca239fc32091371d820d0473691871c4a423c1a88c7b22cd32be7b48b3b1bee3a2425d9193195e2cec7b490e918f532be8668c1f21d232ba744cdb70fde39f47448e50a1d30d4430889691c4a41047458d77230e43a476086411c5629f46c38fb4a1d34c1c97791691bfe3da47228e6d1e9a361c7288a7d1f69461e6b691d498f72cec25d8df71866464c7b48ff51fee2dec6d38a7d103239f47158e511cfe19045768ec11c8a43648038c7b16522f1263dcc7b230e43a2724c3511d964b7a6edcddb1f454bbe71e930725de30cc8c98dff1c0e3da472491e9167637dc92b901f167612ec6fb8e4923d24bbc61991931bfe4b6c6e88ec10c82397c6eb8b971b5e186c73f8d3b17222bb48b09079209a3b341a8877719ee3fd49688c6f1fae459a6e8d30725b62cec97791931c8a37448c790d914c237928c7ce6d21ba463c1ed8ea7211e2e3477887871af6459a92bce7d1c5639443208baf1d82481c72292571602347c73f8ecf1d2a38f46c08df725de30cc8c98e071ae232c40aa80071c4235a489a8f0f0bc240ca74ace951e1e463c7368a611bc9495e71e86411d8239148c98e071ba2495c83c8d7121b61ddc7738f0e9d2b436c74a916f22f537469838e451806374459f8b411b85374683c8e6d0f1237425c8d2ef232636c45c8887d1b2e307c6be8d46971b38f46ff92db171a39248f48dff1b36436c89f8e4524ad2e3680f8df71c9247a4703913f1e1e2c9c7228dd7172e36bc30d91451cfe33dc2958aed1719407e5ce8df69c934bbc8c99161184e001c72490171676407c6b04b979ed238ac5cb8dd6a03f4c1c80f8c031ed214bc71586411d82481c8f88d6f1cda41445308de4a3e34c1c7b4852f1c5619047608b3b25de47c47b4852f1ca237dc73e879d1cfe2bb45d78daf167612ec80f8c031866464c8288d1f19e23bb464e8db11b2e20647fd92ef257a2cec6fb861112d24c5c72d91670be63e8c7908d811b5e39fc9428eed23d547c673691d520f21e22828cf691c5619047608e451ffe4c046e1d14512d6370a80fc35b1ae24bbc59d8e211ac2407c3c352dba5b61bdc6b88e210dee4b6c8c98b3b0be63c8461387869c4330cc8c98b3b22ce12ec60f8d7d1fea38847d052d1a5a2414486d91f0972f37ac9818b3b172e2cec25d8c331bd64c0c60f8ff50c2225a482093171d16396c7908c6b174602446bb4ba39b0e3eda5cbd1670be63c848b08006a27f44fc8e14c3797222e5c61b53039bee4c0c8f491931dc637045d6866317463e1c5c18dfea6074c0c148831b22cd32fe981930d197e3b3a5d1d1931dc62e8c5c18dfe974737045d190331b82464c7718663175a3e248a893051d6210fc6ff5151a3263b8c3318b91172e45427ffd0ab1cb2110c7b48fff1bd142ae6f48e5f0c8137a659f8ec11c892cfe59f9256a6033f3c3208ee51cb2110c7b48e2a9f9f2d047608e449dcb3f3c7725303a6064c0471e930323263b8c8b492c91d9e4c146f4930522d242ac6ff4de99bd22eac59392fb23d2458c96053039bfe4c0c9828ecf23263b8c8b491a725f647a49608ba91bed469e71e916926063b3c8c98ee325923da47038bab1e1e38ac8e191931dc6458c9838e4521b2401c98290ab23263b8c5c18ecf189e4b246e08f871ef647146fb8eb91b721e8c19d8eb11b9e33fc69991a7195234bc98a8c931c72327c4ab8b1316aa39b48648e71185a271474f90151a2a49da960d1931dc62e0c9648dc11ed23e1c8e28df70e863ac498a92c110fa03246838e9ea2c72ea46fb52779c4a3142855d1931dc64b246e08bad238a37dc7588d331a5e48b498a4baba01a39045d59134a607464c7719169260647a48558dff24ee39148a35277a5923b048e1864124ee3902981cdff22d237048c98ee325922e0c9818ec10c823f7c6eb53039c8a451a7efcbad0cc63e1a683cba9234e341c5c18f871ef6198c19d8b131fbe380a8c9cdc123264c0c8b192bd22d22e548c98f05238634946e08dff16fe43dc6c8930323d237348b7922b1ed23b043208e2b25b6458c05c8df71912451c8f68ee91ada350454b8973235a47d25cacdf723d22e445ca8ffd1a663b048e186411a4a397c73f89311c1e2e8c7e84ffd9c8a451a644c3411ea53c168b18e45244d458e71e930323d2464c6e08e0722c637a47828c891bae3c3a644d10924ad3c168b18e451d82375c32051639c7a3b3c8b19169260a4c0c8f491931b823da47038f051b2e3ac460f8c891ffa48dc6ff91fb23862c9c7878e451c5648547b48e2b1a7a3514619916923d23c146cb8c1f1aea4c147598d4d164235b46a087891d4e40445f98bfd208d485673f852b126248547ca8d2b1062353475a8ca89d673acc62e52158a5624c490a8bdf1f2948de767916322d24c0c8f48f05226a464c91b8e45238640346ff52379d9e458c8b4930323d23c149828eb1232637fc8ddd30723f63d348e18e6c9e9b43648038d2916fa37dc96683411682))) (q (ReplayFast.packedGroup 6 0x42046be8d7b202d3c3e7288dd70c823c3c7608e45244e4c1c71e8b671d8239b47228c331dc637fc79f91c71c324b248b48c331dc63cfc6ff8e711ade47d472091e922123172913d227260939062978c58a59330cc7718dff25923902889d30716ce39b47388c2d1c8a4c0c59d89c512ae16b48e29169222642c43c48ea722ce1e1c60f8d7d2532306488f51c5a38a451c9824b6b9c7a4c1c6ff8b6b0676361c5b38ec11cda30b47228c331dc62e0c7038f69228e4c148e291691dea47a48708e2b1e1e3cfc9838e3d16ce3b047368d6f1bfe0cec0988e4518663b8c5c190f3238e3dec6918e191b6e45148fa835b18b13bd689e8ef496d74c1c5b58ec11c8a43648038b671cda37a47e78b191c7a361c6168dff18663b8c5c18e071ed233f45889029235630dc6978f0f260a38e471591c5201645a487091e89633401458c8dff18663b8c5c18b6b1c063b047228c5d1c7a3b047229147260a2c6c58a8c331dc637fc7038f691f162c9c5c18ba1196e2d6a593cf0f164e38ac654930718663b8c5b38ec11cda39148a39305162a3ec47678c4f1b0e43648038c2d1ce2315c70e83db1c4a390c25c8bc5260e39148a39305162a361c5b38e6d1bfe30cc7718b830f2e30fc8a291e910fe2ae47518eb8978b2f14059844f1bfe2e0c7708c1d1b7231f46cc8a390c9e23b46e751c598663b8c6ff92c9238a34c475850e19ce235bc29790e09b7336e46d28fec9dc3113c7704b6ba60e38f46c38ec11c8a43648038b671cda30b46f48fcf18663b8c6ff8e071ed22dac5978b2b1652451c8028bc518ba4c1458c8b1516363af49838e45228e4c145b38e6d1bfe436c60491e9228a19f45a891cd25653af67878b271c563ec462b8f8b1952113c75e4f8b9706250c3d18f8b16ca31f27d8c9c51d7147364e28eb896cf38f46ff8c331dc62e0c7038f6916ce47347d893011ffe38ac7288641175a3b0472290d9200e34b49838e3d1a5245a47b48fb11cfa39446198ee3239a37fc5c18dd319522cec2d68d951c56190495087451aca4c0c8c58c2f1c3634d40068ae92146382465d8def213d34b67878d2d1a423d4c66b8225200a2c348144fb198663b8c7d88ba91bed3ec671e93071f6234846868d2922d237ac6198ee3239a36546ff8b831c0e3e1c6fb8e3d1b823ec46938d211a2a343469491691bd637fc6198ee3239a462c5c19125167636747188b3b1f62345469491691bd630cc7718da7130e47a42978d871f6a03848598d6121d6459a718ce311b0e1e8c8f2852f0dee47a48f691a0a3cb47943c380071cf63b2c7db89571952397c5938641185e4b9a7c3cf871ef6369c3d1833b1bee380c8928d870ee22cec6ce90cf1bae32a43208f0f12ae4a8465f8f6b1d5234d28d0d13d2609479659d8f211f4217cc6be91669f6334a48b48deb18663b8c8e68dff17063ec46198ee3239a37fc5c18cd71ea647941128df723422c349348d0f19353ec67a984b9000e0ad46c38df717522cec7188f7b1b4e261c6e091e90a5e3ec47904d2998663b8c8e68dff170634a46fb8f5319ae2ea45e382b5229647147bd8c3b26094c566198ee3259237fc5d691c51a623ac48a393049a6330cc77192c91bfe34bc69893150ea248b46fb4c3398662e746fb4c3398662cec7058d33138a3a2483c87889d13361c70e4d33a60e34cc7448e0b167612ec6fb92ef22d230cc8c98e6d1dd23b043208dd7175e476c9838d331cda3b043208dd71ed238ac72f8ee91d12382c59d84bb1bee4bbc8b48c33232637fc53e8ff706a2184470f8ecb220e4c1c59d84bb1c16464c7b48d331cda3b043208e2b14fa3fdc1a88ecb1bee375c5d78cff25de2cac68f8ecf16fe470c74587ff20f53a2e9838df71a6639b476086411bae2ebc68f8ecf189e2cec25d8e0b23263da47158a7d1fee25a474586112082397c72c8ee91d124bbc8b490cd1b9e307c8388d771b0e3ed47b58daf0ade367c4ab8e651952353462e86eb143a23cc7955107a28a441c8f28d2b1d9e403486c9007167e37fc92d91c320f607443cb8f38a01b43348068c1f238641c473f8aed19ee0c6475f8f111b62354c88d51dba3d2476c7598d1f1b2e307c98e8ff49d6745148838eb326092dfe8b48dff1a5a2dfc8d7902902624c2a699d2ef22d237dc6998cff1bfe2df46948c891902461c05c8b411a5a3734878930b235e3b3c59e8b43229629841aa8b0f1d3640ac59a823e968337fc97791691bee461c6409193168239147608f43238619046af8dd725be4b346ea800c96834bbc8b48dff1bee461c7448b41167e4364803900514c23532744d3071c162cec25d8df725de45a48c98dff1d1247a48478dd70c823f3c6f48ec11c8a43648038d631c7a423c6eb86411d8239147a68e0b1d1247a459d84bb25de45a461991931bfe381c6598e2506a23fd47fb8c6f098e459c6ee8f0f21b613e47cd8be89ac739b48c390051c7a19046998c331bfe381c5be8d29191232041a08b11017238648928dcd1ac62dec7878e491fe9423e7058e8923d22cec25d8df725de45a461991931bfe476c5d7908f1e9a30cc65990790f11423e84792cd1a3e3ba49828d971d62307c8dd8ff51ad20d42847d16923b6464c8478d97183e3fd48b08350a11f452c8a38ee9230f2df469481cd19113d369838e0b1d1247a459d92ef22d2464c6ff8f691c56) (q (ReplayFast.packedGroup 5 0x4bf466d8d8713ce334c7f28e7d098e113c07684f3074a3b0c79790ed24a6353c7428c8b201d35666b38d591ace4bf47728cdaa5fb359c802896b1a993b96401896b1dc935ae8678c27001a41346b38d6b25fa36fc8858dbf170e3704986872718663f7c7aa4d599cbe19049038a611ab1359e983904d1ace41e43c48c2d22ae361c63351579bfe300c6028c2d1ace41e43c4909f22c2309c8ab8c351b0e4392826cb09209930d66018d731ace30d46a2800d055e100488b8f2f182630548088b9918c6404a8abd0790f12199c6c3915697eb00ac0dd8bf5189d396672c8f391a9a397c3208ec11c8a2cac28a8db7127e31726dbcc311b6e0e1437b8d71170a34846e690f11b2248147d788b919ce387c26391bf20363fda72cce591cf93ebe6b88faea40b36dc6b892051946356c64383951e4d3ebe7938faf0f0e4a32595cb851a42335c59590049e7329844b590049cb312ac29390049db3396476c4c659cb23192855d0ab1e71486e72c921a961339645844ee59dca42ac80150cf9cb2433a769d0ab1da5397e72c8e5e9d873da47614e7d9cb239f2802cee52156401270cce191c79432e8558ee510f2432a983ce59260e397c3208ec11cd9432e3cb90049eab3d548654d4d9cb2397c3208d4d1d823912619d10b0a2a30ca7d0cfa11e4235f46bf904f0be642b2619cc33261a47ba595cb7d165633f45d29268986732848f750ab9cb242aa772cee51cb339647b4c4431ed230cc77193151c5639443208bad1d8239148e293071c0e2d9c7b493151c5619047608e6d1ace351465f8c2f167627144ea8c511bba1e245cf904ea38b47148b453159c0e32fc98a91691bd635ac6fb8d45167640746ee8789173e413a6fbcdf7260e451c7678c4f16ce39b476086411bae381c98a91691ad637ac65f8c2f18663b8c6ff8b9d205e376c9839147260a2d9c7368ec10c82375c72f931522d237ac7038cbf18663b8c6be8d811f9a365c73f8fd724d62ba489e8e5b1dee47a26edcddb1f9a373c5e48c1f1fd647a429791771ebe1e1c2e090a51cf643448388d871aee1f6c7da4ddb9ad63f5c2f98ddaa28f2d9c7749146a62b4c1c5b393151ce2381c6b391d51c0e359c65f8c2f188237fc7538df9001a43bc78691790b12405c60f8c15173147568ea8b3aa62b39b47748ec10c824c546eb4e0798663b8c7038ba91bed381e71e8e071ed23c3c5b58eaf259245a459d8f6916d619047158eaf16ce30cc7718deb26063ecc79f91e9260a14bc8a38ee91ade316486e53039ed22dac3208e2b1bd62cec72f930318663b8c6ff92711952444c2d68957245621743a28d6520fa405485781e31f46) (ReplayFast.packedGroup 4 0x37fc93d8f4b1b2230246a6910d160a348483c8dc1219e30c45fb904d19424b646b8835b1b0e45d461388b8a5b34b6472f90d522c231b286ac64121aa3964903900697ef49ec8868b0517ee34847a590791b222e146328f55200e401466b8cd307e2300a669cd8719a52e166ff927b1e9636445c28d4d1db2401c88690ab1a4241e46e08e7d209a34fc6504e7d98622fdc7aa8d8719a612ac6014cd399a603b473e4b05a4362c12826cbf5209939668268e5918052e165308c029a4341346908b8516b54436690910d20993d2e6018f4b20993026604904ca0f31e3c8264cd798062e146908cd699a7334c83c8af0960b30145824d3f980635c46c384ab1cfa34fc37b8c031172068c1ca90b31f42317c2558e7c970b300c5c2904c9a43300c690904c9807300c983904d1ada353493d8c091bfd35b683c8789184e22e43388d6d1e460d4c45482af2309300e9838c0518062c14632921b200e432c6f24c03980a300c8268e5f0c8230b483c8789160a319476090071c8a450462e8b891c320abc6c38cb8a4f7397c93d8c5ca437300c90d8ed30c82481c80352d9a5b241368268d73184e19c400688b91b0e30026b9cc03180a35cc867907915e2309c006904d213e359c6178dff16fa35645fb80d11ad64bf46b38e5f0c82481c5308de4a5fb)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40000001000040080042000004000000440000000040400000400000200 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40000001000040080042000004000000440000000040400000400000200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have b67 : plus l z d 67 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 67 = true ↔ _s 2 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j12.mp) (eq.mp a))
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
  exact peel_all [9,34,58,66,102,106,134,157,162,175,186,204,234] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b29,b33,b51,b53,b67,b78,b81,b87,b93,b102,b117]) rfl
