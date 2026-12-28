import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 846815668756377456688769843222)) (leaf 132507192058031)) (.fork (leaf 107211712913411) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 1158785629363652716749034913876)) (leaf 112707257376845)) (.fork (leaf 52212482138) (leaf 50467438656)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 1109271653573455062323789299776)) (leaf 4588001)) (.fork (leaf 1247920940039705221736103870584) (leaf 51129237069837))) (.fork (.fork (leaf 106115288719541) (leaf 4506063)) (.fork (leaf 69827243729007) (leaf 4374811))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 625)) (leaf 69823350956063)) (.fork (leaf 106115691372719) (leaf 70926889590897))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 657)) (leaf 1129071441495734758279361364040)) (.fork (leaf 55073325) (leaf 70925010329689)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 443777786579)) (leaf 105015105904687)) (.fork (leaf 4235779) (leaf 66527500509225))) (.fork (.fork (leaf 40132468775) (leaf 139103053717709)) (.fork (leaf 39033266823171) (leaf 1049828770395719859609753681960))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 67626072694811)) (leaf 124808194449539)) (.fork (leaf 4292909) (leaf 141303956119745))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 56515293)) (leaf 4440493)) (.fork (leaf 70927023611969) (leaf 136905775325399)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 34638307581975)) (leaf 822024830477183337389646970892)) (.fork (leaf 911196409186092210184164016208) (leaf 4334095))) (.fork (.fork (leaf 4424185) (leaf 99513654550581)) (.fork (leaf 86322065793051) (leaf 57809787))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 445120127705)) (leaf 140202833862815)) (.fork (leaf 55528894341157) (leaf 4424081))) (.fork (.fork (leaf 62125695672337) (leaf 41877512257)) (.fork (leaf 138003407855771) (leaf 127008962797667)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 22541666164741)) (leaf 30238650343447)) (.fork (leaf 4522497) (leaf 99513654517813))) (.fork (.fork (leaf 53017886822) (leaf 4522493)) (.fork (leaf 136905372803303) (leaf 4440477))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 11] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 1084509830141125496230477217846)) (leaf 48934106603603)) (.fork (leaf 7194383321030331514884) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 57432909)) (leaf 56138415)) (.fork (leaf 141303956250817) (leaf 53328528793617)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 58384737)) (leaf 121510330736837)) (.fork (leaf 50601672770) (leaf 132506252353743))) (.fork (.fork (leaf 4571523) (leaf 4522391)) (.fork (leaf 1228113899115955198964373258352) (leaf 70927023743041))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 62126769446957)) (leaf 69827243532351)) (.fork (leaf 58203051) (leaf 442032743119))) (.fork (.fork (.fork (leaf 55450203) (leaf 4456849)) (leaf 4522465)) (.fork (leaf 140204713140347) (leaf 132504104607917)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 119311441272983)) (leaf 53942691)) (.fork (leaf 641) (leaf 4538829))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 1208304440598833875863278518376)) (.fork (leaf 4407759) (leaf 4588003))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 123709085556937)) (leaf 911196408632676376074215096368)) (.fork (leaf 4358513) (leaf 114912858316945))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 105015105872015)) (leaf 53582199)) (.fork (leaf 473577759523) (leaf 1143923699357457876775989264462)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 62125695688749)) (leaf 140200686117039)) (.fork (leaf 68727060930605) (leaf 5014111))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 58384727)) (.fork (leaf 138004481663099) (leaf 47830836387863))))) (.fork (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 136904835915945)) (leaf 955748349207967563039883952259)) (.fork (leaf 140203907735727) (leaf 70925010083873))) (.fork (.fork (leaf 4587983) (leaf 851768033450220264447797690392)) (.fork (leaf 136905372803273) (leaf 4391293)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 4374849)) (leaf 95115071070253)) (.fork (leaf 129207986053219) (leaf 132506252353681))) (.fork (.fork (leaf 4227361) (leaf 138005152948451)) (.fork (leaf 57645927) (leaf 45099130993))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(endC h 42 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 127007486189767)) (leaf 54876693)) (.fork (leaf 120407060602907) (leaf 132505178579089))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 110512261243017)) (leaf 4210991)) (.fork (leaf 68727597867061) (leaf 69825498701903)))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 55040553)) (leaf 130304007577645)) (.fork (leaf 140204578660475) (leaf 4342033))) (.fork (.fork (leaf 53926305) (leaf 61027123585039)) (.fork (leaf 35737953558581) (leaf 931005867666333557035696324664))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 67627817787491)) (leaf 58006419)) (.fork (leaf 444985893593) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 112705378295877)) (leaf 14844816416771)) (.fork (leaf 58384761) (leaf 53614971)))) (.fork (.fork (.fork (.fork (leaf 4260207) (leaf 4268551)) (leaf 55958169)) (.fork (leaf 693292364427837485998026178580) (leaf 55810695))) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 141304358969537)) (.fork (leaf 4424169) (leaf 4358523))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(monoC true 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 4211019)) (leaf 40669405231)) (.fork (leaf 4571573) (leaf 4227345))) (.fork (.fork (.fork (leaf 4506097) (leaf 54499815)) (leaf 455590388467)) (.fork (leaf 655) (leaf 460154348287)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 112707257475149)) (leaf 4342043)) (.fork (leaf 66526426865689) (leaf 141304224751857))) (.fork (.fork (leaf 4571561) (leaf 57731139264581)) (.fork (leaf 792339658304644129070137081888) (leaf 708149458509379421723259224078))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 105015105904783)) (leaf 4530727)) (.fork (leaf 4473267) (leaf 4522489))) (.fork (.fork (leaf 56367819) (leaf 121510062301261)) (.fork (leaf 4432411) (leaf 58384687)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 140203907735783)) (leaf 4456953)) (.fork (leaf 120406926319643) (leaf 47782756376))) (.fork (.fork (leaf 53332690051161) (leaf 43085619283)) (.fork (leaf 29140078370853) (leaf 1163730740281207899548793618518))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(endC h 22 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 1138976170440675999679115264076)) (leaf 98)) (.fork (leaf 4276601) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 455724622579) (leaf 119311441666201)) (leaf 69823350956087)) (.fork (leaf 132505178595533) (leaf 467671458581)))) (.fork (.fork (.fork (.fork (leaf 4276519) (leaf 117110136348821)) (leaf 629)) (.fork (leaf 53332689936415) (leaf 55417431))) (.fork (.fork (leaf 48453926946) (leaf 85221614641283)) (.fork (leaf 80823433846787) (leaf 43891023967))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 461630923525)) (leaf 43432789811215)) (.fork (leaf 132506789404841) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 4473257)) (leaf 4407803)) (.fork (leaf 55530505150469) (leaf 4424137)))) (.fork (.fork (.fork (.fork (leaf 53332555800661) (leaf 4440525)) (leaf 4596271)) (.fork (leaf 4588017) (leaf 472235418401))) (.fork (.fork (leaf 4424109) (leaf 681)) (.fork (leaf 58186665) (leaf 52642485))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(incC true 0 1 1 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 4358445)) (leaf 123710025179351)) (.fork (leaf 62125695672361) (leaf 478410187567))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 85218258296859)) (leaf 40133315338247)) (.fork (leaf 4210975) (leaf 945862961526514563876414799934)))) (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 106115557138605)) (leaf 114912858317001)) (.fork (leaf 443643552467) (leaf 125906229502117))) (.fork (.fork (leaf 55531042021381) (leaf 452771472107)) (.fork (leaf 615) (leaf 990405230067978467210733617168))))) (.fork (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 577)) (leaf 45631544647683)) (.fork (leaf 127008828317795) (leaf 13745036271623))) (.fork (.fork (leaf 140204578889951) (leaf 4506089)) (.fork (leaf 35738356211759) (leaf 67627683438643)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 137997098901595)) (leaf 599)) (.fork (leaf 58384693) (leaf 226))) (.fork (.fork (leaf 132503030849709) (leaf 4440451)) (.fork (leaf 99509627953173) (leaf 140204444672215))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 4522453)) (leaf 46732801122309)) (.fork (leaf 817101480593356629586108497930) (leaf 4358465))) (.fork (.fork (.fork (leaf 727958917284660587363893002246) (leaf 4292877)) (leaf 96218475782191)) (.fork (leaf 110511187435657) (leaf 452637237995)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 133606435217507)) (leaf 114912724066449)) (.fork (leaf 58384725) (leaf 62129856700463))) (.fork (.fork (leaf 43756789853) (leaf 476799378221)) (.fork (leaf 135801968320663) (leaf 1188499817268455151218130681952))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 53328528744465)) (leaf 1143928535060736335292688089166)) (.fork (leaf 42686259806) (leaf 55990941))) (.fork (.fork (.fork (leaf 58384681) (leaf 473711993635)) (leaf 87421577486363)) (.fork (leaf 4497955) (leaf 66524816023605)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 53331750412305)) (leaf 70927023743073)) (.fork (leaf 4489725) (leaf 132506789404873))) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 8246941245443)) (.fork (leaf 35737416605737) (leaf 26))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 3, 51, 83] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [83, 75, 123] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 119311307448473)) (leaf 55253571)) (.fork (leaf 51407077454) (leaf 4571545))) (.fork (.fork (.fork (leaf 4325665) (leaf 1188490447982663666200514658400)) (leaf 69827243728959)) (.fork (leaf 132506789388457) (leaf 85218258280459)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 53025075)) (leaf 141304224555201)) (.fork (leaf 57105189) (leaf 1064700371882249584611865968686))) (.fork (.fork (leaf 58384741) (leaf 132507191861423)) (.fork (leaf 4309265) (leaf 39058595863))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 127005338443943)) (leaf 439079592649)) (.fork (leaf 136905641205941) (leaf 95110776053773))) (.fork (.fork (leaf 16079800114231795843) (leaf 435857973953)) (.fork (leaf 121506572230797) (leaf 132506252353741)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 4465183)) (leaf 55056939)) (.fork (leaf 4432411) (leaf 17044242358287))) (.fork (.fork (leaf 55614063) (leaf 4506087)) (.fork (leaf 645) (leaf 66526963769429))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 140202833862863)) (leaf 128104447402121)) (.fork (leaf 4489697) (leaf 128108608643239))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 141303419248833)) (leaf 871577492225609516479488393296)) (.fork (leaf 53331750035473) (leaf 112706183602245)))) (.fork (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 138005018534011)) (leaf 454248047345)) (.fork (leaf 14844279480323) (leaf 58384657))) (.fork (.fork (leaf 17044108140551) (leaf 53332555735073)) (.fork (leaf 106114751783085) (leaf 55974555))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 53332287299657)) (leaf 62129454227497)) (.fork (leaf 96214716899367) (leaf 18143619719177))) (.fork (.fork (.fork (leaf 435992208065) (leaf 841863304062557166928214392852)) (leaf 4301323)) (.fork (leaf 47830836371463) (leaf 123709622395033)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 66524279119897)) (leaf 579)) (.fork (leaf 128106594902153) (leaf 827006209981051255601953849358))) (.fork (.fork (leaf 35738356211743) (leaf 460288582399)) (.fork (leaf 135805189939383) (leaf 53332690001999))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [8] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 72019286745091)) (leaf 57088803)) (.fork (leaf 851768033450251791294590943256) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 1262776220732490710621275799678)) (leaf 4456945)) (.fork (leaf 583) (leaf 4571565)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 86322064891931)) (leaf 985462536780692576485103419406)) (.fork (leaf 4325729) (leaf 4456911))) (.fork (.fork (leaf 4391269) (leaf 742796666782183246296282071052)) (.fork (leaf 4309317) (leaf 881482221023039860632889884708))))) (.fork (.fork (.fork (.fork (.fork (leaf 65425170161703) (leaf 85221748859011)) (leaf 906244044492244896076461097006)) (.fork (leaf 99515801968661) (leaf 1228113899115955198964373520496))) (.fork (.fork (leaf 476933612333) (leaf 35737416605713)) (.fork (leaf 871577492225609516479488393248) (leaf 92919001391241)))) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 737863646672391243276268879882)) (leaf 4555235)) (.fork (leaf 137997098901619) (leaf 1247918824308831417896466317432))) (.fork (.fork (leaf 57465681) (leaf 4555265)) (.fork (leaf 68725718556749) (leaf 443375084243))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 55 [53, 51, 63, 39, 23, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 53286355050)) (leaf 132505178546321)) (.fork (leaf 4374801) (leaf 58384695))) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 66528305913909)) (leaf 85218258313243)) (.fork (leaf 4506031) (leaf 123709890863261)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 137996964618331)) (leaf 1158785629363639204299945443412)) (.fork (leaf 4522451) (leaf 4456929))) (.fork (.fork (leaf 139104664330421) (leaf 15976151900248694787)) (.fork (leaf 713101822022495500225963294736) (leaf 7147429601283))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 106115691323567)) (leaf 4440573)) (.fork (leaf 44535388905489) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 51809779796) (leaf 4489665)) (leaf 46440415236)) (.fork (leaf 4555177) (leaf 4555249)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 61027123585063)) (leaf 53332287299617)) (.fork (leaf 53823291506) (leaf 43354087511))) (.fork (.fork (leaf 136905372803241) (leaf 698225385127853240133640929290)) (.fork (leaf 139100905971885) (leaf 50064736314))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 32, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [87, 88, 95, 96] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 46574649350)) (leaf 52822711)) (.fork (leaf 767577834835412069279418597398) (leaf 133))) (.fork (.fork (.fork (leaf 40133852209159) (leaf 931005867666333557036501762104)) (leaf 5218380)) (.fork (leaf 53959077) (leaf 679)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 1064700371882249584611597336622)) (leaf 4473241)) (.fork (leaf 35737416622125) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 139105067229307) (leaf 4309291)) (.fork (leaf 54532587) (leaf 140203773255855))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 70927023808609)) (leaf 53332555767885)) (.fork (leaf 4530727) (leaf 58384765))) (.fork (.fork (leaf 4325695) (leaf 57269049)) (.fork (leaf 85214231748619) (leaf 4555259)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 464584073995)) (leaf 250)) (.fork (leaf 29138736029701) (leaf 54893079))) (.fork (.fork (leaf 31339772813353) (leaf 53746059)) (.fork (leaf 827006209981051255601953816590) (leaf 136904835670185))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 3 (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 22541666164743)) (leaf 4440531)) (.fork (leaf 130303739125805) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 132507057823917)) (leaf 140204444672231)) (.fork (leaf 11545476112387) (leaf 141304358969585)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 4440501)) (leaf 53330676293649)) (.fork (leaf 53008689) (leaf 53188935))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 472369652513)) (.fork (leaf 69826572574767) (leaf 441898509007))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 2163392811492445440261135065858036871672676356)) (leaf 639)) (.fork (leaf 647) (leaf 4456897))) (.fork (.fork (leaf 4407727) (leaf 4268551)) (.fork (leaf 101716973494325) (leaf 4211043)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 138005287166179)) (leaf 131407143362735)) (.fork (leaf 22541129293829) (leaf 4440499))) (.fork (.fork (leaf 96210421899303) (leaf 62128917192783)) (.fork (leaf 141304358985975) (leaf 911196409186092210183895384112))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 454113813233)) (leaf 56171187)) (.fork (leaf 1010214688548219814063071363096) (leaf 66526963769431))) (.fork (.fork (.fork (leaf 4563499) (leaf 106115288703129)) (leaf 67626341195803)) (.fork (leaf 4424129) (leaf 455858856691)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 46173003905)) (leaf 127005875314855)) (.fork (leaf 136905775308983) (leaf 96218744414351))) (.fork (.fork (leaf 4538769) (leaf 69825498701855)) (.fork (leaf 434515632827) (leaf 51133264076869))))) (.fork (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 34636696870927)) (leaf 46843117578)) (.fork (leaf 4292907) (leaf 1267728283084220669928156954752))) (.fork (.fork (leaf 70927023808577) (leaf 5218911)) (.fork (leaf 1059748007188411278803332268172) (leaf 141303956250849)))) (.fork (.fork (.fork (.fork (leaf 4227425) (leaf 58384705)) (leaf 18144022437905)) (.fork (leaf 4588027) (leaf 95115071168557))) (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 4473289)) (.fork (leaf 52229017165851) (leaf 76424849481731))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(incC true 15 31 6 (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 1257824460501553204927940493436)) (leaf 464718308107)) (.fork (leaf 1129066605497276867736515969096) (leaf 47245819920))) (.fork (.fork (.fork (leaf 141302345490649) (leaf 70927023824991)) (leaf 4424093)) (.fork (leaf 95117218521101) (leaf 116008879808643)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 64328745918563)) (leaf 4276521)) (.fork (leaf 1049843277800734667185862017064) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 70925010280529) (leaf 62128917192781)) (.fork (leaf 52883652708) (leaf 4522393))))) (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 53221707)) (leaf 443509318355)) (.fork (leaf 124802288099427) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 4358521) (leaf 53975463)) (leaf 139104127393965)) (.fork (leaf 935920755438411884356153589818) (leaf 42951385169)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 123710025113807)) (leaf 96214716899343)) (.fork (leaf 53332690018391) (leaf 54628696190))) (.fork (.fork (leaf 112706183635021) (leaf 467805692693)) (.fork (leaf 141304358772929) (leaf 58384753))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 1267728283084220674327277469824)) (leaf 98416693764227)) (.fork (leaf 4243837) (leaf 136903762043081))) (.fork (.fork (.fork (leaf 53598585) (leaf 4260113)) (leaf 4473301)) (.fork (leaf 16079734143533146123) (leaf 70926084087873)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 121510330736797)) (leaf 469282267927)) (.fork (leaf 4571549) (leaf 57252663))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 4538755)) (.fork (leaf 56531679) (leaf 861672761804897222335639683100))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 53331750395921)) (leaf 114912455172233)) (.fork (leaf 4587981) (leaf 451160662759))) (.fork (.fork (leaf 4325659) (leaf 767577834835439091427274276886)) (.fork (leaf 51132727140365) (leaf 54712833)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 99509896421429)) (leaf 1109271653573455062324326301760)) (.fork (leaf 136904298930329) (leaf 4505987))) (.fork (.fork (leaf 135805190037703) (leaf 4235779)) (.fork (leaf 4407703) (leaf 57072417))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 6] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 66524279136309)) (leaf 1247920940039705215139034103928)) (.fork (leaf 792339658304644129070137147440) (leaf 70927023825007))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 4276569)) (leaf 136901614280857)) (.fork (leaf 4538777) (leaf 911196409186092210184164016176)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 72018481422339)) (leaf 51944013910)) (.fork (leaf 99516339658901) (leaf 1044890913106860332580175134758))) (.fork (.fork (leaf 52228882915343) (leaf 55827081)) (.fork (leaf 57449295) (leaf 16084238292916330507))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 16084304263614980227)) (leaf 127008023060679)) (.fork (leaf 141304358985951) (leaf 57826173))) (.fork (.fork (.fork (leaf 42145980485) (leaf 140204577906811)) (leaf 54680061)) (.fork (leaf 95111849844781) (leaf 68725987057749)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 643)) (leaf 134705544077493)) (.fork (leaf 31339638497305) (leaf 66528440148023))) (.fork (.fork (leaf 44964896879) (leaf 1010224360840251973481186525208)) (.fork (leaf 53331750395977) (leaf 85222151577731))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(monoC true 26 8 (by decide)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 58384671)) (leaf 4522397)) (.fork (leaf 469013799703) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 4424193) (leaf 53332287348761)) (leaf 1138976170883411369896696709196)) (.fork (leaf 99517816021045) (leaf 136905775440055)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 4473303)) (leaf 1188499817268446144018875940960)) (.fork (leaf 56187573) (leaf 54319569))) (.fork (.fork (leaf 4571585) (leaf 172)) (.fork (leaf 940910596906454227163330347068) (leaf 1109252612881106658073752371264))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 649)) (leaf 136904835801289)) (.fork (leaf 464852542219) (leaf 64328208916533))) (.fork (.fork (leaf 62127843418129) (leaf 141304224751809)) (.fork (leaf 101716973658265) (leaf 100617327796375)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 125909316690019)) (leaf 4596271)) (.fork (leaf 123709085556881) (leaf 4211027))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 68725987057741)) (.fork (leaf 4407731) (leaf 35738356146207))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(endC h 14 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 25 50 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 66528037642341)) (leaf 4210987)) (.fork (leaf 56548065) (leaf 4506023))) (.fork (.fork (.fork (leaf 4506029) (leaf 437468783299)) (leaf 70926889394241)) (.fork (leaf 1228113899115946189564484649072) (leaf 4972590)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 4358443)) (leaf 4522491)) (.fork (leaf 95115071037453) (leaf 792339658304644129070137147424))) (.fork (.fork (leaf 25841275035655) (leaf 70927023808625)) (.fork (leaf 437603017411) (leaf 478275953455))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 469148033815)) (leaf 4555181)) (.fork (leaf 70926621024345) (leaf 44025258081))) (.fork (.fork (.fork (leaf 4325757) (leaf 56924943)) (leaf 125909315919971)) (.fork (leaf 130) (leaf 1138976170883411369896697168012)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 4555261)) (leaf 101717107974313)) (.fork (leaf 66527500738601) (leaf 4473271))) (.fork (.fork (leaf 70926889525313) (leaf 26941189365777)) (.fork (leaf 1010224360840251973481320841240) (leaf 124807791796355))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [64, 52, 44] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 87421577420827)) (leaf 139103322218701)) (.fork (leaf 623) (leaf 140200551833775))) (.fork (.fork (.fork (leaf 470893077275) (leaf 123709085573321)) (leaf 1084509830362490931463398277174)) (.fork (leaf 112711552868493) (leaf 4292961)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 12644987756547)) (leaf 138004616012003)) (.fork (leaf 141304358969569) (leaf 26941055115281))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 48185458718)) (.fork (leaf 4424161) (leaf 51132727140421))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276549) (leaf 53332287348821)) (leaf 106114751766673)) (.fork (leaf 575) (leaf 4456873))) (.fork (.fork (leaf 106115691307167) (leaf 4391281)) (.fork (leaf 70926889525345) (leaf 72019286777859)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 120406926254107)) (leaf 1049843277800734667185996464168)) (.fork (leaf 464449839883) (leaf 133606166782051))) (.fork (.fork (leaf 42682916941) (leaf 66524279119913)) (.fork (leaf 4506061) (leaf 70926621089889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 4489713)) (leaf 140204578857083)) (.fork (leaf 58384665) (leaf 53401953))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 1129071441495734758279226654792)) (leaf 53331750412365)) (.fork (leaf 58399683) (leaf 131404458745903)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 23641312026627)) (leaf 436126442177)) (.fork (leaf 139103322218653) (leaf 41743278143))) (.fork (.fork (leaf 129207851573347) (leaf 136905641074869)) (.fork (leaf 1129071441495703231432567619656) (leaf 95118293082253))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 673482905652448238364382052364)) (leaf 1084509830362490931464203714614)) (.fork (leaf 4473239) (leaf 466194883345))) (.fork (.fork (.fork (leaf 57285435) (leaf 58384767)) (leaf 4309293)) (.fork (leaf 4506001) (leaf 56695539)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 69827109511223)) (leaf 52231030431771)) (.fork (leaf 57613155) (leaf 22541666230281))) (.fork (.fork (leaf 846815668756404478286534066198) (leaf 96217938927759)) (.fork (leaf 105015105904807) (leaf 35736342749209))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨(endC h 11 true (by decide)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(endC h 62 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 114912724066501)) (leaf 70926620958785)) (.fork (leaf 4473321) (leaf 37933755179011))) (.fork (.fork (.fork (leaf 4227393) (leaf 136904835899561)) (leaf 106114751766697)) (.fork (leaf 56908557) (leaf 53689057392)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 4366867)) (leaf 931005867666333555936184696888)) (.fork (leaf 1143928535577249675705230868558) (leaf 476665144109))) (.fork (.fork (leaf 4506083) (leaf 14844413698051)) (.fork (leaf 139103053652125) (leaf 451026428647))))) (.fork (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 4563499)) (leaf 133605897429091)) (.fork (leaf 990414902064898750246514917392) (leaf 97318524526737))) (.fork (.fork (leaf 96214717030447) (leaf 56351433)) (.fork (leaf 473846227747) (leaf 53332555735117)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 836910939368709853920291733522)) (leaf 123709890928845)) (.fork (leaf 130303739076653) (leaf 140204578791547))) (.fork (.fork (leaf 67626206978075) (leaf 18144022454295)) (.fork (leaf 4497955) (leaf 57990033))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 57, 113, 121] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 69827243663455)) (leaf 129208120270947)) (.fork (leaf 130307497500845) (leaf 133606032564323))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 633)) (leaf 53332287332425)) (.fork (leaf 437334549187) (leaf 134702322327605)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 990414902064898750246649167888)) (leaf 58384685)) (.fork (leaf 44) (leaf 463107498759))) (.fork (.fork (leaf 94018647187587) (leaf 141304358985919)) (.fork (leaf 635) (leaf 123709085573325))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 130306155323469)) (leaf 136905775440087)) (.fork (leaf 70927023349823) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 4374829) (leaf 585)) (leaf 463241732871)) (.fork (leaf 4424105) (leaf 119310501748873)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 58039191)) (leaf 136905372803301)) (.fork (leaf 96214716899371) (leaf 4456855))) (.fork (.fork (leaf 57056031) (leaf 66526963769417)) (.fork (leaf 68726792233005) (leaf 139105067032699))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 107212249784323)) (leaf 53332690001951)) (.fork (leaf 42334217707533) (leaf 56498907))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 4407695)) (leaf 118211393167559)) (.fork (leaf 136901614297269) (leaf 62129722662957)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 4260209)) (leaf 123709622509769)) (.fork (leaf 131403384741935) (leaf 851768033450251791294456725528))) (.fork (.fork (leaf 122) (leaf 1109271653573446052925511303232)) (.fork (leaf 80814775779332) (leaf 762606125262424593148619816980))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 58219437)) (leaf 1138976170883411369896697167948)) (.fork (leaf 57662313) (leaf 139105066262651))) (.fork (.fork (leaf 4456857) (leaf 35736342700049)) (.fork (leaf 105015105871919) (leaf 137997233135739)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 4506057)) (leaf 95111044505643)) (.fork (leaf 4456905) (leaf 140203907735759))) (.fork (.fork (leaf 17043571204103) (leaf 55777923)) (.fork (leaf 53778831) (leaf 4522495))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(monoC true 6 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 438945358537)) (leaf 58384717)) (.fork (leaf 732911281978543932467369525284) (leaf 42414448713))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 99517815234611)) (leaf 671)) (.fork (leaf 1188499817268455153417153937504) (leaf 4538781)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 97318389293101)) (leaf 663578176264681548157429039108)) (.fork (leaf 1079557465668652625655670014100) (leaf 4243757))) (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 43488321625)) (.fork (leaf 123709622493385) (leaf 101717107974297))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 4424089)) (leaf 4407783)) (.fork (leaf 4276505) (leaf 39192829977))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 4555257)) (leaf 72018749874179)) (.fork (leaf 4555201) (leaf 4407683)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 53762445)) (leaf 99513654485013)) (.fork (leaf 439213826761) (leaf 139104933028021))) (.fork (.fork (leaf 4588021) (leaf 4342113)) (.fork (leaf 99517413531813) (leaf 40266702889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 6 [5, 8, 2, 14, 38, 70] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 4440571)) (leaf 105015105675311)) (.fork (leaf 141304224751841) (leaf 127005875364007))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 70926889590881)) (leaf 470758843163)) (.fork (leaf 101716972740661) (leaf 4465183)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 1010224360840251973481320742936)) (leaf 445254361817)) (.fork (leaf 45636067449) (leaf 62127843418185))) (.fork (.fork (leaf 49796268086) (leaf 117110136316053)) (.fork (leaf 24740152582149) (leaf 133605898084451))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 30239724216359)) (leaf 120407194820635)) (.fork (leaf 64328477483107) (leaf 470624609051))) (.fork (.fork (leaf 131404458746027) (leaf 119311441764553)) (.fork (leaf 665) (leaf 53385567)))) (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 132506252353737)) (leaf 4571537)) (.fork (leaf 136905641238745) (leaf 58384719))) (.fork (.fork (leaf 22541129293831) (leaf 136903761928345)) (.fork (leaf 569) (leaf 62127843434573))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 55630449)) (leaf 137997233119347)) (.fork (leaf 876496006111077417330701516834) (leaf 141304224768245))) (.fork (.fork (.fork (leaf 4538837) (leaf 1228113899115955198962762645616)) (leaf 132506789159081)) (.fork (leaf 4227417) (leaf 432904823479)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 1247920940039705221737177874552)) (leaf 4358525)) (.fork (leaf 117111747322053) (leaf 4505999))) (.fork (.fork (leaf 38790127635) (leaf 136904835915977)) (.fork (leaf 68727329169461) (leaf 140204578824415))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 141304224686305)) (leaf 4587989)) (.fork (leaf 100617059377319) (leaf 112711552966797))) (.fork (.fork (.fork (leaf 4588005) (leaf 55531042086981)) (leaf 792339655980340863884071403552)) (.fork (leaf 841863304062539150880236142612) (leaf 13745036271621)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 66528037642313)) (leaf 653)) (.fork (leaf 1005271995260933923337441165334) (leaf 29140078338053))) (.fork (.fork (leaf 136901614280873) (leaf 62129722466349)) (.fork (leaf 5014110) (leaf 802244385921482852506127581188))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 2, 98] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 4538849)) (leaf 35736342749201)) (.fork (leaf 53205321) (leaf 1188499817268455153417690808416))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 7129)) (leaf 31339772813337)) (.fork (leaf 4211023) (leaf 34638307647519)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 141304358904033)) (leaf 461765157637)) (.fork (leaf 4407767) (leaf 56335047))) (.fork (.fork (leaf 95111044505613) (leaf 1247920940039705221737177612408)) (.fork (leaf 72019286728707) (leaf 466060649233))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 15971647750865510403)) (leaf 136904298930377)) (.fork (leaf 34636696870935) (leaf 437737251523))) (.fork (.fork (leaf 54352341) (leaf 1064700371882249584611865968782)) (.fork (leaf 48933703852101) (leaf 1158785629216065251710269030484)))) (.fork (.fork (.fork (.fork (leaf 4489629) (leaf 47380054034)) (leaf 139105067163771)) (.fork (leaf 4325697) (leaf 4243755))) (.fork (.fork (leaf 53565813) (leaf 4424141)) (.fork (leaf 138005018599603) (leaf 56154801))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 97318390276241)) (leaf 70926889607285)) (.fork (leaf 1252872095844639916863203786938) (leaf 1228113899115955196763739390064))) (.fork (.fork (.fork (leaf 42817151055) (leaf 87421711769627)) (leaf 473980461859)) (.fork (leaf 96218744217647) (leaf 26941189365801)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 5021876)) (leaf 67627683438675)) (.fork (leaf 53330676293663) (leaf 130306960662733))) (.fork (.fork (leaf 4374827) (leaf 38655893521)) (.fork (leaf 132507057627309) (leaf 1238016210762704572061983604852))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 4260159)) (leaf 35737953542169)) (.fork (leaf 53795217) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 141304224686273) (leaf 55433817)) (.fork (leaf 4325725) (leaf 4292929)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 57629541)) (leaf 56892171)) (.fork (leaf 132503030833297) (leaf 38521659407))) (.fork (.fork (leaf 4440533) (leaf 475322802985)) (.fork (leaf 54494462076) (leaf 112705378295821))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 118] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(monoC true 15 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 42334217674757)) (leaf 45501833335)) (.fork (leaf 461496689413) (leaf 140204578693311))) (.fork (.fork (.fork (leaf 54696447) (leaf 871577492225609516479219892256)) (leaf 136903762026697)) (.fork (leaf 48856629288) (leaf 43433863553039)))) (.fork (.fork (.fork (.fork (leaf 38118957065) (leaf 69823216607263)) (leaf 58383297)) (.fork (leaf 58022805) (leaf 141304358985967))) (.fork (.fork (leaf 134702591025205) (leaf 5021748)) (.fork (leaf 4309361) (leaf 4473337))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 56875785)) (leaf 4260161)) (.fork (leaf 137997233119323) (leaf 136904298930389))) (.fork (.fork (leaf 128108608430249) (leaf 54335955)) (.fork (leaf 4424149) (leaf 136904298930391)))) (.fork (.fork (.fork (.fork (leaf 673) (leaf 141304224768237)) (leaf 911196409186092209084383756336)) (.fork (leaf 1158785629363652716749034520660) (leaf 124808731320451))) (.fork (.fork (leaf 123709622493337) (leaf 56711925)) (.fork (leaf 4587977) (leaf 4489645))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2d0657985a115e92cfe57986e115e92cf657a83f915e52cee57980c115e92ce657988e315e92cde579891715e92cd65798261050d2cce57986cf050d26ce4d98af296632bcc13a8af4965f10145794b2d8c022bca595c2ed15e52ca62f384c90a2208fc412814c964f1cf41484b2587660f7a591c011163f0d142564ae395c62b7c49780310a3e0afc166825102ea18e45744b21952a20342ff84df162e2a5c5488a8b0a6e0fc45908adf125e2b8c54b8a9104a205d458a863906022ba420182cd0676147c21a826702562c7a590c2bf00620dec13382cd025627a457ec38315fa078258fc4a303c12c5e3f18a91162d2c7612e86cd14fa2a043f44b1b8466078258cc7e3162f212c0f04b1595be24bc5088a0d04a205d431c8ae696272b743ec8999132e016c1d3882d08fa23bc387838b10860ef2588c977042d2c3e2b6853707e227a4018837b04ce0b340958a8f094607824afc8790b3e09ea4b1c8a512c625744af882d08fa01dc216496395ba1f64074870f00ee20b44b1847c961b2b7c497825102ea18e45764b0b96062c2c26888d70a621e74577890b045e01dc524847c96172c0c3ce8993161329142d54b038bda07bc583c777045e22945828b0712be258c5814b07960e0a7434e8777060e08bc4778077145611f2583c0e9085a1f6456e895d10592c164b0896516072b744168b018e1e1f6257fc2bf06f60fc257ec4a30e312bde3f1856d10961c6457b4afb877a11f257cc15b086a170c2518af787062a140f04af5913e2bc2579c5bf15e31ac41e74aef95de264452388ee95df29142d54aed956e2af4575c3df14121b0a574ca0b141e2b9e1ef8ab50d852b965728a9310192b961668a0b101a2ae41ef4ae3918e2b864338adf925e0c6a56ec62d0a992b6e31f84ec95b31e3c2764ad782f213b256ac58709d92b4e12984ec95a31afc2764acf87ba13b2566c03509d92b2e47f84ec9593183c2764ac7843e13b2562c4ed0762069a561c4ed112a069a560c4ed0512069a55fc4ed0df6069a55ec4ed0836069a55dc4ed0f8e069a55cc4ed09de069a55bc4ed035a069a55ac4ed06a2069a559c4ed07de1be2558c4ed016e1be2557c4ed11ba1be2556c4ed0be21be2555c5430b652aa610385b2954f0e7c2d94aa580a616ca551c91d0b652a8637c84ab09d92a7e0f186f8953b00e437c4a9b8c2a1be254cc65f0df12a5e37c87b708312a5637c819b08312a4e37c888508312a4637c827908312a3e37c86eb08312a3637c840708312a2e37c88f308312a2637c860708312a1e37c82f108312a1637c876108312a0e276836101ad2a0637c86ff069529fe37c8421069529f637c80dd069529ee37c87cb069529e645c85b294ef0b7c2d94a758ea216ca539c46b0b6529c609785b294df207c2d94a6d8a7616ca535c1f90b6529a633d85b294cf0e542d94a65809616ca531c37d0b6529862d98033050d297e2d982fb050d29762d98489050d296e2d9821d050d29661b280d694af005406b4a5581ae23ac3e24a5381ae0ba43e24a5181ae11dc3e24a4f81ae20ac3e24a4d81ae15143e24a4b81ae08243e24a4981ae0e843e24a4781ae01543e24a4581ae247c3e24a4381ae1c0c1a54a4181ae108c1a54a3f81ae037c1a54a3d81ae1f4c1a54a3b8c9e16ca51cc32b0b6528de3cd85b2946b0d2c0c380d694670d2c43a80d694630d2c2cc80d6945f0d2c4138000945b0d2c100800094570d2c1cc8000945311440d34a278222069a512c807034d288e29281a694430e040d34a1f9206069a50ec613034d286e20f81a69433069c4a984ec942f069c33384ec942b0d0c0d34a13834e22342764a11834e09fc2764a0f834e103c2764a0d834e23e42764a0b834e0bd42764a09834e1d9c2764a07834e1de420c4a05834e127c20c4a03834e056420c4a01834e212420c49ff878e0a1a4fec087050d27ee2e7828693f30ac414349f78e4e0a1a4fac883083127ce2d4841893e309dc20c49ef883211ec37c49ed8832152c37c49eb841e10624f4c41904861be24f3c1a702621f124f2c1a710421f124f1c1a70a7a1f124f0c1a703f61f124efc161050d2776428828693b715d414349d984720a1a4ebc6ab050d27561e2828693a722c414349d18b960a1a4e7c2ad050d273638f828693970a1c03385b293930a1c44b85b2938f16d414349c5850e0a2c2d949c3850e1bf42d949c1850e13c42d949bf850e06bc2d949bd850e0d4c2d949bb850e00242d949b9850e19942d949b7850e139c2d949b5850e03442d949b387d20a1a4d8c4db0f8926be0c987c4935b21f43e249ab84de1f124d4c6e50f89269e1fe87c4934b03143e249a38bf61f124d0c6810f89267e3e2808501ad26763e288b501ad266e2e687c493331f1439280d6932f1f1407c80d6932b1f1428680d693271f141b680d693231f1401080d6931f1f1449c80d6931b1f1423c800093171f1409b800093131f142a48000930f0a1c18185b2930b20fc1434983844e0a1a4c0c3b7050d25fe000889b0f8925f600085bb0f8925ee00082950f8925e61e0800092ef01ec0004975915600024b9c5c5000125c600c800092df18ec000496d863a00024b5c78d000125a600087fd0695259e000876b0695259600088350695258e00085570695258600083af0695257e00080650695257600088930695) (q (ReplayFast.packedGroup 6 0x2fa42b68435067617fc20184df06021f8c65986a294c3119c5308126995f2f246574c819902005a571cae30b392b965728af89907320c1394b0d961a170a667cae509453336166873b06f61b62616cc2d0505332e2fe8345042932c665887fa97e727a45f94afd95ca27a457e4c6791be25141664b0383ca157c21283410dda1d8c1d684b71606319c15c86990a6214a41488c2717ea2fea664c00308d219a2663c291198b14a434c4cc3955a2ac417f4cc1973a2aac5d2880318620b1465fc3450a4532f63c18cbb88d2000a50fcbd30c92287c0e84cb9859a203465bc37b192132d61ce80ec99672aec5618ac507be0b3440685850cee11244a288de98ff0e8c63f4cb18d861e2c35d4caf940228140024cad818e32ae09e834c986b30543ac4a43978e290a581cc35160532a6214857d03d5329e1a285fc992f283c55d8ac1158a0f7c3618c9710192ba625f83d90b0a1e2c5744ae788920f642c2878b15cd329613685e0992b0d144594be997d20b3455b8c530a6e32541ef4ca38db21cea650c0ed0e75327e15c865095072b0c54182cc993b12bc21e4c9b8e6e1a3264cc26d11cd325e5f28537192b16141f884490ca5324e33b86a299230fc429b4c3398662222647cb9d10052c165bb8b04991b0da41574c8b827e017c4304c8997960432643c8ed124132165e581da9907252c640c2a5161b056c572cae504ce2b8e0188ae3161a0afa638c0ab0f2a31c43f74c7f8af6046421e8c7d8c8a1b2263dc3e7065a0ae4632cc650afd31e632283a318ef15ec21e4c75989617f258ccb190f5e00da570c37b15c2029a639c87b0e9931c642c814d051e31aa637cb8f050531b626c862498d72404579861098d31bb43b14c6791ae1344221886118cb017c3e6813f0e0a13942044c63881204fc02f4c6186d20572541cabb158a0f7c57fc80d15be2bfc29b4c35986a0922521ca4315022a0c55881b098bf2f343534c5d81e221fa62dc6b3019e154c4944c598e32137a572c1f502562b941f84c578b562bbc3e64c5597b210c2629ca9310192bbe5f184430d6624a42a980cf1112038434c81e50a52157c21287050682139437684090ec604fc1d6805f02de15fc46082b9005e19441f388d7024614c4577884315f623bc485822f184e0a42628c7ef0f29313e26c81a8989b301432e4c4b868a206a624c4690251311e60d8534988b2ddc0d14c43848231063e681b70e0a1eea61dcc3b12ba20b42168b0b08861acc4948553019e222407087cc987f285c1d94c3d8fba27041504c3b95ba1f640748b0b08861acc4948553019e222407087cc98732fd44774c378d661f3449480e10aa622240674c13977629e44a8835b11ca09b4290800d182530d64948553019e2224619c0e10f992ffe5ff895898632f24147882516e60522617c34d184a0672616cc1f103530ae1b48346960b2e543e04afb92ce2bec5824c2996be0a7c39183a895df186c1c5853111ae19445774c27945a258a612c87b0379308e51c82f3184230344434c2194722aac21582f30e95307e1a28958983b29a451c8a7f14f6221c606881898371cdc46c4c19838a1f84472868d0965305e3308c1586d20f42609c7b30982298a608c52d15e1303e43d8356981b236439b89509817136427b4c098c121d2a603c70b15e1301639b81de98071a3441788e510f61f841ab81c516fe169a600c5fd17ff0d140084bfd92b20d144a64bfb945e28b44778967160a11f41de8aef108619445fb861a97f3242c4774bf791ae14c25fac90b045d2c0e0cc87f503122c0a5f9ca8b15222fc61c181e1109603c2572c80d15262ae455f8ae517ca1b0c5048a0f17dd2b96329844904a2161415f837b15c92fbe1ef82cd15be2fb615f837a97d72f943614afd95162a4457e4be984a20afc1bd83f1072614dc46f880d128a2ae45f3c4490b0a0f7a5f2c92f0c712b7e56f817495c32b8404e4be38f3a2c0a583c817160d2f86316885c95e309145784bdf812622f25eec5d9056d2f6e396843e97b303fc3f84bd78a2e074a5eac37700552f4e4a0864a97a30ca43cc4bcf899e06125e6c8730b2d2f2e12e86cc97930f940594bc791a617a25e2c2d10e852f0e22e811e97830e1c01f4bbf920e185a5dec49902a52eee4208560977308ac34d4bb7877201ca5dac0e50fad2ece27c81c09763251c32b4baf866a1e925d6c4d5031d2eae43c859e975309ac36f4ba787ee02fa57ac4d315e92e960c68af49747166c57a4ba184ca2bd25cfc6d715e92e7657a83cd0b652e6e57a808f0b6529e653c8af49733144c57a4b97839e2bd25cac37315e92e4e0138af4972324f457a4b8f8c8e2bd25c6c32715e92e2e3cb8af49713132c57a4b8783022bd25c2c29715e92bce57a870715e52e0e57a80e315e52e0657a81bf15e52dfe57a835d15e52df657a801315e52dee57a833315e52de657a86b90b652dde57a83d70b652dd644c8af496e716dc57a4b7185262bd25b7c62d08e20d2a5b6c67315e52dae1c78af296d3011c5794b67921a2bca5b2c61d15e52d8e1848af296c32bcc016828696bf2bcc326828696bb23545794b5b8bd62bca5acc2d315e52d5e3a28af296ab117c5794b5382422bca5a8c81315e52d3e2978af2969b07b45794b4b87122bca5a4caf50cb22bca5a3caf5066e2bca5a2c7a715e52d0e57984d715e9) (ReplayFast.packedGroup 6 0x7942af8bf30892309c1178a7f14f628bc5168a0907be1f342c28705097e13944488409027e066402f8c7b15de15fc09185ab057234e42de8bfb1216119468c8bcf17be15a46b08bcd0a2a0dd443180eb0c061ba43a38a7712bd34660a088189abf1b0c5f2878b0b0a19b41ef8b6116d62c944ff8141103135b66b28d671ada34ac34c803d0bce1324288808d0c4e292c587830105d621fc54a880d15be0afc54b8bf308922f942c283df03322bf426f88ed12421abc3f78795015607942af87cd0e0a1394204813f00be15fc15c8c27045e2fec485853118f611945168a2f024634e45b083d90f1619b447e8bdf107a1ebc2ef8ac70ab20b942f7850314fe29ec51d8aa703e61d2c4ff86091abe2c943018701167e34644ed805c9adb1b0c50483df0f9a161438284bf09ca2244204813f0332017c63d8aef0afe048c2d582b91a7216f45fd890b08ca35a43018a371ada03ac6b54d6d97be2a0453d802906ea2f145e68d6118d605326b5c1c516e21ba26b4c71110c600a26b3cd2b0d3200f42f384c90a2202343138a4b161e0c041758a95101a2b7c15f8afd0f5e00dc26f88ed12421abc3f78795015607942af823f10fe2fcc2248a97158e1564172837f0a062e6c522899d184e2a0453d8a2f145a17cc3bd846d07be05342c28c6b16ea12fc5f28bcd11221b0c3e6819918f62bbc09185ab1a7216f449f8711038a28dc3014d6594fe29ec51d8d63954e07ca6b0cbdf14fa29ec6b085070fca029c04485409ac329f453d851506ea0f4c43180eb0406180c18286e8961f291450683df1a561a6401e85e709921444046862714221f343618b0f17ca21fc2c2844917e52c3e5258a49148e1d6c175892106021abc4ca81990fde16ac3ca80ab15dd341e5e48a8114f604d45d1876e97ff28dc5258a49148e2ddc5d58bff07b624c43dc866112a20b9447287570ab214845b78a63152a2a5c5658ac697ff2ed45bb8d110f822ffc3358869086e2394385852115e2298c423852c95cb10d45728d07161e20325ffcbb516ee2eac5ff87b89abf2f7c5b08311122a029c01b8b630be630fa6aec5b9068134ce5098a11141a34ca6adcbb1047935665af8101139e084a6abcc73037935565b08a170c822d8c5924d538d5a2dfc45b4d5193f2190440584fe9a9f1acc4948553019e2224070855f107a1c1438084e516a6322a6a6c90b0ac92fe64b3896913262c244b18531045e291c5fc4d4b91921a5c4e34d498aaa120a6a3cbb70ac535163ad89209a871abc3f74d419366085a69fcb5f16a601742178b0895c32b841664d3d97362dc451d870d0389346668c8b0898a302ac3578c509a772f0c53e8a7f057534965da8d2498132a9c6044cd194160b3450b8a090d862b1c5f2855904a20b9415f81d906f6298c36c8cd09a73010424d815515f60e2c4774b178ada10d419d80cb041605a415980250b26203c39e86c90522191458b843d09be15ec2ff83a29a6f03a421687d9105a257456e4d3593d234ce5f48aed95fe2faa574cae915d932de35083a498c7318c2bf4b0991ae19445844afd95fa32dc58b4d3193f20dac0764d2f94f22eec3d94bed94fe29ec55585c10e952c565098b1517da0b32696c1e50abd34ae61d81989a53018c59f878895d72b0455d8adf84a22b7c5f28aea9a4f11a41ad4bff97fe1f02692c7751609348e2098b81111d34865dd8b5f134e26c42a74d1f976a1dd46884d1397762d7c6894d1d9622346e47082109a2f003413681291a2d346651d8b9b133a1c4427e80370dd21c345b881c49a2f2f6455382710102243a68acbd9154e09c4457890e9a271f6c5aa854e9a232ddc3e08bff12bd343e6818c0112bd30961ab8c2512bd34365d889750591326e5e48a8114f631ac4928c9b03bd342e41e87009a1309442ef4d07886a333c54681e09a0b29e42d381390f65340e53d8a7d040534065ce842b1556200a67fc16f118131e61a287be964f0c04641820b02d20acc0128593101e2c9c3648b2118f12bfe55a8abd157e0f7c57f82cc99fb0e9435082ee9897312c3df4c9799321e0a57eca9715fa0b32561cbbb14f212c4040827109c6243c65ccc4900192f8e2218be30b552b964f48ae4961f2c3c65c4c5398a628245f44ac5958a20345618537192e0fc2645c40919160cfa67dc369015d325e5608c9699f32dcc41285d2992f325c5048a0b0d860b345f28a8386f6094415f4c97992e2a0a58dcb1b038d33d625f8cf499ef11241ec8cf58b0a1e2c5754bf3952a203454b8a91038e194c1f8853717e52f065e0820497e72fcc166894503c2237c679c677046533c6222822499df1abc07d4ced8582002c50a4ceb8fc6137a603c52d180d30c65d18c3099d32eec3d94ce794f629f43414cd1954e1cea616c0611859314e57683f1072614dc46f8c53101a33441664ce597920d3a57bc9e915ca0cec2ff840309be0c0464b8af699c72f244aa4ce189b206ca66fc4950e0130b65328b770b4a143c616804899bb2c5c26f4c7f98fe0a4266dc57b0e520892648cc91101933663e6870509c9335e05383df15be177a66acc150bdd334e05587950fde2164638814d0a460a3c1fd80b514c130ae61583d099a3251455f8af988921b0c3c583d895db12fc12882bf0ca60dec22482cd07b216143c58aec997310d4586856d07062a1c5448cb89967))) (q (q (ReplayFast.packedGroup 6 0x119469f8d609aa316141ef8a090d861f343c5870511fa224433684e5081204fc0cc805f088631ec5778b030afe048c2d582b91a7226444c98bfb121614c42328d3f1aa233445c78b91067e1ba440e8d1a9aa31f345b08bcf0e020a7c60886031aa2270461f8b6b114605326a8c55f0e0a1acc4948553019e1eec02e8d4f16aa2d2c37481b7049e3492608c29f13b60ea43f989b10e1635a46084d3f939229c453b8a75067e180c69f87009ac316f46b08cd117222e4c37480a701d601fc1ba4d618b7a34ac05581e5107a1c045af829f08820ea41ba80290d16276c5e68855178a353c30186191a1d33465dd85a69acf359c668850b126e3582668c3df0b0a2f94361886d064235826b3cadf057e359a6b0c701014e29d45c985a69ad734ac34c803d0bce1324288808d0c4e292c587830105d62a544068adf057e2bf43d7803710fe2fcc2248a91163619dc54b8d6b1ace35ac6b68d2b0d3200f42f384c90a2202343138a4b161e0c041758a95101a2b7c15f8afd0f5e00dc26f88ed12421abc3f787950156079441e887f17e6177c54b8ac70ab20b9419e8b9b1ac234ac0f2883d17e611245cd8be50b0a0f7c28589370e02029c53a8b930b4d3586361886d0642029c3808b9314ea169a6b3cd67141e13146664d678d862f942c283df14160dac6664d6b9a561a6401e85e709921444046862714962c3c18082eb152a203456f82bf15fa1ebc01b84df11da248435787ef0f2a02ac11f887f17e6112454b8ac70ab20b941bf85ef1ad635946b38d6103ca157c5f98449148a309c5178a2d14120f7c3e68585097e22440cc8c7b15de048c2d58d390b7a35a43018a37181135863618be51a3216144ff83de9ad734ac34c803d0bce1324288808d0c4e292c587830105d62a544068adf057e2bf43d7803709be23b449086af0fde1e54055823f10fe2fcc2248a91163619dc54b8ac70ab20b941bf85ef0a0629fc53d8d6b1a561a6401e85e709921444046862714962c3c18082eb152a203456f82bf15fa1ebc01b84df11da248411f887f17e6177c22483d915222a2c58d8677152e2b1c2ac82e506fe17bc5cd8a7f14f6359c2968a6115e228ec5e2870b03e6272c52d8a5d14be35842c283df1412282c3a98cd10d860b346af89d30f160dec05387c307e2354429b8bf09ad72c943618a091ad60f7c2968a610b0a2bc451d8bc50e1607cc4e58d60981329fc53d8c08964b2a5c5f28d190b0a0f7c50589f9199935b66958699007a179c2648511011a189c5258b0f06020bac54a880d15be0afc57e87af006e137c4768921047e21fc5f9844915222c6c33b8a97158e1564172813306fe17bc53f8a7b17be35b44118b25179e359c2968a6115e228ec5e2870b03e6272c6af875307be35842c24b259ada2f7c6958699007a179c2648511011a189c5258b0f06020bac54a880d15be0afc43f8bf308920f645488a8b163619dc54b8b251ade295c52c8a97152a292c563855905ca04cc5ef8d6d0cfa208c5c98d2b0d3200f42f384c90a2202343138b0f06020bac4068adf057e2bf43d7803709be23b449086af0fde1e5405581e50abe03ec43f8bf308922a445458b1b0cee20dc47286b50bde0cf442b8a45184e08bc5178a2d1412283c1ef82cd0f9a16141bd8705097e0fc436c84e511221f0c29b873b081204fc0cc805f18f62bbc2bf81230b560ae469c85bd17f6242c2328cb50b0635a428a80290c062f3405186e9060a174a65ac1e1109603c41c189f719e229fc53d852d10322bc45e28cb50e152c963618be50f16161433683df14162d84166837b07e21b6429b873b13f230fc5b4838301e2212c0f04d61897e2f943e186c3141e0b341bd86d91ac1357e5408a7b029a2dd45d1848c99e329fc53e8a5d1a5e011434f852d15e21c2c4e9839d0e3610dc07685dd19e135be6b68bdf1a561a6401e85e714962c3c1808a95101a2b7c15f8afd09be23b449084c90a2208fc046862705d621fc5f9844915222c6c33b8a97158e1564172837f0bde29fc53d8d6f1ada2f7c6958699007a179c2648511011a189c5258b0f06020bac54a880d15be0afc57e87af006e137c47689210d5e1fbc3ca80ab047e21fc5f9844907b22a5c563855905ca0dfc2818a8114f635ac3618be50f16161433683df16c227fc6af8b249adf14b45308af114762f1438581f3139634643618a09141e0f7c166858506f612fc36c87c31ac31cec65ac9d3196934661ec8a8114f62f943c585850cda0f7c5b08c3f1abf2d245b5814d16ea12326b5c1e50abe2fcc2248a95101a2a4458d8677173629144ce8c27045e2a5c5178a2d1412283c1ef82cd0f9a16141bd8705097e1b6427288910e7610242c1813f0332017c63d8aef0afe048c2d582b91a7216f45fd8d690a2a00a448586030146119451b8d6a9adb2f7c6958699007a179c2648511011a189c5258b0f06020bac54a880d15be0afc57e87af006e137c47689210d5e1fbc3ca80ab03ca157c11f887f17e6177c2248a97158e1564172837f0bde1d642818b9b148a2674613822f145e28b46b68bdf1a561a6401e85e709921444046862714962c3c18082eb152a203456f82bf15fa1ebc01b84df11da248435787ef0f2a02ac11f887f17e6177c22483d9152e2b1c2ac82e50bde1d643308a4514fe29ec5e78a59114605345538d5f154e) (ReplayFast.packedGroup 6 0x320e64180cb06762b9415f8aeb086a2fd42b64a598676100a6b6c62719eb02344b4c511164f13242f38b00962f0544662ccc5162e34cc5934bf59a660c02662cac5162d2c0601e86991a5530ee61d86990a5228bc1484b0b9616066261dcc3b03312ba63298ae9089128b65168cc5160128b65168290961734dc2218b0a960330ec0cc4add96022b7257bca0b14262bda5f9cbf317ea25a44b14bf392ce23bc587cb0f17e6035c429834a97e72fcc3e2879301ad2fce000886f06952c3e5878bf3000216341a54bf38f8a0c8c06b4b0f81ae05941a54afd97ba0a0257dcc27045e28bc516861b1216210c57d88ee95bf2a544068adf057e2bf426f8d2b0d3200f42f384c90a2202343138c27045e2a5c5258ac70ab20b94587830105d621fc5f984490bbe23b449086af047e1fbc3ca80ab03ca157c67a8d6d14b21f3438284e5081204fc02f857f03320ae45fd890b18f611940f2855f0f9a1c142728409027e017c2bf8199057229145168a2f15de16ac5fc8b0310c20d2419e8b9b1aa2299c5ef899119a22e3c5c8833f0dd2207447082109aa307942af87cd0e0a1394204813f00be2c0c4308759067a140c5cd8d51122a29d46688b47171e2e445c986e9014e0cfc5d38b9b133a29f453d8a3b0e1a07145ba814d16ce0aa425d8bd50d8220c43414d5196062eec19e8b9b1aa22e4c3108cd1109a065a6a8c33d03ca157c38284e5081204fc02f88610d6624a42a980cf0f76354454a880d15222c6c33b837f068e029c6378503133a34f2637c6e918de2a5c5408a7b17ca2d9c15484bb0c6602945018ccc97cb0534073839718d531be19f8b7714da2e9c6378a8114f62f54674814d01ce0e5c6354a599ada34ac34c803d0bce1324288808d0c4e292c587830105d621fc5f9844919ea19b43e188fd04361a5454a880d15be0afc57e84df11da248435787ef0f2a02ac0f2883d0abe03ec11f80570bbe2a4458d8677152e2b1c2ac82e503420eac1bf85ef068e140c42b8a451a6e2c2c613822f145e28b43808b5f14b234ac0f2883d0e02157c5f98449152a20345488b1b0cee291469b8b0b184e08bc5178a2d17ca16141ef87cd0e0a1394204813f0332017c2218c7b15de15fc09185ab057234e45fd890b08ca35ac6b28bdf003e357a6b2c70d17e611245f2858507be2a0453d8d6513fe34641fa814d072e31aa6b5ca9717ca16141ef8a0b059a0dec36c8b5f150229ec39d81cb13f227746b58b2515e20fd40a6839718d52bc639d8a7f14f614b45308af1178a1e1c3858ca10d0a089252cc6c3141e0b343e6837b0e0a1b642728409027e066402f844318f62bbc2bf81230b560ae469c844117f6242c2328a590f9a34ac41e870117be1e440be8d5f0e75296652c8b471a9e2d545ab86e9014e35545ab80a70efa2d5c6b380a69aab2dc4171873b0ba627743ba83a9085e180a52cc44116be267434587db1a7a1ba2581cd371616110c0cc4ce996ce0aa425d4d5197362d1c6a88621014e2d6c5a8833f036e29b41208ce89aa32d1c5dd8b9b19a221340cb4d5f814e1c346b28d5f1ace35445e682e30efe1ba424987db165a1ec41644d5197a618bc25988c3178a1bc4112860308b210bc4ed898310b5359e2af87050d6624a42a980cf0f762d1c5a98d4f16aa2d2c5bb8a71039a13ac37481b705c62dc46918385079535ae5e780e7187e2dac0a64d6d9a561a6401e85e709921444046862714962c3c18082eb10fe2fcc2248cf50cda23f454a880d15be0afc57e84df11da248435787ef0f2a02ac0f2883d0f5e177c5488b1b0cee2a5c563855905ca0cf45cd8a45145e28b401b8d6d1ad62f3c6b38d5116062a54525880d1a561a6401e85e7099214440468627161e0c04175887f17e6112456f82bf15fa137c47689210d5e1fbc3ca80ab03ca33d42af8c27145e28b452c8d39024631ec0cc4a599aa22a5c5cd8a9514962b1c2ac82e5067a20345488d2b0d3200f42f384c90a2202343138b0f06020bac43f8b1b0cee2fcc2248adf0bbe0afc57e84df11da248435787ef0f2a02ac0f2883d0f5e00dc6b68d6b1ace296407d883711ca1ad41e485ef0eb229145178a2d11fa22443e1866d1aaa0f7c2c28be50d86283c166837b0db21cec0cc8c571a6e2c2c2218bcf015607942af8c27045e28bc4c888ef0f9a242c2de8c7b19e211943888d6114e6180a678cbcf15222a2c53f8a7d14f60dd40148bcd10aa2f1468185410b062f5416a88190ba2272c5c98cf096071c045af8b031a56079441e8701152a20345488b1b0cee2a5c5178a2d141e0b343e6837b0db21cec4ee819915de16ac2208c2896071b0c5f2858507be282c16687cd06f61b6439d89f913ba066461f8aef167e16ac14f805c99eb33d41ec4d5597762f3c5cd8a0914161b0c1668be506f6161436c873b13f235540538b9319a221340cb4d51952e2e6c54a8a4b158e1564172833d101a2a446958699007a179c2648511011a189c587830105d621fc58d867717e6112456f85df057e2bf426f88ed12421abc3f787950156079441e87af006e35b46b58d6714b22f3c2af823f07b20d1c5228d371616309c1178a2f145a354469580ab03ca20f42af8d371616309c1178a2f145a12fc5f288fd11221b0c3e6870509ca102409f819900be110c63d8aef160615fc09185ab057234e45fd890b0a62)) (q (ReplayFast.packedGroup 6 0x2ea750c99d0e6e1f846d34c57966a06d462b4e9f966a069462b4e9d936a09f447a4e9b942e0b146474e99942e027c6474e97942e17846474d71955a075c6b84e95933a1c5c6d34e93933a03bc6d34c2f933a10cc6d34ce996ba33a268ac76514d634525d5ca6f176a2e5c51c8b771756186424287ed185e0a0a660ca170b823302748ca3f175e0b3a747ca3f175e045a746cbd708e92c464d98bb5162130a64ee8bbb18513a2e5de87ce9783279c5e04e8993c22f3c3d14e8797720252742cb5f17761a2a741cb5f17760172740cb5f17760ea273fcb5f1776084a73ecb5f1776153a73dcbb30d2539e65d981049cef2eec53c84e29ceb2eec53c88809ce72ea451984b49ce32ddc5da87c0988b2ed46224e6f976a2ddc141498d976a2ddc2754bc7978e263447d4d4f80b611f4416861b1bad2b7641688a515b927b64f6814f1a9d2c5e3e681b7162e16e43314d5d8f9a2c5c6ae4c69867e31a41d684b6993f066464f85aa97c72f8c0cc4cff99fe0662736c19905720cb2735c19908861342541ca83059939a6166833105b529661c180370e321eba586c38306022c3452c4e67870600dc586865a98b331641c14c5d98ba0e0a67ac301092633d4476805699030c0401b8c8108052b96180843514b1321e64383009adb35b41758300964f05341128b2710b203ea4b4c969047e053264ec14d15ca3272575caeb0baa0892677c22519de2c9a63ec29118fa0462732c02f0b5532c665883de9a1334240534c839906151c2494e638d0e124a679c80d19e60782571c80d0e762b8c29b4c9399262032730c84b03c1333e66781e09cbf00dc21a865a998b00dc3f187ae99bf331466f49c78d42156c4e34e5d8d420ed272dc6a1077d39662aa82189caf15544894e558aaa01aa729c555013139462aa8256958f04f43b68ac6953304f427a8a9894c704f42258a629c9f04f42fa4e4d827a255a725c4690bca0452724c46903762a62723c4690216298a5b7c4690dc62dba722c4690af1390e234830c9c8311a43054e3f88d21a3a71ec46907d52e161a2806f170938ee1a280c316dd38e61a2823a9c6f0d1412d4e35819a051c4e3499b819a1e044cd4e33819a23c2718c0cd0419285645d87c9142938be45d8839138d30fe45d848f187d38b645d82309c5722ec0a14e2991761812713c4f304522e12712c4f30e6a298a711c4f303222dba68cc36900363462710c3690ab22b1a70fc36908ae045270ec36907c5386e1b4892693d7178c3ae89ea933f178c19c899e9c33178c1974e178bc620a270ac5e30de5384e2f185089c2315741118c3e9c1f1ba412f82d69c1b1ba41f38464960f1ba446b8b069a6f23bc301838b02a9353647786031a9a34da705c737106e2b1a704c737113a2e12703c7370a42298a702c7370bf22dba701c737083928664ad8a189c031dc461f4dff829630fa6fec66d187d37ee06d8a14968b0be45a24df98442271a6fbc487138d37d6419899e9be7058c4cd4df18952266a6f7c7e71a3137b617e8ac69bd7122c5634de9815204526f3c7d1153137963ff8a629bc7168c5b74de18f42237a6efc9110d4537760e3887e9bb71e540554dd987ce048a6eac49b1ba9375e4218dd5877a2b72687cbbf1a1d374e5df858f17ba0b9c274804f153e223a616cbb51859304e5338c129a3b2ed468e4d6997a635a264dcbd3193530765d58c1c99d32f746744dd1976e2d540ea84e10ac534c65ec8d3099f32ec467c4bcb979620025e4cbc90009373e5ec890e9b9b2f6433a4dcb97b2187a6e4cbd90721371e5ef81fc9b8b2f4c18b4bc397860aea6e1cbc3088937065e187309b7f2eac4434dbd97561ee26ddcbd50ba136e64c384969b6f2f342b84db5979a08d26d9cbb7023936c65e5801c9b5f2edc4084dad976e14aa6d5cbdd097536a65e4848c9b4f2e6c0e24da597ba1bd26d1cbc90edd36865e481489b3f2f2417f4d9d97a61e126cdcbb1079536665d8808a9b2f2f4c2594d95979603d26c9cbbf073536465df891a9b1f2efc1014d8d977e013a6c5cbb10ba536265df85409b0f2f744964d85976e08b26c1cbdd0b5d36065ee80d49aff2f4c49f4d7d97620b226bdcbd303a135e65e985149aef2f4c1ba4d75979206aa6b9cbdd0c6535c65a4879e996b2f0c1f64d6f97b203b25f8cbd909fd346e5ef88229a7f2f4c3244d6197a600a2678cbd90e25315e4f687b49acf2eac42d499f933e1ea250cca190e7135565e186d49a9f2de40364ca1977e1a0a578cbd900912c965d5819c9a33286449a4d3996be34e2668ca7919a135665dd8d589a832ed46a04ce7977e339a681cbbf1a0534165dd8d04960b2ed45824cc39792330a635cbc918d5348e5ee8d229aa72ec46a94c3f96c230fa694cbdd1a5130f65ec8c3c9a4b29bc6924cb395ee32ca587cb0f074d357e53c8b9119a135965ec830a9a3b26cc5ac8d1c98472eac53f8a7b0bb6308a652c14d10b21fba680ca1714fe29ec6108d01194a0faa6b5c4690b0134e65dd805d048e153a683cb731a0d2c2657d853116120ae40cc4ccd94ee182451c895e97cb2edc22d4d3d954e2062637c94d16370d143654d518fe6273c6894bf98e1a2982577c23705562b7a63dc4930fde1a1c3574bfb948e29244af8d0f0cc22fd65b783690ead34de14e8d3699ff1bb43b183ad19fd2bae0b48ae58416) (ReplayFast.packedGroup 6 0x1fcc08d89811d02375c3a089751be93d1e54a8c9115d223f434a89db1606359c4d68459174e39f46148cef168e2d4c616cae319162a9c6164ed19e8233745488a8b088226c46b085f31da13d167a08cdd112223f46038a9115163a0422089b11ac217cc69a8ccf18b13d0666e8a9115163d027a1cc5111fa273c5258a9115161fcc66c8e810abe07946ed8d43190e337474d8f418a160c84768cd35199e3162628ca4b152a2ba46488cd919ba157c6438c5103c93b1678f8ddd15f626547628ec71da23ad473286951bb2309c4ed8f3f130219e45894f3f9ace1d3c4b98b12988f3cf46238cd91bb2318c7364f3d948a2bec5fb8c9f19b2318a623c9db152e3c7c6ee8c6715f633646318e6d1c1a2d5479d86950c521a245748e291a723a0c57c8ced0396328c79c8c471a293cee4c98991145e3c9460389831ace1d3c4b98dd69e7329fc53d8aa70eca1d2a613ca2f184e3ac669b896112ca259c7584f2d90623cb279acd2b0abe3cd46854f379cda33646314f3595f628bc54a8c27192233645748c630d2a23f47368b091bb238344c88d511a6e301c4ed89831a2626b46b34f3393d2333c52c4f3193d23cbe6678c589d372a447724f23952e2a546488a8315f638347368c6319b2157c0f28ddb1a86309c6ae8cff1286383c5178a451cca264469b8ae91122292c59083a3179a036443587e51cc62b8465a8f2d010619a47918b9f15be2fbc3fc85c91b2a348c5e883711ac20dac5714f2397262a546488ae911223c8c3fc8adf17d615cc2de8d811ac20dc42628ae2996b376c4c98991152a324457486f7145e3c9c4c18981180e375c08d84b90282336c571897905321a1465a4f2d99322e9c6814f27952a324457486950972050466d8f2715c53cae5258b21074631dc5228afb19ba33147758f2b152e3c7c6ee8c6714962c841d18c77148a2f346958a8114f631ac7968c651da2376c499807f1a863b3c74d8e629e5b2f3453d8a8118d620145258afb190e350c6ed81e50abe33646318e6d16123764706893300fe33d474d8c27132228bc69b8c991c7a2a5c78f8ddd18ce29fc53d8ae11a1212fc34a8f25180e260c7968847174e340a796c74b097205046778f2719453cae4b480f31da238346438e6d1a86318c794cddb1a5a33624b4cb21074634ac4b48ca51c0338046434e9b97463a6a793c45913be359a792c993132228bc713898114bf19e46eb4e2793a2046c6b34eeb9e3e2a445458eea9d370dfc646810f1c9a32fc2278b9b145e2e4c79182bd0ff22b7c2b98e9b14be389a791cb931b2a2bf45698f218ae62b7a662cf1f152239846624f1f9a5635146b68d431c013aae5408a7b174a36a2713ce27166e3aaa679cea112a236f26eecddd15222a546794f1d849e263278dcb1718c63aca6caca8114fa365278cca8518b13c5e7628997132a2ed45228e6495ef2bdc57f856c9e2b34cc2b64f1393b2277456a8c8a9e23016c5878e229e1f17cc2858dfc9e1b176c6de4f0b9492291c5b74bb59c1a2ed2784c86513193c1e5478cce9e0b2d1c5c88b8b15aa2c5c4e78f0386f239fa56accdf19b12b665688ad91b892b6e56d8ad51b8938865288e209e032cdc559834504d202ea77fcd81189635925e3ca6b0b4a2bc270ac5a51b9d36d63c881cb15d92f266718bc91b6a10441878e15178d36d66718bc9082236d2580cb710e1a28ec6ad8b1f1d252ca65948b009dfb319c6494efb8b7a35da6a5cc071d5201e46a54ef993f637da77bc96112ca353a6b6ca4b1ad93bd64058e9e9de723f44ff85f3093a37f459f8e829de32db474f4d199a320eac6ce4eef812e36fa776c36b1bf933de25f8cf69dd727a4774ce6118b93b9e5f38a0f17d53b966678e5e9dc730cc62d4ee1803e2b82700cddb18c938ce47e84bf1c662f9c684801f16c6380276fc011163e198470e8edd96e22914734cd5b1d763b526efceb5142628445068ddf192639a455c8abf19613ad675a8a13142228346f08c67156e2af46584edb93c2278c6bd86711af13b664f389e113f6128276bc995148a2f8a632c1e5198e157c6328eb89dab2dc46c54ed399462a0c765cecb17dd3b4676289951cca2c1c7068c9f15f63b0e6318c7d1d853a3e5228b9b172e2ddc5b88d5b1b16234417b8e8f0ee63822767ca11141a3b366848cd71d972ad45f54ec988761c8c5708ca29d8f337c66c8c63132a2fdc515ca45193d35366a68a2b0c06186c0aa4a2b9456258a762cd5d19fd3b0e2af8cd89d832dc45378a3b160a347c33585691d413afe5c78e709d7b29147328e0d16e2356c6c58ebb91a23a3a5fecb8f14ca093c1208e7117fa34ba75cc99516113ade4cc8997161e2f861088be09d6b284450684bf15cd3ace7598995148a327a759c99717ee2ed65248a471872258a585ca6d19162c2a60cc99d173630626eac05b08fa20b4477860304be1d243378dd498232eec5e98c1098072eec53c8c0297c3016c5f04d1194de2ed46884c2d97b230b26ebc05b08fa20b4477838b1bad3ac602d847d105a180c0208dd49a3f29bc5ca8d1e95872f645358ac2936b26d435085ad11e9323e50b813d1196323a757c9b5019a067c47a4ead936a22ec44588f49b4f267427982a31b4d3aae559836907e602ea754c9b50bc6102c47a4ea7936a157437788f49d4b285c39b844d191d3a8e55987370dba)))) (q (q (ReplayFast.packedGroup 6 0xd1c60d8e1b18c229840f984b914b62aac7398adf0c5615ba7dcc46d19c53eb65258fac9f6f278c4f08d7a9eef2a5c78f8ddd18ce260c5848f771ac630447138cfd1d913dde4c989db16be260c34a88911ace389c4d78f77182235ec59983210a1622a46fd8eaf1bed3ed675c8a4b190d3ece6958afb1a163b1c0f28ddb1a86292c6434fb19ef63e5c66c4faf9ef237647368a4b148a318c7328fad932a3e627d5c1411b6f143c673cdb719cd3ea654a89df02822b8a6d6ca6b1a562c0c6858ad503ca376c7c18cdb154e1b442d28c7315e2143c7be8c8a98df31bc6d64b43968635f27d0cd43152a33746488ae911222a5c7a88a83158a2c847d04f6f952a33746488ae90f863d4454b8f6e9f4f2aac5f74f6f97aa143c3f68f6e9f4b2bec7368b091e4a38327b7cae11ede2b8a7d1cd6712fa297a7d0cfa10b7a109c5f58e6315fe188c2f98ae1126e34fa7d0ca9519ba32445748891158a2c841d18a971ea22a0c6bd8d7f0be611b457f8ca517d614fc4368ae094bf28bc52f4f9f95aa318a7cec397094e11bc6528e6315c22cb43d88b5d1af93d0e74d8f41152a33746488ae911222a5c7a88a831a663de469f8d7f1de6309c6ec8e6d1cca318c7a185bd180e37be5f585f315fd3bce5e88f41152a33746488ae90f8623f47a88d5d152e2a0c7bc8afb13b63e4c7418e8115c22d2c5a98b55177228a44d88beb1cca2c2457f8e0d18c631a47798b17180e093c084817b14ca34c45718ba70e3a09c45828cbb1bdd3e6e6a18a9519ba324457488fd04362b1459083a3152e3d445418f79128611bc253839715c2398c6528b571f26276c6138dd91c1e39943d88b2d1af93e4e5ab8d391d062fac00f8afe9f0f39b47c38f929f33321c66c8f979a86157c7cacddb03c93e4e6ec8c269f2331cc6e74f8f8bde30546e04f4d98361a327c6c1831bb607942af8f8d15d223f466c8c631e993e365e28bcd1e3e377457d8a8114f639b47a68e0d11fa03cc03f84bf12d2342463588051c7a32647c489c70b060dc46514f4d97762f3457d8e6d1c1a2d54079807f1e9a3a0a794ceeb1ea23dec6a18f289f17298c3684f8994fe29ec5304f879612264c4c88e6d15f63dfc7064f85902a2b7a7c1ca7f14f629827c0cdb51d053dfe3a7867904213df64c98991145e07dc16e8dd69ef734cc5628c869e93276c7a48f449ef3357467f4a5f8e9e297a7bbc97d145e26440f38dd69eeb16946e14f7397e23dc6262836b0fd63b327b7c7eb17e13db653e8a7b1b6e364a7b5cf1f1bba2a545748eb51922336466e855f03ca376c6a18c8715762b0467b4f6987ea3d9e5b58dfc9ecb113c6d14f6393fe37f27b0c81d11c208427afce8313aa33646454f5d95822aec7adca831eaf3d5c5f74f5999ae34247abca0917d53d564e68d1c9d93273c3f98e809dff2fac5f34d138e4630a46a4c9b11ac1352e5e68d2b15f62c0c54a8eb91cda2c2470689911326352c75c8bcd01e601fc7a6899313223c7c6ee8d2b16062a5c5408a7b1a922c0c62d8d2b152a32443298ae911fa344c54a8c9115d223f40a2899313222c841d18b0314fa2a0453d8ddb1a8632946438c6b100a326477f84630c3236245ea8d1d19162b546a88f449dff12146814d1383ca157c6858b551aa2344c69c8e831e8a07545ef87230a1625a45348c4115c63b342428aa7171a3bfa6a4ccdd1dd6321c4b48c671a8631ac6ed880503ca32642af8d0b19b22d546a489c717aa347464587ed0a1e342476484bf11fa3a0a6a5ccc51d3632446438ae91a8605146ed81e50abe342c66c8b55090a3d4c5718f4f016a329c4e38bd50a1e322c4ea8d1c9ea72a546628c9115d223f478f8a911516277469c8e83039634d46678a589e9b2c841d18d2b152e2a545408a7f14f63d3466e8c911ea22b847a989c705ce306c6028c6b194a376c0f28d0b13ba2b8c2428d4a9e9b3ae46958b0314fa2a0453d8c8712d2350c6358ddb100a079464c855f1a1633644ea8c8b090a3d327a9cb03152a1fb41b88f1315c53d465488a8b1e613d3e53f8a7b1a972a9c3a54f4d8c32363a4e3ca7d14f6364c2318d889a9305146a48d630ebe3a0a77fcba306e23bfa608c9931306276c5af8c11132626444c189db16be26b44d781e71d02084409d82ef1c522ccc75489c70bae3d32608cd670c521a244918e311c5202447418c11167622a46a54f4d915235824cfc9db1496318c4cf86951122359c4b98f4d1e9733642af81e51bb6350c6438b1393c627846b04f4d98c61c8c21d850b06423b345cc8f4d174e35745258f1f1bba2a5c53d8ddb1a86321c58a8b1319460b7463487ed02823d2c6c84f4d83ca157c66c4f4b94e236de6568e6e933f3c7c6ee8eb518a1384e54b8f1f1bba319c4ed8eb9161226444c98f4902361fcc6b18e8102760bbc23f875f1c2632dc72b8e27138a26e44c0821112ee14e44ba81c9133e28940f482c319da38445b58b631b6d358e25f850b06422b9a616ca97152a32445418ae911fa1a544ed8b031ace26b422c8ba71cfa3a046778b4716a636d46164f05952e2a546488a8315d21f0c47e8d3313b6357457d8bf714fe29ec6038f49193e318c66c855f03ca376c6a18c871e823a0c7408f0516962d4c080817b162e31a45f5824f14ca2bfc5d38e711a6219ac5718c1b1ac53d2647e869513b628bc4c889931c4e) (q (ReplayFast.packedGroup 6 0x3f5456f8c8b15b639d40068d270c32257a68ecbd51a393d5654a8cdd19222ba40a28a9115163ffc7aa501f99ba2a5457189fb146e3a6c6488ae90f863d445818a9714fe29ec5b882f30e1a30647508da705c6254432e826315c230843a58bef14ba19045b1895f1abe37f43ba81c319163c4c0528bf0a02b0c145fd501d9b6a3b22665cfeb1d3540067808b84a00f300c6cb500b8de229dc7fcc7551f370c146874f7594ee3dd404b8171181636fa580ce9b16023e6c74d8ff916022a5466e8c9115d223f454b8f511506402c7f88ff315c63e0456a500b99ba3d445808a9519222ba43e188fd0d2a357454b8a832016260c7f58ae313f6277c0b98f811ace2b544be8973174e1d3c36d82111322401c5844ff99d362c0454a8cdd19222ba447e8a971ea22a0c7fc8aef1fe22b845718ff3200a2b527fcca971ea22a5466e8c91158a2c841d18e9b160233642af81e51bb63fe48008ae90f8629f45488a7b15163fac57189fb199627ec51d8a971ea22a5466e8c91158a2c841d18cd90abe07946ed9001148a2ba447e8a831ef2250c6ec8e0f1cca2dc47508c2f1b4e197471e844f203a29fc53d8d5f14ba20c43a5501d95aa27747c98e831d022b8459f84411a0e2fac7938ca49997309c4ef817317e22e9c5ea8ccf18b2202c570846f1062332c6c94f9b99ba301c54a8c9115d223f453f8a7b14761c347cd883114c2098c6708da716fe40745ef8ff32029407654a8cdd19222ba447e8a971ea22a0c7f58ae31f02403c56a4f9ba01a29146038a9519ba324457488fd1ef22bec7068e651f362f7c7f98ec915a93e6e8068a4519b2157c0f2870d1476376c53f8a7b10623cb45308bcd04c63e6c6708da715aa2dfc8074a1d943a2a0a80dc42b1bd940663f68f6ca02f0b8c5704c7586e2359463a8d88a02b3f1c56a501390622fe2808cce11b4e2dfc668500f94ce3342806c70d147629fc53d8b71185e38f44188bf8943b0f0c2528f56a00f31a45c78a6d19a2003465d8e6f17aa1fb462a8bf115c228748034f7f9322264c7bf500b948a33747a88cd90abe07946ed8d43158a2c841d18a9519222ba410d8f79152e309c6ec8e650e1a20c47ce8f2d9e5a15446cb4f8193ba3e027cecbcd1f3940262c590078c822bb2802c9dd1f25332e6658d969e4f2bfc1fa8dfca0032ba45e7829b01ce2fbc65289ff1ecd3fe65228cdd1ea23a6c5808cd90abe07946ed8ac516420e8c54a8c9115d21a546ae8a9715063de44a18afb14fe29ec5ef8ff92002260c7f58ae313be05cc6da8d6715aa28ec38690031c1e38347328f7d08b231a45338cdb171e33446018f27001a371471e881516861d2a800cbdf19ba3d4454a8c91152e2a0c7bc8943184e383c8008b711ff940065718db520022b52801cba716e22e4475081670eaa3b52800cb9114ce357c4a68b1f0eaa2e9c76a4fff88aa3cba7feca3b0e1a3ce47fdce3d185d3fe65228ddb158a2c841d18a9515f62fdc7368c9f1bb238346138b7113063fe43b28fe89ff32b8c0b98a3b0e1a1d547938c189fef39d414d8ff589622b7a7f9c3c3094a2b7a7f6cfed18c62bec5fb8a45193e39b46ec8a9519222ba43e18b031c1a2dc451d870d1b4e3a84131866b1e722b8c4ef817313f62fc45d38f7d17aa322c5ca8a651cdd3fc642788af15bd2c066318afb17ee291464f8993132239b46ec8c2714be318c7368dd91602309a7a6cf4d1b2d3fbe5c78cd09fdb318c57d8bf7148a327c4c88e6d1bb2264c52f4feb8e1a28ec5538f3904c61b446d38c7315e634546478ade95832ff475d4b0195f6318c7368e0d16e22fdc5228c9f1bb22c0c5d38f7d191628ec3868a65172a3a4c5808e37163e307c76a8ac116093fa657d8e6d1c1a2dc451d870d1b4e098c7a74ac1849e3aea55dccd90abe07946ed8d43190e2aec5608efe9fcf2f143188d7f0e12336a7f2c0bd13f237f27f1cab517dd3f8654a87231da62b8c7754fdf898a0dac5764f8196aa3e027eeca4b19dd3f6e7878aec9fb313141b58efe9faf02040af83111eb13f564c989911ec136de2068a73171e36da7e9c993132204b405c82109da73c7c6ee8a9706421c8c2858ed29b6f18646db4f5d9eba3e627e8cafb152a32447bd8ae91a8623f46ed81e50abe336479e8c631aa238067368e0c99df17fc1d18d2b19de336c7004fcf8cc2254460a8c1b1b861d2c3d68b4395562b7a4d5cafb1cda38345aa8b091d723f347e48e831d0a35fc4e08441135603f42eb872b19da39442f98b43187d3f3609d8e290bae35fc69f85bd0be633b27baca7d14fe025c7ba4fcb8ef62a546488ae9112235dc47e8a9715063bec4d88beb1d0a140457f8b3f1e1d3f2657d8e6d161238344d88b551d09305e60b8dc29f8f273c5aa8e829a7b28e453f8a7b0c1234f27e2c2990d0a35fc69884c515d93f0e04b8dc09bdf35fc69f85bd1bdd3f067d78afb1cda2c2470689911326297a7dfcfaf15f639b45848e0d1322264c52f4fbd954e38527ddcc071f5e3c7c6ee8a9714fa2a5453f8a7b18c62c247da8d431bb607942af8e1b15d232447758cc518ce358c7648e290bae35fc5e885bd05322be467787ad097233565e18cd514c1386e60387f3184e046c4c9899113a22c0c62d8a7f14f61a543b488fd1c4e39f45d38f7d137226045a58c8b042231045328977049e07245828bd70cd6) (ReplayFast.packedGroup 6 0x2aac5ba8d6f17de1a143a984b9164d416e5709059999e31644fb880b17e1415e58f8ed49edf28ec5408a7b114640442278c6a9b2b2dc45d38d8a9e4728ec5e68e4116022a5466e8c9115d222445628b2107463d446a18ca501b221ac0798f231ac2398c5b88bd11d4236541dd87f915bd32d64e98b0119ba2b1459083a3152a324457486951606413456a81e518c639b45848dd9184e3e947138ba71efa271465a8c8b14ca2e547b78ce6a0ab32a47c8905499a724dc4368aec9f2329ac55386091a7a307436882a71f2139ee55381411cf54156654905114d62a5466e8c911ea22a5c53f8a7b154e28ec82a8ca914d6414451d8aa714fe29ec5c98cd1001a38f40a08818a0ab2b8482a8bcf2022098c0f9505594d62c0454a8cdd19222ba44488ac516420e8c54b8f5115062bec8298bcd00fe1f9482a8a8114fe376c65281411146334a82ac1e50abe33646318e6d1c1a2dc45c88d5f129a2e9c58f8d8aa0a7287c69f8beb126e2bfa828ca6b19ba2a546488ae90d2a2bec5fb8b03148a28ec7828ad518c639b464f8dd9184e3e945d38f7d1916413e5ca8faa9e0b29145808bd3152a33746488ae9112223f47a88ac51ef22bec7a08ec91e863f1c7328dd91c1a309c7828ef3179e3582826cb01152a33746488ae911fa34ac2af8d0b19b23d047648bed98c62c225d2cba517da170471e8e96a0972a94752cb9f1d494056580886d146e291454a8cdd19222ba44488afb17ee376c0f2855f19b2318c7368c9f1df62f3403f9014a0832f3c82090111d3219745c08cd0a06b2c0454b8f51152a33746488a8315d22c6c57f8beb10da29144488ac516420e8c7bc8afb143e358403f87e50b7a2c247328c631c1a33645b88d5f0abe19740f28c051bb640d46524d178c12302468b8db2a0832f3c2f98ea117de2bcc5528ea4a06f2f3c2368ea116ea3292824ccdd158a2c841d18b011bb6411c54a8c9115d2224454b8f51150641243048ddb1a8628dc53b8b0119ba2b1459083a3152a32445748891152e3d4454190371c8232947b18d7b17a2109c14c8e6319b640e4820504995c22c6c57f8beb10da16f46b05047946e2f3c2368c09208b3294821c26316ea369a820ca1f17d540e63fc8d950dce020c6b58d3a9c832dd445190391c8140fe7ba8cdaa07b37bc5e6807f0b8e3834182840d17f540ee6478e94a073369c22750379bb62c045e68fa09ec728dc57d850701e6405680a8e0ca0672c0454b8f51152a33746488a8315d2273c7a08e912066040459f8beb15fe17cc7b150359602337454a8c9115d22a5c7a88a8114f6341c5708b1b17de2e944128da2a0672c0454a8cdd19222ba447e89cf1e823a0a818ca9519ba324457487c3152e3d445418a911516160c7ef89d313f635bc5f8839d199e2fac62c8aff13e240be2f98dfc9cf729d45c98cd1001a31241b88d649b07303c74a4db387762b7a748cb01152a33746488ae911fa3d047404b7b9cca3762626cb01152e3d4454a8cdd19222a0c5748b1b15fe2fac4368bef154a29ac4488ac516420e8c7bc89431bb23134732877b0a363bec66d807f0b4a383c6e78cb91abd31365808a971ea22a5466e8c9115062ba458d8aff17d621b44488ac516420e8c7bc8943150229ec6ec8e650b7a37bc6b0807f0fca2f3c7078ca51abe31346354b1b8be627fc49b8ada9c832a0453d8b751746368a56bcb01152a33746488ae90d2a39b46ec8c271612260c4318e26960326745804ccb99962a0a56dcb631bf93e065b18f809f3b318c700502d94d2176c2308dbf1b3a302c2404f4d94fe29ec7a68a60a047273c7c94ccb855608dc7ab5029a0522a0a815ce6d194a318c6ed8d2d19b12c065808e9b20562c0474d8ccb1fe634ac66e8f51152e2a546488a8315d223f45778ae11fe22b8c8028d0b03ca376c38682f3158a2c841d18a7f14f629a4811826318422b7c5f7902d20420e5c652502d99ba2b1459083a3152a32445748f5115fe2b4c8108c9b1949332e5808a37148a3a6c66e8ac516420e8c54a8c9115d23d4454b8a9114fe29ec6658cd90abe07946ed902d1fd63a6a816cae305e61c348168f9d15aa29cc60190111b8a098c003843918421d2c56f8bef14b62b6c56c8ad71cea003432e894d1a4e39047218ea11c6e2c6c4af8b7f15e62dec5ba8b711d2232946d98ca920421a945708d831cf540b674d870d05e627ec66e8f5119b2157c0f28ddb146e2b1459083a3152e2a546488a8315d229fc53d8c191b2e2bcc5ba85511a02329471e8bef0e962dac1fa8a5d1bfa401c6da8ad4a05729a451b8a7f14f60bcc5fc826318162e9c4af5029909e22bc7ab4b239646257a813c70d17f240968088262a04728dc6058ba712bd360e20a8d829f3b337454a8c9115d223f454b8f51150627747c9846f15c13f4e4058f2ea0432d9c4fd83f51f0319046fe501f98f22bf2665cb01146e291474d8a9519ba324457488fd152e3d445418afb17ee34ac5818a7f14f6318c7368c9f19962b8c80f8e0d1f020bcc3868a6920422c045348e9b0e1a0bcc57d8c631cda332c80f8e0d19ba2a545718a4517ee327c5628b2107463244574821b1ea22a5c6ed8d431fa63e745228afb17ee318c64f8993132228dc54a8cdd19222ba40a28b03200e365c5fd85510c3232646458f131a3a271a810c1e51a16404460182631842))) (q (q (ReplayFast.packedGroup 6 0x411c6b05049952a33746488a971ea22ba45808c071da22b8458d8bef07762a0c6698a4514722f4c4488ac516420e8c57d8bf71a56327c8248def15c6352c7488b711a16369c0f2844f18e13b465228a39180e2c0454a8cdd19222ba44488ac516420e8c7bc8ed118c6336456a8a690abe3d0474881e515c6376c3048f75208e336c6b08d3f053239947b14ed1948a301c5808a9519ba32445748891158a2c841d18a971ea22a0c57d8bf71a5639b464f904915c63f7c7488def1a1607945348f62a093291457d8bf7193e39b451c8c0716022a5466e8c9115d2224447e8b0318b634ac304904903ca157c6858cd91e823b447a28e8513aa2d2c5aa8c8b1882383468fc24f1a3d414e82a8c0719ba2a548298ae313f63d445808a9719222a0c7ef8ae90f862a445458cc11fb6330482a8a3b19ba3d445808a97152a3244541905315c63f7c6038ae911222b1459083a31726325c6318cd914ce157c66881e50cba25346ed9037192a3c8c69f4c97948a301c4fd8cdd1ea22c0454b8a9519222a0c7ef8ae90f86224434a8afb17ee29f453d8e6d193e37646f78c27179a277c79d8bf1174e38345ea8ed5192e364a7edcae1199e31644058b651dea2fc438a89c9206933065229055180e337454a905315c63a447a88b01152e32445418fdf158a2c841d18ae911222bec5fb8f4915aa07946318ddb1cda327c8208def15c201fc3f28b1b1c1a32946608bee9d2327ec66e8f5116022a5c54a8c9115063f7c57487c311fa27747488e831ade2cfc5138fdaa08328ec5228cdd1ea22c0454b8a9519222a0c7ef8c0715d2224434a8ac516420e8c57d8bf71cda327c6ec8def184e2f344c189df1c82359c65289af08da3582829d05314d641545538c0716022a5466e8c9115d23d4454b8a3b1f422b8458d903520822fba7d0ca3b14d62a9c5c98cd1001a38f40a08ac31b663d3a829d05502822a9c6038b01152a33746488ae911222b1459083a3152e3d445418a3b1e9207946ed9053148a05045808bd31f42318c56a8f43179a31d27d0cf4903ca376c52290550282301c5808afb17ee327c63a8bcd1f41414e5708b1b17de2e9465287e508da414a7a4ca4516022f4c54a8cdd19222ba457d8bf71a56157c6858cd91e86318c7368c9f1bb23d24613505596022a5466e8c9115d20d245628b2107462a5c7a88a831606316c57d8a91151632a482a8bc5138e29a47aa8ae119a63e447c18ae30bba336c6ed81e50abe413466c8c631f8a39b46678c5910162d946d58b5d16b62d447068c8b18820c145fe4f559952271c5349055178a2c0466e8ac516420e8c57d8bf716062a5451c8f9115c617747c18cdb1bb607942af904d19b22e4c6318cd1148a39b40068c9f1a4e26444c9895f060a18647068f5519153e0e51c8a6919ba2b1454b8a7d152a29fc04b8c1d1b7e2aac3308c0b1bda417e60a87ad1b85271e82a8ca916022a5466e8c91152e3d444e3905f15c23fd65338bc5152a324453f8a7b147641845718ff514ce2ba454b89cb15562b7c5f784b116c639d4776800d179e38f47c14ff59032098c67090111cea0eec7fa506194ce29fc53d8aa71032098c3688ce118e639d438d8dcea0bf32a44e38a6720aa2c0466e8f51172633440068e3d20572f1453f8a7b14c22f3c5628b2107462a546488ae9152e28ec82d83bb114620645718bef139618d47768c2716d640ac6ec49c7a0aa2f146548b0119ba2b1459083a3152a324457488fd152e3d445418d2b14fe29ec4e38ae12046342c56a81e518c6376c7368dd9184e18d44628ae319b629ac55385a51b9e14d460d8a3b1031271e82a8bc519522c0466e8a9519222ba447e8a971ea22a0c7bc8a4520b63e3e5718635184e37647368e6518c6407456a505b947629fc53d8a6b154e20643688c731b9e09c456f8b9f0776323a63aca7d14f629ac5538c74a0b3349c6de505599ba2a5482a8ae313a63d445808a9719222a0c7ef8ae90f862a4454590591952337454a905515c6416c82e8a691ea22c0454b8c9115063f7c574889114fe29ec5c98cd1001a338471e8c991f1e274c66e8f51152e2a546488a831fbe2ba43e18bcd1b2a2bfc4fc8bf117aa271a7c7cd3f179e12145305059a0b22b827e2ca3715f62f3403f87e51ede32946ed81e5090a157c6878cd9060a3e7282eca3714d241745808cdd158a2c841d18f51152a324457d8a97209a2b540f28c631bb639b45848fc5179a3d8c570807f1c1a0c1456d4fc593a633747a88b01152e2a546488a831fbe2ba43e18891158a2c841d18a7d14fe29ec69f8d7f1f8a2f3c5e88cdb0c62025c7c74adb890a343a7c7cf8f14c13d8e6ed8a37179a390465284851ec531c66ed8ae9152e2a045e687e5194a31c45e785c117de27e456d4d95800e2a5466e8c9115d21f0c54b8f5115062b145f58ded073a2e7c61e8bd51b0141764e98b01152a33746488ae90f862a5c7a88a831d2204040bd8beb1a622bfa82dccdd152a415457189d31ea22c0454b8c9115063f7c57487c315222a2c82d8ca919ba2a5482a8ae314763c1465a8a6713a63d445808a9719222a0c7ef8ae90f8622445628b21074629fc53d8b9319a2003432e894d1c7a2c7c64a905d17262a5466e8c9115d21a545e68f231bb607942af8cd918c639b46ec8c271b2a3e9282ecd3f179e07cc5308ea11396) (ReplayFast.packedGroup 6 0x302c5d38ccc991f373c1388adf0776302413186d11b4e2bcc6474b0193aa2d4c69c5055948a2bec5fb8a97162a2b5c7ae8c63193e292c6438faf184e3e1c4c18b71185a331441887550e1a28ec60c4fe596c63f9280aca8302be02047ab4ad795ae40545338c07152a33746488a971ea2415482e8ae114f22f7c5808ac516420e8c5748a7f14f63b445718fd3178a18d42ee8a191bb2309c51b8f831c4a29fc53d89f916c63bb45e7875314c2410c5934e2597de2b345658a61183a098c18f8da717063892568cb7f1d41286654a8ed115c629145338c0719222a5c82e8ae117be2b1459083a315062ba47bc8a7f14f639b47328c6319b2157c0f28ddb19b628ec50c8a7d14fe29ec50b89f916c62b7c7768ad115a62f3c66a4a1995fe2fbc5f58acd073a16f445f8a611432098c46d8ce11b4e2c5c5bf8fd7848234ba7e9ca9115163f4c4fb8ccf18b13f4e4e98a9519ba324457487c315222a2c7e98bf0a02b2a5466e8c91152e3d4482a8ad720ba2b845ef8b0115d21f0c4488a831e3e37746338a9115164054574815f209a3f5a80acae313f6160c58d8aff17d6333c62c880b16ca3bd461e8715144a358282eca830b9215cc7ab504d96362fba790c5c91e413b460af808115bd2b5e5808cdd158a2c841d18a9515ae3b44603904d03ca376c82e8ed115ae34f41318c0b174e333282ecae320ba2f142ee8f8319b53b4656b8a3720aa2c0466e8ac516420e8c54b8f51152a32445418ae91da22f142c1877b07a6146c5718f4914ee2b8458d8aff17d640547ba8cda9da32b5c51b8a4520aa2f7c5808cdd152a32445748891152e3d445418afb17ee3b44818903315c62b547a48a7718c62b84736903d193d2b5e5228b01152a33746488ae911fa2a5c7a88a831ef22b5c60390511f1e41445e28cdd158a2c841d18ad7180e41340f28a3b1bb6291482a8b01152a324457488fd152e3d445418afb17ee29f453f8a7b154e3d2440c8ae10bde408c60a8ad518c639b464f8dd9184e23146d68cdb0776169456f8ad31785414666e8ad7180e28ec54a90511e0a32d45714ad7948a41545ef8b01152a33746488ae911fa2a5c7a88a831ef22b5c6318ad51d22218c2c18c2715c637647328f4915c22c6c5ab8aff20823a12748cad718c6337456a8a3b19b2157c0f28ddb20aa2f7c5808a9519222ba44488ac516420e8c7488ae30282411466e8a951d222b8c5228b0117a63d0c7a88f791de6398c5bd8c26a08311045f54f498d521c7456f4ad7a0aa2f7c5808a9519ba324457487c31ea22a5c5488a8b1cda2b5c6ec8c2710c63d240f28ddb20822c047368dd9184e218c7a481e51bb63d4466e8a4515f62fdc64f905517be2a546488ae911222a5c5418def14762b1459083a30282398c822504195c627ec82089df15c23f4c5f850459ac22f3c23690451e9d398e6a18bcd158a2c841d18a97152a32445418ae917a20b0c14c85bd1cc6336c5f5903915fe2c6c5705055a0aa337454a8c071602414c2c18ae3154e32445748f51152e28ec7e58a751f42345c6688b7f17022e4c5708b1b17de0eec81d4fa19f96291466e8a9520aa301c58090530b062b8c3bd8863178a324457488911ea22a5c5418f79184e37647368e6518c633647d0855f15c2079458d8cd31bb62bfc6268beb179a3bea7e5d0551476337454a8c071602414c2c18ae30a36218c5e28ac516420e8c7e58dd9184e3e5482a9053178a301c580851b19ba2a542c18ae31476218c7e58dd9184e34ac53b83d30ef62b1459083a3152e3d446488a8315d23dd466d903f16023d0466e8a9520aa301c829858315c61dec5e28c9115d2224447e8c75179a17dc7e4503f95c22c6c80a8aec9f2b318c66c8f750abe336c7ca4fc99f9235da695ccdd158a2c841d18d2b1a16079481f8dda9f97415451d8a4519ba2a546038b0120a6160c5718aa7178a2b1459083a31ea232445748f79152e39b47328c6319b22b542af8f411f9607945e68ddb18ea2b8458d87e517de2e946525053a0aa414c51c8c0716022a5466e8c9115d222445628b2107462a5c7a88a8314fe29ec7688a731e8a318c66c855f03ca376c8238ae31fbe3f1466e8f5116022a5c54a8c911506411c5718fdf1e8a318c66c855f03ca376c82a90531da229cc5228a39180e2ba44488ac516420e8c7bc8a7d14fe2e4c668800d0cba35ac81b8d3f1ac23d8c5e88e65209218c47e1504999b640dc8244fc595c22c6c7e2903515fe2fbc5e78beb155640447f382630e95411e66e8f511e8a318c66c855f03ca376c82a90531da229cc6038b01158a2c841d18a9519222a5c304904719822a9c5c98cd11586197456f83bb2095330681a8ae09e8b414c82a8ed114e6291451c8c0716022a5466e8c9115d222445628b2107462a5c7a88a8315f62fdc53f8a7b193e3d1482990551da229cc6038b01152a33746488ae911222b1459083a3152e3d445418cd31f8a37ba7a2cae1172633440068d271c7a345c5718fdf13f637bc5e68e41090a36fc04b8f45179e17cc7d34f459fbe22446b085bd05322fac5938f4515fd3e9e7d3874a9e8b2dac77650498532358268bc00d1c7a29cc51c8d169da3301c5808a9519ba3244574889111fa2b1459083a3152e3d445418ed115c22c6c6698aff17d641246318cd915aa157c8028b5703ca2b8c7428ddb1452)) (q (ReplayFast.packedGroup 6 0x2f4c39185831eee309c6fd84bf1d6a31446318c9f162604ec1778fcd1cb6352c5f88bd513d6202c22a8d0919162e645378abaa0ab2b5c7d98cd513f62a5c78f8ddd18ce292c57d90551b621fdc35b81c3129233bc68e8a9516e23e146628f531792324268ecf8f1a3a3e1425f8eb518a22bcc5ba8c631a0225a47368be71c1a2dac0e58e1116aa11fc8284db193ba27ec54b8f1f1bba319c57d8b03152a36c456b8afb1f3a2b5c5818c5b133e33147a98f7b1f622d2c5a98d43174e322c6ed90309f3b34747ce4db1897e2ba475a8c511922318c6628e6d1b622a545748c91198a0bcc38684bf147627744fd8a4b15ae29fc53d8b711c4a30bc60c8d091c7a07fc5ab80f7184225a47418e3307ea2f9a6d8ce0d16aa414409d82ef1b62396c5f889eb101611546848c8b14de2c9a82acad71f6633547d78a95184e05cc82a8c91198a2c746234abb8eea12146734b1394962b5c78f8ddd1d6a321c6a18ddb03ca157c57d8c5118c639b45818c5b20a22d2c5a98b551882322c706824f0eea3b026fdc5830e4627744fd8a971e3e37746338ad711fa22443e18e831d0235bc59f8a271e1e37ec6318b13157537ee4fd89dd0e4623f47418b3f1e1e160c3e18d6f1d02289c59d889116be2bec5fb8eb9193e37ec4c98ec91a263abc03c8df69eef160c39189fb15ae3ebc5228f1f1bba2bec5fb898320463ad46288c63193e3ddc6088e131c4e33f46a8502393ba2d7c34a88fd0f86359c7418e811ade25f459d8b4b135a289c2c48df71d0e3a9c42f4f8f95ae3e7457d5051897e27747418d3903962b9a7ceccc51ea63ec45aa8f9c9a3b23f40a28a3b13ba2a5c78f8ddd18ce35745228ad71ef22bec38682f314d240f46318fad1cca38345aa8e831a72072c07b8abb1d9a265c4cc846f1a1e365c60c8619042a2dfc5798c6918f234746c0503d93ba2bec7368e0d164e2d547418d39039603dc76650338c32343a7c2c2f30e1a28ec53f8a7b1d4230bc3468e3d1b8a30847c250319d8207942af8fa7849e31024cfcb71147629fc53d870d05e63a8461789511c7a1d2c52e8ba712bd36c60e5879119d9311e3868ad71f5e309c51d8a4514963ecc2ff83a318ee311a58ecba70e1a28ec5b88ea105ce323653e8a7b1062287e3aa8d8ea08729a44ee8a4515ae2bec5fb8b0318b63ed464f8d431f5a1fcc7648ddb1cfa072c07b879103ca2d1c5a58b531d9a157c6208c8b05c6093c3ba8ed5197a2c1266acf1f1bba292c56b8a9519aa32446518a3b208633147628609143e146c7ba8cee943f3c7c6ee8cd51946410c54a8c91198a3b1454b8c6715ae3ecc79e8fb71d6a31446b189aa9af73eb464f49ab98c6352c4d54fb794962b5c76d8969198a2e0c3048a77147629147d98f7915f629f4540821b11223f3c6318fad1cca3dd47068cef16aa2cb40798d7d1f6e34fc6bd8a1f174e2ebc285843b17a21f544af8ecd19ea19846468b1d0e4236c276dcb7511462ec27e7c8910c1228ec5228a4b15ae2bec5fb8c9f1a963f3c6bd4b8394962b5c5e7846d17622dd44b44d4b95f639b47068a3b14962b5c6a580f3114625a279ecb7117620eec56f860914ee2a9c1388dcf05b2302c1828ccc976328ec7fd8c089d8b2b5c7d78a4514963ecc2ff83a318ee309c4318ec510c6260c54b8f1f1bba319c56b8faf148a2bec5fb8bb11e7a276c56b8faf0d2a23f44488d6717063ae476d8bcd133d2e0e56b8a4b190e350c6ed81e50abe2e0c66c8c629e7b3ad46288d6318c6327c7bb8e1318213b167628c871a86376c0f2855f1e7a3eb46318f8697072e9c4ed8ad71f5e291457d8bf71606327c66c89ad1efa39f46458a6b168e3eaa821cf1f1bba33547f58ca2988f3b146438f97188d3f3e14c8f7519dd323e57d8bf71cda327c6a88e0c9a3f2d2c5a98c411a3e322a66acad71f5e292c7d98a7d14fe29ec66a8bc51476323c82788630a36309c677809714d23f3c6df4c8f94762f145258ad7152e2c546438d431bb607942af8a4515f62fdc7ae8c63193e2ba453f8a7b1dc2323c8218cc499ab2a5c58a8ad71eba318c5748fb314fe29ec66a8ed3146e3b2c242904f17062dc46838da715c2098c58d8fa699ab292c56b8a97162a321c6a18ddb03ca157c5228afb17ee3d746318c9f15d229fc53d9055146e323c66282f320853b864a481c3148a2bec5fb8a97162a2b5c7ae8c63193e2ba447e8a831f5e2c0c6138f87049a276c7be8c8b172a2f247418d3917d62ad45328bef19aa3b825e4cbb11476292c56b8a97162a321c5748285167e2cf45ab8bc915c225a45948e4099ab2e9c80cc5f720312e0e51b8bd314962b5c7d98d4b1355413e5748a4b152e0eec4518bef12d227fc8274d0796e22ba454b8ad7149629fc53d8da704c6113c3a58d0713962aac4b48bef209f2dac7874ecb95060c842858eca9da7291457d8bf7152e2c5456b8f5d18c6327c57486951f5e2c0c6138f871306389c5d38f7d1822322c7698a71209d410e3868a69164e2b848218b57146e23f45818c5b003e3d7c74281d518822e241278ba71a21410e5f78c211a02098c5798da6964f1c341798a3708de365c2a88d27174e257a712cb7105c6306280bca4515f62fdc54b8b1515ae3d746318c9f1cda2ba447e8d51139e1fcc7068e7d16e22d5c80b8c18991f28dc54a8ae314ee18245538c8f05b2) (ReplayFast.packedGroup 6 0x2fb265bc8fd1a3e2a5c78f8ddd18ce301c4e78d5d148a3e1c6518a6b1f263b247418b09168e2d4c6348ba71f55358e5748eb518a2358c6518c631f22327c6138ec905de38a465b85d71e493eee14c8d7e9c27301c5228afb17ee3c7c6ee8a4b1e963ad46288c63193e3b2471485d705de32dc5e98ad714763ebc7928c269e972b5c47e88911d922c247a58c629e4b3c947d28e131a7e2f3c7dd4bed9d923d745f64f938642142c21d8ecd0282416a68fcc07139e2a5c54a8f3515ae292c60389cf148a2bec5fb8b03152e2a5480c8ae9162a3e1c47e8c871eba3e446a18c6315c6376c64f8c8f198a07943f982f30abe39f451b8d1f18b53cd679a8cc519223b145748a8311fa3e4a80ccf1f1bba2a546488ca31fd633127c3c8fd15ae3ebc61389cf15f62fdc5818a97162a3d746318c9f1f0e1fcc73e8ba71efa2d1c5ab8c8b15c2299480c4cd5948a292c56b8fb315f62fdc54a8cd517be3fb476989dd0b063ddc5058a0f1dd63ca46488c630ca62ba464f88fd11223a0c7408d1314762d5c4d8846d1d9a35fc4b48bcd1c813dde2c189dd13f62b5c7d78a451e3e377457d8bf716062a5c6338f77184e28dc6fd8eb518a22c4c631813b05de327c72d8fcd17e22f344f58455191629bc30c8ada9da73fb466a8ad71f5e292c7d98a951da62f14431851b184e33bc51b8f471dd63dd45714f4795ae3ebc4318c27146e292c28d8cef178a3c7c6ee8f4715ae3ebc4318c271496146c6778f1f1bba28dc5e28bdf1706224447e8a971e3e37746338ad71f5e218c6138a370ef62f145228a4b162a413c8208c871eba341c6a18c631f1a3f225c1cf7519453d1e5748f7519453b4e7f68cd517be2b5c7d78a4514963ecc57d8bf7152a3b4c5098a0b141e3bac7948c8719222b8c631865315d23d2464f88fd11223b347a38b57184e3a145c18d489da73fb466a8bdf148a292c56b8fb31e3e377457d8bf7152e319c76989ab138226ac56b8fb319aa3fb47698a37152e3c7c6ee8c6717a62f7c5228a95112228a44e490411922328c5c186091f6e34fc5e68f9a9453224447e8ad71f6633547f68ed3152e3c7c6ee8c6717be3a0c7408b3f16ae26ac5708ca3170635845148f0f1d99270625f8ae91d6a31446848ca318c62d5c5c18edb193e25a43f28b671a7e3f342eb8e831d0a27042208c3f1429410647e8ad715f62fdc54b8b1515062b847ae8b1b16ae318c5f78e85193e2ad48204f0f93fe3c3a4d5cad71f6633547f68ed3146e2f4c5ef8f1f1bba2a5c7a48ca3162a12148278f5d1a0e26aa762ca97152a32445718f4915c13b4e78f8ddd1fda2b5c7d98ed31d8a328a7f6ccd515ae3ecc5818fed13ba408c51b8f3d20622f1435b8f5315ae3ecc66a8fed2046277479e90310d6e292c3fb8cef178a2f645778a3714fa2a4453f8a7b151629a404b8dbf0cc2004460a8ca71c7237040818bfb1b1218646dd4f53998a3d4c7c78fb1200a2d4c18285f7191629bc5fd4f3d97be3c7c5488a95151627a45058a0f1dd6333c6488a590ca62ba457788fd1e7a3b32818cfed15ae2c0c62d9031152e3c7c6ee8c6713ba27ec5ef8a4b15de0bcc3868ad3097e2c4c684813b05de396c7938bf0a06333147a98f8f1ef63ec45a58b531a86322c6ed877520612b4e4ee89fb17be2b5c47e87c31d063a046b78b3f16ae289c7668d0917d637f456983f512d20e5c64d5005952e2a546488ae915062b8447e90049e4f202c4f5502395ae3ecc66a8fed13f62f7c7d78a95184e260c0b9902315d232447758cc5163a311a7f6cbdf148a292c56b8afb17ee2a5c54a8fed1e4e3b847c281c30a0233146488fb115c62ba45418c631e923b6c47e8c9f15c225a45ab8b671d0a37f42208aec9dc33c9c7f68ad71f5e2a546138ee113b6324479a8cc49e4f3fb45ef8ad71f5e29145258afb17ee2a5c54a8f2713b630b2793cc271f0a33146488fb115c62ba45418c631e923b6c47e8c9f15c225a47c98b5716ce270474284411e4e2faa7c2ca3b17be29145258ad71e3e377457d8bf71606316c54b8aef1fe23cd41798ca313aa2ba458a8ae111fa321c7ae8b571a86318c6458e851bb6327c0ea81e50abe31045c4824f0c3234427f6cf1f15222a5454589e91dd6333c5718ff114b130b65ef8f1f15222a2c4c18c2d13d23bac7948ccf1fda2962616cad71e6a33147bd8fb1185a2fb279acbdf1e3e377454b8aef1fe2328c5748ae111fa3cf65ab8e8299ab29145258ad71f662bec5fb8a9519aa282c5078eeb1e523244631865315d239b464f88fd11223cf457189dd1e6a1c8c2c18d131d0611b451d8b5716aa25a47668e0d026a390279accd51dd62a5479e8ae319222ba41428a91199e27a456b8faf14963c7c5458a591e6a1fdc0b98cef184e070c4a48f8516622dd465789689e6b33544f48a91199e3c7c5458a591dd62a5479e8ae319222ba447e86531e52318c56b8fb31e6a267c534903c9e6b2b5c66a8eeb1496284c6438d431bb6079458e8f349e7b292c56b8cd51522333c4f48faf1e3e2a2c7f58a591e7a2f14431851b184e33bc51b8f749e7b33544f48a91199e3c7c5458ad71f663bac7948a4b1426321c7f58a59148a2bec5fb8c63193e2a546488ae91f5e3d1c6138f3d17063f3a7a3c9831e8d335656b8faf148a3ecc78f8ddd15f62fdc5818a9718ce33544fd89dd20aa))))) (q (q (q (ReplayFast.packedGroup 6 0x2b8c5f88d6f17aa1a148124dc595ae3ebc6138e8f19aa2bec5fb8b03152e2a544c18dc515ae3ebc6138a971e3e37746338cd515f62fdc5818c1519aa3fcc5844c15897e2ba47b58c63193e26747f98a3b182a1c346018ca30c521a244ef89fb1c5a2fc441889eb101611546848c8b08de29b48034dc5998a2b146488fb115d2318c34a87c3193e3df46458a67171e371480a8ae313be27ec6b38bf1174e11645ea90249b8b33545c78a9519222ba453387c31b8a3344571800d13be27ec65d8bf1174e390a812ccef0972339a721cbd51cdd3a3e5228e8e997332e46b24e8f97be3a3c56c8bc515ae3ebc6138f1f1bba2bec5fb8a971c862b5c5ef8faf184e3a3c56c8a4b178a335457d8b0314fa2a5453f8fad18c639b471f8c0714ce409c6628ae3013633bc81283bb15be12c43d68e75001a32ec6b58dc30a0a3dfc5d38f7d1c1a2c14645502599aa299c51d8a7f14f640945304e43993e318c7d88e1b198a328c0b9902799aa299c51d8a7f14f6409a71fcad71f5a318c7368faf184e28ec57d8a9502e62b8c662870d1efe2e9c7068c8d16e23a841734ad995ae2bec5fb8ad915ae3ebc52d8c2695b3327c6318fb1182a331252dccd514ea2b5c5818fad174e3df46458b8f1f553cfe66a9061180d3a3e56b8faf184e2f7c66a8afb17ee2c0c54b8a951d1e2b5c7d78c2717be2a5c78f8ddd18ce335457d8bf71606305458484bf15d23dac6518c63193e20c479f8a6d1efa322a747ccc519223ec45748c630d2a39b464f8a3b1efa322c5c78dc514da3344571800d0cba25344ef8cbb1c6e2c7c79d8ba71c1a2c147378b711d1e3a8457083bb0c822fba6e2ccd5171e29d4553814119a20034624850f1ac93cfe3868a3b133a2f7c66a8a7f14f64044803826308de1d2c6848aab0c822f9a6c1cd831abd2c2634a8a971e3e377460a8ad71f5e309c7bc8afb149628ec3868c031cca2c246318e1b1946277c7a68983163a383479f8f989e9b33548218a672049300e3868ad71f5e309c7d68c631062300c7138fa513061d547a64c038e1a28ec4ce8cd514fe29ec53390111806098c3a58dc514b62aac56f84b1102a2b6473a800d1c7e390c739807c982b335453a8f3994761c3480882631e71314664c800c9c272cec59c8df69ecf2ba47b38bee9e9731b46cd4d57999a355c6b24eb988aa3ba2528ca511d723e627dac74b15b2296c03e4fd1909e3bfa50fca7d14f6287a70dcb151eb9347e6c58c6d089d265e4cb8f9899ab2b5c7d98f1f15f62fdc5488a951516291466a8c071476347c70d89e91416283c7758f29199e32447e88c630ca62ba464f88fd0fe63b246148bdf01ee2964766870d1f6a2f147124e1b95ae3ecc66a8d1f149628ec7d78a7d14fe386c7a58bc50c6a17746138cef14d2417a7a5cd1f0e462b5c5258a3b180e273c5228f1f1bba2bec5fb8a7d14fe3d2c7098eb518a229a46318c9f13263b2409d82ef1c2e386472d8bc11aaa33bc3188097183a36fc4e586611ade30545eb8dc29c372a5c78f8ddd18ce2b5c7d98cd51a3e292c51d8c07148a2bec5fb8a9514fe29ec70d8bc515ce2f1454b8f1f1bba319c68f8ad71476301c4e78a451ef22bec54a8a7f14f623f46478a3b148a2b5c57d8bf7152e2c545418f5d18c6327c80e8ec9198a2f7c80b4c8f992233143868bf904c6369c5b88c8f18c63eb47328e0d16aa3f1c69c8bdf039603dc7a6846f1d992b9e25f8ae91d6a31445738c9118c633147368c9f0e1a2fe47648263183604ec3af8da70d1a394472c8b3116ea2dc44b48e0d16aa34b45778d091e4e33a2696cad71e9a37145e684391a5a35f270dccd514762a5470d8ad71f66335468f8a3b180e2a547c38c91198a1c3482182631816369c5b88c4714d20bcc5d3895e9c372ba46488cc50e1a410c1318c0b1b4e2dc46238a6905e62e9c4af505f812e30746df8aab0cc2417c56f4d5585321a140568d549a5b1ec467a4ae7897e072c3c88ae6a08729fc53d883117f13ed656b870d11fa347c51d8c071f5e291457d8bf718c63ed464f8c8f1a86410c6ed8d2d1c353e1e47e8a971e3e37746338a4515ae2bec5fb8b1515063e1c7ae8c63193e323c80e90431989347e56b8c07148a3c7c57d8bf715222a545458d1f13d23bac7948ccf19222b8c7e88c630ca62ba45b88c9f11fa3ff47648a5917be3e4a68fcad7149628ec6038faf148a3c7c6ee8afb17ee2a5c53f8a7b18ce347c5e28f351f222ba447e8ad7152e2c547658bec9f23328c5358aa71f2220645ef8f490da231cc70a88fd0ebe12fc75a8c511cb234246318b57193e3b6c5e28b03118a33bc5e3850f1efa322a76dcc271db630744b482a70fca2d9c5788bd51b553cd660389cf152e2a5479a8d1f178a2b5c51d8c07139e291457d8bf7152e2a5480c8ae9162a23f47ae8c63193e1fcc73e8b5715c2416c5719017198938564e78ad71d923a0c5848b5718c63b3c7cc4f91978a2b5c6038a7f14f63e445358aa7184e206446286d119de31cc70a50178e1a405a68fca971e3e37746338ad7149628ec6038a4515f62fdc68f8d6317be3d2c25f8ae91d6a31446518c631e92327c6848ec91c52175c70986091db63dd44b48cef0fca3eea6b1cd1f17a62a5c78f8ddd18ce2b5c51d8c071f5e291457d8bf71ac6347c56b8c071e3e377454b88fd196e3e446518fe1162a) (q (ReplayFast.packedGroup 6 0x29ec1dd8aab0e9540ee75c8bf0970333546688e7516fe2e042588adf07762aac81d4fd7970e3f5a7bfcc631cda28dc66a8a7315f62c0c7808c8b1efe3fec7ea8e0c9eff335457d8d5f1faa38327fdccd514fe29ec5b88b911a0a2b7c5658acd1ff61d2a780ccd514e629e45c78cd11a5e341430c8bfe982728dc66a8a7316ee2e3c6978d05086e2b7c6df8acb18252ec62428dc4958733547688dc514e62b0c3048dc49587345c5618e7516fe12c46d98bb09c2f1dd469285051b7937165228cd51b8a385c56b8faf184e218c5338c07118a3f7431a8bc51e3e377457d8bf716062a5c53e8a7f1e02328c58a8f5d18c6327c7bf800d1c7a32ec6b58f8907762b7c3d68dc30a0a2e9c7be8ebf19153dfe6318e6d19aa218c5338c0715ae23147ee8bc51f5e2bec5818a7d14fe3dfc5d38f7d1c1a322c5c88d2f086e0d9c38d8ebf1856370a70bca451c2d38c653a8cd11a0a057c67b4e179b8a2b5c7d78c271c2e2b5c7d78c271b8a2a5c78f8ddd18ce335457d8bf7160629f453d8e310f86224420b869515ae3ebc61389831b8a33547bc8f1f1bba2bec54b8a4b1aba2e145ef8ed11a06318c70d8fad132e328c73289d713be27ec5f88d671f462f545d3897d12e63834108896f05ba3b646348c8714da3db45e68b2908da34fa681ccd51b8a2b5c7d78c27170a3c847688bdf1476224434a89831e3e377457d8bf716062a5c7368c9f1f5a3df46818c8b1ad233545c78b7715ae1a544c18a671476292c4488bd314f215a442384b91d4230bc7238cef0cd6197422c82991a5e359c6bf83db1f522e9c5828f2a9ad335a42de89af1ace277c6518a8315c22fac58d8fe29c6312fc5748eb51ed6318c64f8a4b1c62309c66a8a7d14f629d45538ed102823f046b2881b194e2e9c6504e319946277c4fd8c150c521a247188e2d012233b45f88bd513d6202c22a8d0919162e4c5368c5115ae2f3429f8d3f08da25a2628cf2119a231444fd8a3b1496335456b8569108e40448128af316ea3a644b48be708da0dac61f4e1795ae301c54b8f1f1bba319c57d8bf714fe29ec51d8e171aba33545338c0713a22b5c7d78f791e3e377457d8bf7152e1a543e18b090ed21a5452589d115ae3ebc66a8b0318b629f453d89951322264c7d68e2702363df46438c63137226046458ba71a863e941088bfd1bb625d44bb81e50abe31043978df503922f44213829917ae33d47ee8919097234ec61a8d8e9613399464f8c631c36265c5848a3b19aa3b440a08f3e9613328c5848bdf1d1e2b5c66a8a6713a22bec4e2897b130235bc5f882110d0a2f547ee8ba714be07dc25c8e0d18d22e446734e8f9ace275c5d3897d12e61cfc26182111fba30f416e84b917aa339c6344b0995ae318c4cb8d5d19aa299c4e88f7915f62c2456b8c63132e357466a8a671ef22bec4bd898104222e9c52f81f71d1e3832584cd671f46275c5d3897d12e63344108894d05ba38dc58f8b089c2f12fc5748eb51ed6318c64f8993180618a43448e171c322f047808ca319da35547ee84b91f7e292c5e783bb11462f9c4b489f9187d3efe53082631b4e2dc47df4f019476335476881411e7d300e57d8bf718c6327c56b8a3b19aa299c6038faf16063e947be8b711722322c5d38c0319aa2ff45bb8a3b14ce29e45178a8b001a19744a68ce119763a847808e6f0776228c70487ed1ae1300e6978d0506ce2b7c58283bb1d4219aa584cc691d7b2ff475e4c5198a23622676c4c519d930fe5b58c3e99db0dac6764c1593f6277c51d8c631cda260c66a8ad715f62c0c7be8d671e76322c5d38459135e38345338b8f1fba2dc425c8ce717aa1fb47b88bf11ad2396c15a4cb994ea2e3c2878cb919a140966318e6d19aa2bec5818ea10cba33446af8b8f1c1a3d367ea8c8a9e9f33547688b031efa05046458b8f15853dce0a0850f1ac935a66b48d7f179e2f347228c2e970b35743e1869513062b5c7d78a971e3e37746338cd51ef22e146318e1b1f5a265c73289d71ee6260c34a8d5d15ae318c4cb89d702822b0a7b9cca313be27ec6b38ba712fa25cc10882dd18d229b47b98cd0970b28ec56b8faf19aa29e457d8bf7160628bc5458e6d193e3eb47be8c8b14ce2ddc5c78cd1001a19744a68ce11932340c75083bb114615a45c28a7d14f61fb45d38ca0970b35c45c28f01174e2ff27b9c00d197639bc5ea87ed1ee5275e66a8afb171e2e446348e0d13ae3e8a561caa719aa29d451d8cd11586003456f8e3d07763d3a681c99313222bec5b88a5f1c192b66262839d1add3f06581850f1efa322a7d5c5c710da35fa747cb911abe31a44a68bfd1c6e2c7c75e49979496265a6e2ca451b8a2f147478ad7152a29fc53d8faf184e3eac6628ac519223ec46318a3b1f822a547d58cc51922335454b901515b13f0657181731c7e29841318da716e23f0271fca97179e0eec4518bef12d2296e4fc8f669f5737145e290271f562b5c7d78c271b8a3c7c6ee8a9702e6296c6518e1b18c5296e56b8faf184e2bec5fb8c9f14b638fa722ca7d152229ec5458c991c8a362468182d51b75409e66a8ff3204d3eae66a891515b137165228e8f19aa2b5c57d8bf716062a547d78c271b8a301c4e88a671f5633546e28ff314761c347a64fab998a2b146488fb115d2318c34a87c3193e389c7be8fa5138a322c5d38b911f56) (ReplayFast.packedGroup 6 0x269c66e8a951e422b8c5628b21074632447a88d5d1eea10bc6468cd915aa157c0f28ddb10622a5c50e8ae91ef2250c57d8a3b0e1a2f4c7078e0d1e5a3df4736839708de31a46528ae114da40848088bef04c63fea646cba715f6318c7368e0d14761c345b88ea105ce323273dce65193e383466e8f5118c6277c54a8c91152e2a0c51d870d16e23a841738e7b1b6a400c56a4e7b99ba2a546488ae90f8629f453d8bf117aa20c43aa8d889edb3a6c18a849d0e22399464f8e0d18c62b545c88f6d16e228ec5748a97202a29d46af865d1d420eec5f78b1b1cf62b827b6cae313f6277c7ef8bf114ce2f546678c5908aa202c6348ae1121217dc7b64bd397a61d545b88c189e433de457d8f21152e3d4454a8cdd192240a479c4f219e421d947ba842f1f3e3fa2790ce651c1a3ff65b88ffc9e7329d479c49a799ba2b1459083a31ea22a5c54a8c9115063dd47bc8943184e37647078e6d1cca318c4d38cd90abe2dc40f28ddb1e4233747a88c271bb239b46318cd90abe07946ed8a3b16e22b1459083a3152a32445748a9717a63ff43868ae31d26369c65f82631dbe32944188ffb17de40845708ccb1c493c8674d829f15aa2e447908cdd1ea228ec54a8c9115d22a5c80a8aa714ea3344006865d18923a842b483bb1aca2fbc58d837115c13c8657189fb1fbe299c7908bcf0776228c7b38ca49e433d4466e8a97152a32445418fdf0b06376c51d8ae911222b1459083a31d423a4c32e8cbf19a234147908adf15c22b5c6388d789fef3fcc5338ce11fee40427bfcf7515f62fdc7368c9f1bb213f46134c0383ee300a560cc631cda376457d8bf7193e2dc45c88b03174e3df476a8d5b1582322a601c2dd04212b5e5e7846d1d56329270bc9fd1d3d3b7e5408a7b01ce07fc6354f75948a3dd27d5cb91146e29cc3ba8fab17fa34bc76f800d1976385a7bacf751e52318c57d8bf7193e2b5c6018f7f1eea2bec7948c631cda300c7a78e0d15ae28dc5fb8c9f19aa29cc7a68b029e9f2b5c7a78e4e9807121456bcad71f5e309c5228f751dd62a547a78ae319222ba434a8f291522333c4f48f1f1516300c7ba8f2918c62bec5fb8c9f1dd62a547a78ae313be324457486951cda194c5488ccf13d22b5c7d78f1f151605cc79d8e0d163a305452c4c0398062f1431a902714b13d3e7a78a3919aa29d47688d1717013d3e56b8faf184e29147ba8f2918c62b5c7d78afb17ee3d3c64f4f75948a3dd275ccf1f15222a2c75c4dc593fa3bc27bacf751b8a2b5c5618a39180e3de457d8bf71e7e35746128ac31b8a2b5c51c8f751e7e301c57d8b031f5a318c7368e4f1c1a304c6db8c8a984b399464f8c63132e3e647278c131c1a3d846344c1399aa29cc30c8c2518253d360068d2712be18647a64f75890a371279fccd51da23cfa6dbc99313223d82561cad7158636dc2c18dc5146e2f1466a8a731e3e377457d8bf716062a5c7ba8e4f19462c547ae8c631cda327c7068f01001a349c4af86191e993c0657d8dc515862f1456b8db71eea393c54b85831e3e37746518b151eba318c7368e0d17ee327c5818f011faa322a7bacad7158636dc28d8fdd1b8a28dc5e28f749b6f35746e28a3715862f1466a8a7315ae3de457d8db718c63ec47d68997198a39947f9903b1c1a3e645c0800d1a4e257c30c8f6118d136de6e28a3715862f1466a8a7315ae2bec5fb8b031cda327c7d68db71c9e383457c800d1a4e257c30c8fd519152be656b8fad1b8a33545398b031faa322c5c78af919a13e6652589991f31393e51b8cd514e62dc45c883052076257c7f98f2112a206f47508c0f1c9e346a6dbcad71f5a264c4c88a3719aa2bec5818ed11b6e322c81d8f611c1940ee5398d5f060a3092561ccd51b8a29cc54b8f1f1bba319c57d8bf716062b0c7b58c631cda327c51b903b1c6212146e24e319c623834774800d1a4e257c30c8fd519153ba66e28a3719aa29cc5818b8115f23f546454af994e629e45c7861917f734bc6828bfe982733545398b8f18263342718cbd31b8a28dc5748cd514e63c7c6ee8b71172238c465189fb17f62ba478f8ddd1c62328c5b88dc5146e292c54a8c91152e319c7b584bf19aa29cc56b8b0315f23ba4006865d1a4e38f4750895f179e1dd464589d91ff6228c5f3896906d62dac6ff8bf097f70c145fd895f0bee25440de8ea1181e393c6af8d1b9a0a2b3468d4dff9cb637fa718ccd51722371454b8f1f1bba319c68b8e309dd33c7c5488a8b02263ba27d5cb91146e29cc21b82411dbe36f257cccd5172212fc6e28a73152e3c7c6ee8c671abe34145ef8f2115f234242de8fab119e171c2eb8e2b1c5a34a45108c3ca077371454b8f1f1bba319c5618f6b18c628dc57d8bf7193e39b454a8ae9192233545398b03198a3fcc81d82f31b8940ee81d8cd5152a32446628ff31b8a28dc5398d5f001a349c5d3895ea077383481d8cd1001a349c4af86191faa322a81dccd516062e3c7ea8c8a97632d846fb4ac39586371451b87c319aa29cc56b8f1f1bba2bec5fb8a9717623ec470d8fad1946327c81d84851b8940ee81d800d1a4e2e9c4af503b93f6357451b8cd514e63c7c5488a8b207633545398a79171e33446978d050c322ffa81dcc6913b22e045ef903a9763371451b8cd514e62bec5fb8c63193e2ec47bf800d1a4e2e9c4af4ffb94fe))) (q (q (ReplayFast.packedGroup 6 0x397c5478cce9e7328b461d89631dee331c7714c6594da2e3c53c8a45134e186451b895f037a303c6828cd117fe34ba76bca6d171e3a8432e8d049bbb27a478f8e6714a531766a28ceb14a62a2c62e4c938726324c5468d451bba294c7308cea992735146ee8a53192633aa6b6c94319ff357467f4d459a8a350c6ed8d6d18ca3b5a4b3c96512c2259c6a74ac1945a30ec5604f6d9cba0d7a722ce4d018d3bf64f48efc9d87264c7618a2a94b730cc63e8d0a9b2b364c41d8d8c9ccf399c72f8f6f950a333a7b4c9ff1ed13f4e6fb81dd1a813fde51b8ff69b7f28e41798dbe9fe728e47bf4f0396963c0a75fca6d17223afc4848f3399761e0c67c4f2194ce3c82637cfd7170e31ba6afc9a51a8d294e5298d431bb628b461d89631abe3bda601c9fd1bed2d0e2428b429ffb27345a987f31cf92b0677b89629c6f3bdc4b14b43964a00446058c1f188a05fc0118de6a057299473849d193a21fcc7fac42f1cf9357e6638ee29b4336846d48577148528666638ee2a0c3041c22c8d66a01b2dc45398ac51e432e446824ac59476003432e8d271d4215a44af4c5397d223f45f58db51ab13b9e5058ee697d32fa45058c52969b2d345624ea397362dc451d8ea2958b21dc6a05043954e10045784f8b9f1614ca6cfca431b3d295651d870d20af2dc482b8e9294a717fc1d18c771b06321c5298a5512c63bdc8218c7d0abd3bde77b89671871360e7598c6319b231f42af50439496321c4ca8cd91963318c5154de19492291c77b8962945728ac5fb4be995d212fc1c98c9117d2378455c8abf141e32c2629c4bf18a5404e73882d513192b464af8d1115a225427fbc485171e18646884c2794762dd44518ea09f5f3ebc6de4f7994720bcc4af4faf9a4e2e440068d2e9a132f9c00f8d089eff12144af5059a0b20032751ca631d292cde59b8ea29ee72a9c7b94ee397ee3b8c7354ebf92123afa75eca01140e2d1280dc17d17d540b62ed8a3914d20bcc6df8c0b090240b480d8d96986f39f43388e7e9def3bdc61c4d4d9dee353276bcc371dad269e7ba89a71d7a3dfc6318faf1d7a3dfc63189a71eea3de453f8a7b1476309c51d8f7514fe29ec3ed80eb15aa3a6c7fb82632025309e7328dd9184e21142b38e9b15aa3fdc131883117f13ebe7d78fb1184e28ec4228567198a3ecc7fb826320853af64d38ebd19ba2a5c7a88a9519222a0c4d38c071eea3de457d8bf71b06337454b8f51152a324454189a7180e3dd47bc8943158a28ec4d38f7514fe29ec7908f79128640347074f21984e10bc79090611fee098c4188bf8a0c32bec56a8c631cda2f4c7064ac59d361c4414f8c271bb2383c7368c6319b22b542af8a6703ca376c56289a71476301c768814120c12b165718fdf158a2f142ee8a191abe3fd40068ae11c7a40aa6c1ce65193e37647068c63184e403466c8e9b0abe0c5424e81e515aa376c5338d8318c628ec7ba900d1d36127456a8c071da205048304d8395c63f7c5624ebd9f5e309c7ba8f7915f62fdc6ae8ebd14963dd457d8a951f5a10bc3888c631f6639b45338e0d16e22e446c18cc519222d0c78f8e3717be3b4471f8ae29c6f299c6af894d1c6e2c7c5604ebd9cca327c7068c6316e23e644cb8fb11d7a3ff45e94ebd998a12747d98a6717222d0c1dd8adf1a0a253471b8b1f1d7a300c6344f1f9e3e2a445458f329687299c51d8a7f14f63a84617865d1c7a34145a181f29b072dc451d870d1fe6360a562cb9116e228ec66e8ac516420e8c54a8c911ea22a5c7e98ae120ba17dc6af8f6f0cba33846528ea11b2a2f3c1dd8a5b15fd269e7ba89a71c8a269c7bf8f751ef23db451d899d18c63ca466e8cd90abe07946ed8ac516420e8c6ae8a9519222a5c78f8ddd18ce3dac7ba899113261f6c0758ad51d3628743868f3915c63d846348a6d106240448038263072e11bc7fd8ca515c240845f74f6d9cca376432a8c269c8b3ebc32a8c26934f3dd47bc8f1f1bba2bec5fb8a9714fa29ec4d38faf184e39144d38f7915f63db47bd89a71f5e309c7ba842f1f662bec5818fad14761c347f98c631cda38345c88b711d4219746688a6d1efa322a7bdce6517a63832722ce451f5e3dd457d8b03152a10bc3888fb3198a32447bd8ae91a861f0c6ed81e50abe33646318e6d1c1a2dc45c88aef15c627ec4ef8173174e3df46458a6d19ce3dd42178fb31ef6350c6ed81e50abe33645b88a3b0ad23a8436381671581339e6738bd517e22f7c668894d1c6e2c7c5604e459cca327c7068c631e52319c7d88e1b1ed633143e18315093a3ecc5c88a3b16e235747228d5d1476318c4cb8f99154e29d47688cd10cba3a842b48cb9180631a2722cca313f6277c7228eb91d4215a41dd8adf1a0a00344a68c99163e2e9c76a85f719423dc45ea8bf09d7b2e447bc8afb12123af2722cd5d18c6265c7cc8a6d18d207dc16e82109d7319743358b9118c62a5c78f8ddd1e52319c7b587c31f62357c5ef8bf117aa3ae463489091cdd2bbe51d8f75085e3ecc7d78b03154e29d47688cd10cba3a842b48f7d1972322a5e9c70d14762dc461788310eaa2f4c5778e449edb3de457d8f6d0eca3fa47d68c629edb39947fe8e0c934f3dd47bc8afb17ee2a5c5488a95151633747a88c9115062ba46ae87c3134e3db44d38a9519ba3de457d8bf71e422b8c4fd81731cf6) (ReplayFast.packedGroup 6 0x7946ed8bfb20b22c0c61189a705e6301c6518a6517d22c841d18a91151638e48198b031846269c1798a391946299461389510c32257a819cca51b8a333c62c4dbf95f639b47068d7b18462c0c4d382f31472328c5328a97152a32445418ee317d20d2459083a31b7e342c0f28ddb1c7240cc237839715c232948048ce89b7f0bcc6328ca297f741646038fb118c635ec7d98ba717f5308e5288b0320b2301c4fd8ca314ca2a5c54a8c9115062fa453f8a7b1472176c1798c231b7e2fbc33089511a4e31847108c1b0aa201645b18b03152a2a5c6488ccb08de40b25b1cae120122d8c6fe8bcf1f693c3651c8f0c960741646038afb1dc62c0c52289a720b2301c54b8a9519222a0c6998ddb1a86321c74d8fdf090a160c6998ddb1a86321c52289a714ee328c5328be90f862c841d18a7d14fe38e461e8bd71a6a336c04b8c171ddd2c0e0f2855f19b2318c5ff8e9b174e3dd457d8cd918c628ac4d28a45134e41646038a97152a32445418be911fa328c5818c5b17f63ecc4ee8db51af639fc7608b4b1f4d3aae53b8ca311462dd46d38ed7089e3aac56f4bfb948a269c53b8b9b194629945bb8b8f17f600346078d2719762b1c6de8e71108e1af47234bfb99462e3c52289a7173629945fd8fee97ff29144d38b9b1946299460c8ee7172a1dd45b88d0b201a2b147f78bff1a5d34d62c18be90f8630f44fd8a911516333c0288c591a6a2da47f44e39948a269c53b8ca314fa29ec5ea86191c7141666518a65152e2a546488a8317d21f0c5bb8b21074629fc4e98ca920b22e6c5228a77134e373c52289a714ee32a46518a6514fe29ec1798bf904c6302c30c895e9b9f3a6c7ef8dcf03ca376c7c18cdb0d0a17746988d6f090a2fbc4e583bb183a0c7c7c54dcf948a269c57d8ee31946157c66c8c6318323b9c7d58d0a9833306457d505999463ec463190591f66373c6bd877514722a5c54a8c91150636d45328ad1149638fa568cb71090a2b442828cf2a0b341646518b8f14ca05ac697800d1a4e294430c8ff2a0b3269c7fbcca3171e28dc53286191fee0d9c28290591a5d402e5ab8e7e994f242475c4a77948a28dc4d34c03966a300a814ce9b20523faa591ca37194629bc5ca877516463b52819cca314de40ca71cc95f194330046504f838c623e0a7cbcecf19b2321c7cb4ca3994629144d34f6182e62fc2528ca45134d373e52289a6994712146518dcf14a23d8451c8e391946373c5288ba714ee257c0088ca712a2306c53e8a7b2016343c65085f7104a2f544b489d516a63dd454b8a9114fe29ec55388191ffe318c7948fb118ce35147b58671028a0a147b48f99132e3fec5888cd71f7208427ffca97152a3b9c6628f1f1ff62fa46488bef15c2007c7b44f619af63d846314d7b95f639b46bd8e0c9c7329a471c4dcf99ba328c54a8dcf15c63ffc57d8d5d1af639b47068bbb18722f4c74d4fff99ba3d4454b8a9519222a0c6da89dd17d21f0c47e814515222a2c5a98e7f1ffe35046298aff13f233c45f888cd180e333c0e18c5916d237f27ffca9115163ffa629c9dd17d223f46da8e7f0f862fac6298a27197e301a6e7ca9519ba32445f48f51174e2a5c6e790291eae3a6c5708a39199a254460d8c091a7a2b348264dcf974e373c1b88d569b9f373c53b8a971ea22a5466e8c9115062fa46518ba715c23d6c51c8ccd12a2306c6048d3d179e343c5e689ff13aa2d4c1a488fd02fa39fc5118d2893ff2fac4ff8afe92ff25fc4bd8df69aaf29dc5538d569b9f29dc6518bbb174e2bec6ae8c391cda35ec74d8e0d1b7600446538a1e9947328c5d38dcf174e2df26e7cfb314ee28dc4af8951037a306c6398a37152a33746488be91ea229dc5ec8a971a7a2a9c6048ffb0e1a2b7c5f78e9b04e22c6c7628dce9eaf2a0c38e86a91ead32364fe8c8c96fb29dc5638c0f16fa3332563c1bd146e257a5becc7314f229dc54b8a9512a23b446688e7516fa12c45638a37154a2bbc0bb8e06994729a471c4dbb946e257a71ccba714fa2a4453d8a8b14723dfc6878011194e38e465084731b7530e65818c8b1aba2b54773cf751dce2bea4ffcb6313fe007c6fe4f5b95222a2c1658f2e95cb292c4f48ae51e0e333c5468f5b18712ec65258ae518722bdc5d88ae89633292c61c4d4596323512816ca4b205932065258995053e32024b4ca4b12d13c5652585ff19023c5472f4b0d94962c32649cca319253ad675a8c929adb35b47074dd59ada3752732ccff1cc935766ae8c68958f292c5634deb949637aa6f6ca4b1bd9382e5258e0a9c03292c5724c6798ce324a643ca4b190d2c865258b209dcf0a7c5155015a02a057c0408ee6983330647004cbf93f633c27cfca0b141e3b3260ccf7515f603ac5154d7b9eea2bec4c5c7db14552d164c4898b168932c657d8f7502ae03ac56a8cb094a3357457d8bf71606322c6348a511af53d8667f8a4515f63eb47cc89971cca3d847064dc5929e3712801ce6118b93e064fc8f809e5b090473b4c8d96ca0b2c1ac8e9e969b27345a64e7b8e66163c6914fe98be63bb275ccb951cdd3ee6597800f16ce1f947dc4cb98b160e746784ef593ee2d9477a4ce7972618846684aef954a373a6a6cbf31a993df65fb8a5b18b639aa61ccae5192215b25f1cbe31cd6293c5268bf712ce30e44b14f7b932639ac5fb8de0a043)) (q (ReplayFast.packedGroup 6 0x3aee7068f2e967726446584c7f98fe157a633c6531646319a772cee514a52c565068a5116193cc67988a5294233c7c63e4a0d8ca628345088b15156e2af477f4a518ca6333c7008b15156e2af468b4b019926399458a8e0099ef2ba467b8b1e94133a0478f844114122c0447e8a51074631dc63e855f19b2318c6fc4b01944e14642208b5f160234e459d8ebb133a3c7c3e18a11180e3ec460389c50fbe35bc6498df918c633647f5855e9f633ec44fd8cf11bee25fc5ea8ead1be225844b28bad00b637e46f18c631aba32ac5c48b169f63324c7f88fb10abe33646318df89d773c7c59d8a091422301c5748f7514a2324c1d189fb18ee31f42af8cd918c6267475d899b1be637c42b589b51ade1f7c7174a9599263fc47324cb194563cba7f5cfb11fe3283c5048ab915262fba7d8cf1f1422399470083a318ee31f26fcca2b1e5d3a7674e8df89af73c7c7854a9794d6372250dcb3f143639fa75dc9911d752bee6ad8ae9150a32427bacf1f15d23ad46ad8b19074631dc7618bf29ab72ba45918b1f15722afc67b4ebb9456259a591ca5313d22a1c78cc9831e32324258fcc6715262a3c64849e793c2279c2504d1795ca328e5068a111dfd3686402828d1b413bf64f189e11af133166628a8d151e398477e89e915c23b3c58c4e6194a62a3c5468a8518b22c3458a898295bb353477b82dd03ee2b72803c99d200d31be533824118dd3ef653583191f7937565878dd49baf2c3c6eb4de19332378259bca41166d2b8e6628ae31cc132466628c911cc13996571856c930732442b64f0d94d23c32821ca6b208541864c190609f5f29cc7d74f7f94723dfa56cc9d315b13dce5388f729fcb1fac7f24f0994ca3c22776c9f91dd93c0e4e78f02a02b40543294fef94da3fba7ebca671fad412e354904a976b2ed473289669a9f2fcc6a74f2f97e63782625c71d11d214746e68c4b1a453dbe7008f6f16192a265298a89151e3cba543ca53150e2a347974f079c0215b47838ccf17de2a346484a51897e3ad46594cc599d6294e78f8a529e3b2d5c0be8d589ccb38344c88a451cc92e265328b891e393c7e5228f1f198a294451c8ca31a2e2e543ba8ccd1a2219840088e1d163e093c5b88b231d76356a68bcd171e3e3dd457d8a971af6318c7d88ff11fd53ec67d88cb1053e39947064a979a2e3c7c54b8a9515aa3ecc6318f5119ba30648148c909a2f3c7c6518a5114de345c7688fee9e3f3c7c57d8a97152a2b8c6498f2919ba2c546318c871dc6350c6ed81e5143e2ffc54a8f1f15c633747738fb319262a5c7758cc514a228e46518a6f1522351450e8fef001a349c30c895e9dcf3ca46318a951e3e2b8c6628a511472328c5378a911af63b9c7fc8d44943f2a5c78f8c93162a2a545718cdd190e350c6ed81e515f63b8c7948c6314a2328c5488a1f152a3c7c5718eeb192633146518a5114de2a5c5488a7f14f62fe46038f2918c62a5478f8ae319ba269a5fccd45143a3fbc5fc8e3d0019287e6858d7b1dce1dd450f8d44998b294478f8ca3152a0bcc3048ae31e5233746628c631dce30647d98b71145e15a47d58c069f632a446a28e9b1f613ca67948f1f152e2a545718c9319ba386a78fcba719463c7c5328b031ea2301c7948c6314fe29ec52889a71bba0bcc5fc8c0d1b753c7e5288b031e52318c7a88ca31e3e29dc5814f1f9e3e306477387751f662dc4517900d1b6529de6518a6f1e52318c7a880d314ee31947d98ff91af5287e6518a6501a6287c6008dba934f29144d38ca318323b9c7d58fb29607328c52289a714de29dc5818cdd14fa2a4453d8f791a8a2a046518a45134e29bc53b8a7d14fe2f142c185dd20be3f72540ca8117aa121430c8ca11efd2a065818cdd150225a45488f791a8a29144d38a9718ce328c7b58b0319ba2a447bc8d45148a269c65187c31d460eec52b8adf2022328c52289a714de32c45c78d051fee328c52289a714de18645624ff79fee301a808d0110eea400c80689fb1f6627743918bf09d470d243e18b0319ba2a044b48a911ef235146518a45134e29bc53b8a9718ce2bec7518b8f145e2bcc5b88c1918c63eb47328e0d19e62aac74c8bdf0ae633a47cb4cf395be34140068e3d19e6272c530884718c9298653f8a7b180e29844e9863118aa1a147ee4cf3948a269c53b8a7f14f612143a54ea3994629144d38a6f14ee2ddc7ba8afb19623ecc4ee829f0e4639945f88e0d139627ec5b887751d46301c18f8cf29ed712fc7b58c6318323b9c5b887751f6628bc5e783bb15be2f9c806836b13f22dac70888a7200729144d38cdd19462a4460389d31f563ecc3918bf113ee400a808ca4515f630647068c631f5a399274cd0111d3128be6518b8f148a269c5378a7717362ddc5178e951d263b5c6078adf1fde34bc564824120012a065488b031ef2351453b8cdd152e319c5408a7b11462dd47558da71f66113c773872318d636a46318bcd16922e8c7b58f9706922d5c6d54f79974e3de452289a705e61c346518a6f14ee2c0c66e8a9718ce2a4453f8a7b12be254400881bd1836309c7508c1f181e2fe47fd896916fe39bc56f8bd51a0a3ecc6bd8c631ed637147308c5c9ef31c346518a45134e29bc53b8b711ef12c0e6518a65160636fc5228a770e1a2dc44d38f799d421dd44a88f789b7f36fc6318cd90abe) (ReplayFast.packedGroup 6 0x2e8c5e58f391bb632945978f11007631ec5098c6319622ebc726882f16562cf457d85b111fa280c50289d912f232145e8842700e234846ee8cdb19ca24ac62b8d9c9b372b8c003896513d23dbc1d18ba317963ce46ed8ca5165e3c4401d8c7b1426318c6588baf1c9a20bc5958afb0b62280c5028979190a2f4421380711bba336c348877d1b39380e5c48fb0950b259459e89e914262bec0a28bd5150a3ab45718fb113b22c425d1c96516622cac0038c6d17962e342748ba31c0600ec6cd4e03980a380c6cf8a43175b12446d14bcb92ca2f2c5988f0b1476228c6174ac18e663cc25e5c9e91ede0e8c5e54b2b92ca27a47b783a316562f2c4f482e31cce01345958bcd12ca26245098c631cda37647b783a315f616c45018a05158231ec6528b2f175a37e2560cddb198e3b8c5604bcb97962cb46528ddb1e712f2e5098c6317692cae09a89651312284c6318fef165632c45e58f38969f27bc4f48a87055608dc6f549659a1a25947f78b4f19562ccc5858ef7171a27b46728c5719c23cb25a7ccab16662c2c4f48f6f074631dc63e855f1426318c57d860d140e280c62d8a5b18822e4c62b8b4f196213846a38d85174e23845dc8bb31f6240ac5368a9c9a1b39ac5fb8f2e9fdf284c6318e6d1b2738347974f2d94ce3cb2670cb8d129a338463c8d92961727a457d8b5f16aa3af2672c9e91ede0e8c63b8f7d1e5d3bde6558ef71bb627a47b783a315f60a145028a01179a14fc652896f19c932ae5098c63167625947368dd913d23dbc1d18c77176a32c44c98dd7161a316c65587db14b6284c5858c571fde3c2c0064b0b903a3ec2655ca1318c62cec7368dd91962264c6eb8b0d18b627a47b783a318ee31f42af8965176a32ac6208b0b1bba34345aa8b5914b63ec462b8a6d1d5a2e345d38e6f08de37c2686c9ef1426318c59d8e6d1bb232c44c98dd7161a316c4f48f6f074631dc63e855f12ca2ed46558c41171a2c2c6ee8afb04362a1c6868bcd103a3ec47568960995706544f48afb0c1a281c5018b4f12ef25dc6c24b0b9426318c6fc89e91ede0e8c77b8ddb12ca284c6318bb5161603cc6528cab161a37445c98b971595374662d8ba313da27a47b783a318ee31f42af8afb0c1a281c5018dd113da315c6c08f0b0cd137465658a5b1ba231045d3828f14ba2e22585ccab12ca284c6318bb5167639b46ec89e91ede0e8c63b8c7d0abe2bec10d8cb1132603ac6eb8d0d161a2d1c5aa8b59169e316c64589ed174e296c6208b0b18ae39bc6f8ccbb189e37c2655c9651426318c5da8b3b1dee37e45e5cbcd1bb6284c6318e6d1bb227a47b78afb0b62280c50289931bae06543118979179631ea4b2c5f712c92eb64c984271bae0d54644496596e2291c5248b991c0a059c5d38d8a9be319a46c94acb942627a47b783a318ee316c6458acb14b527b6321858f1e612b2e4d989e915f62d7c5a98ebc95bb2b740fb82dd161d357e4f48afb0c1a281c50189a31abd26b64f48afb0c1a281c50189ad1352351a6c9c9ef13d22a1c6c08d23173e04246f64a5d93de27a4543866b1976313c33483ff1b02369452e8d93153e382c7988acb13d925864b0866b197637c43348b9f1742382c79882ab1cf525867568b889be327bc4f48a870cd632ec3348d8114ba08dc7054ead90e224ec7984ef7945a30ec6638ee31dee258a62bc9ef18ce283c50585c90ae63bfa542c4c707c23cc2571c9e9150e2b8c7328a8518b1272e4e58aa71bee27746494a8f9d6a23f46a84e07999e380251aca351462381a73ac4b114ce39d2803c70d1476401a549ca93151e356e7b78f1f94a23242586ce6b17ee3cba57bce0119662bdc5f54b158b1e190c58a8f31163e324455c8abf1a2e328c5864e3599b23ad40a28c5b19162d346204ff5969607547fa4d8d88823a1254eccbb001a39da57ac06915e92a5e03f8d72989323dc6248c99152e2a746c64dcd966a27ec4e98bf11b9a0d8c3d58e349b9b274c4fd82c719e129766c08acf1b49372e6e58a5d1b99294e726882e9b3f380c6028d9e9973274c65c5021a042294a5a1cf1f16853b0e78f8ec29e733c7c79c4e679cce294a7becf1f1ef9296e78f8a5a94333c7c50c4d839e3e360a788cf1f1e213c2e78f8f0a9c773c7c71d4bf59e3e2fd272fce5f14a531f678f8c7c9bcf3c7c6f34e499e3e392254ccf1f1531378e78f8de298b331645294b6f9e3e2dba702cf1f1c09331e78f8cc6966f2cdc70449c58fca35ca520ca3d148238227bacc4f1bd139a60a09042948b29145c88b711fae39a275acf1f1d6a0e8c63b8c7d0abe33647ba8fb1138a19ac5248a471c092bd65548af513d93dd678f8eb5074631dc63e855f19b2318c59d8ba71eea3c7c75a83a318ee31f42af8cd918c639b46ec8a49148e258c71d8eb10022356a71ace3518ad356e5348f7e9eeb3c7c75a83a318ee31f42af8cd918c639b46ec8f7505ba07dc6eb4ae992de375a4e2c9c514ca2ba44328ba718892ba65748d5b1921388e78f8e229fd72fdc79749c59ab62ba40bf8c9098ff3ac44b14ec9853e3b22711ca49148e388a75acd5b1d6929361658a88949f3c7c5278a4d17e93c665478a9315c53dbe7b78a53150e283478c4afb94a62a1c5748afb13063162509cf1f142627a466c8f6f18fd3ad65748eb516313ec66458e6b17ee3cba5dace6d1769)))) (q (q (q (ReplayFast.packedGroup 6 0x2c7a5f7c9e917dd2f9e5f38b1e950727a45414ecd9d9a2c7a570c9e915c13a5e5cf8aab08563a5a5c3cb871e5927165b389c49d131ef41b780b11d163db47444ecf963e3b3c6628ccf1c013d7e5bb8a6d1bc934462428d1093df27a47834b1f93d2194c58f4cf799ee27a64f48f0b001927a678589e913de3d7c6688b7f1646319c5719015150e28ec73a8c2f077637aa668cb2313de3d7c6338ae3202a29d46684c67974e319c5868a371ebe29cc5e58ddd01a6257a633cb0d146e2f2c6ee8c671ebe29cc4f789e9150e25440de8c0f19a22dfc750829b1cea382a633cf5f13de319c5078a0b0786129477f4b0d94922c345238a1318c639b46ec8c7e979727bc6338bcb1ee22a5c7f78bcb13de319c7b889c314263ec47bd8f310eea3d7c5e589ef18ce3dc47cf89e91ede0e8c63b8c7d0abe2bec1a48a03140230cc6638b911ae62d445fe8c409ef7316c7bd8be29e632f2c4f78c671ee2270c5868f5f1f3e27a47b783a318ee31f42af8a1315f60d245018a011a9a2fdc7718e6b198e316c6458b911ae62d44620890917f92e467af8a6d1bb62e444f78c6717963e7c4f48f6f07461f947988ca4938727bc6338bcb1f3e27a457d8349140628045ad80a51b0d2a5e4f78c6717963e7c4f48afb0692280c5008b5d152d2c364f78c6714262c3462d89e91ede0e8c63b8c7d0abe2f2c7cf89c316a231047998ded1f61270e7af8a1313d23dbc1d18c7718fa157c7998fb118c62cec4e18b89161a316c5d3897717fa31026f6cf5f1bda24245fe4f339426318c59d89c303ee2e22798cf3112123ccc65349c39ebe27bc6338bcb1f3e27a47b783a318ee31f42af8a1313862d6c5a88fb1174e3fac62d8bfd188130ee4518c2e945b28b461d8a191c6d270e4e18bc5164627bc7af8baf15c6405453a8a1305ba3ec47988dcb175e2b8c4b38f5f14ea37b45c88c4f174e39ba6e5c2d91b95270e5098c631962270c4d489a313022ccc4f48afb0d2a359c4de896d1d792ebe5098c631962270c4d489a3175e26046f68f5f13d22bec34a89df1ace2e9c16e86351f6237745368f310eaa3ae465e8d529387284c6318cb11fd626045998ded1ebe27a457d8ba705ba25b47d88ebd14da3cc44e189bd1d720d1c65d8c4f18c2003416c896515c6281c31a8f211bb9281e0068f5f14da37b45c889ef13d22bec3e18a87140e2f7c6b78bd71c4e1c446828ddd094a37aa713cf5f14da316c4f48f6f074631dc63e855f15f61a546b38e27175226b46208c43049e22b2503cc5b1ebe37b45c889e91ede0e8c63b8c7d0abe2bec3068a07140639dc5dc8d47188525967af8b2313de40540a08dca9bdb3fbc5098c63167619e43a78b889e433d7c5c889ef13d22a1c5338f2119a212946f64f5f93d23dbc1d18c771ebe3df47974f3182fe008c7984f5f93de319c5e58f9f1426318c4f48afb11fa2d5c7978f5f1e5e2fdc73589ef18ce25945078a0b14263ab46ee898b13aa322c4b3876519ca372c68a8fd093173cbc5fb8e6b13de319c5e58f9f16ae262c4b38aa3159626244b68b88931725947978ead1bba27bc6338bcb1f3e2d5c5098c631cda27a457d88fd13163cbc4f489ef18ce2f2c7cf8b5712ca2bec1a48a0314022cac4b28f2f1d5a37744f78c6717963e7c5ab89e915f623f43aa88f718ae25d45988ee3198e376c5fb8e6b18b627bc6338bcb1f3e2d5c4f48f6f074631dc63e855f1426318c57d85b111fa280c5028a2b134a34846af89a317be092c6448c411b9631ec5c5803b1e960b624bace8317be372c4ba85349657361c5ef8ead1bba33943b28dca931738344ba853513163a0c5ef88f71b953d7e57180f713ba2694515498b9426318c4c54ce592ea14d262bcf2f17ee39ac4b28acb194e25d43354ead9dc6331c6ed8bf71cd627bc6338bcb1f3e2d5c5098c631cda27a47b783a315f60d2447e8a03140210ec6c38d7317aa2f3403f87e51c1a329475689d51916329c4848141051e2a12756c9a514552a1662783ff1b212a8e50989e915f605145ea89671622322a6e5cd651b962a8c2008f3092cf09641928f3092cb25944b3896513de319c5e58f9f16ae27245098c6313d22bec47e8a2b134a03dc5358ae292cf259c53289ef18ce2f2c7cf8b57139227a45098afb028a2a144f78c6717963e7c5ab8b5f13d22bec599896d1d792a165c48fb1162202945358ae292cb27a47b783a318ee296c62d8fea934b26947414bcb979625b44b24feb9cd63faa5e5c965167a26245c48bcb13d23dbc1d18c7718fa157c5868c5b12ee31024baca47149238124bbc9e915f618345038a0312ea25da5c4ca1318c639b46ec89e91ede0e8c63b8d4e979725944c48a1318c639b46ec89e91ede0e8c63b8bcb150a2e225e5cbcb1426318c4b28cb113d23dbc1d18b0d18ee31f42af8ead1f622cf457d88fd17be315c67289d5134a3d7a5e5cbcb16562e346c08d2317422b025c4c96d1a9f375c7618d4e934b269473f4ead96562e344b28b3d13de284c63189e915f623f45438ead171219ac65d8df1169e2f7c62b8e671962339414f8e8313ba3ce45714b899d5a2e2279cc6a90e3a382a6ccca49174734dc4b14bcb97962cac5c689651662001c6368ba3174e36625d1c965174619a465d800713d23dbc1d18a131e72376c6528b2f1e222a147018d9b000e25944f48f6f0746) (ReplayFast.packedGroup 6 0x1aa438e8dea9b7b343466c8c8a9dc70d2475a4cf78f863ad255ec8911d6938362d88eb497eb0a1475a4ab7882e3ad24edc8fd1d692a4e0a28eb49a9f1a5475a4bf78fee289c7464e6b9a2e3dba557caaf1cd62fdc7974aaf955e353c54983a318ee31f42af8cd91916276c55b8a6d174e29245238bf50cc23dfa4edca93074631dc63e855f19b2318c7368dd913b628c2557caaf15260e8c63b8c7d0abe33646318e6d1c1a3cba55bcba713b62abc54983a318ee31f42af8cd918c639b455b8abd19ee23f47718c071b7a273c5928c7f160e38347ac8d091a9a2d5c4d28c9f149e19847864b25964a3b8e63f8a93074631dc63e8ee31a1634246638ddb156e2af47ac8aaf0abe33646318e6d155a3cbc7068be7194a0a3c78588a316ea36825f3cb5715260e8c63b8c7d0abe33646318ab7157a33dc47e8f6917ce32c45f587db1b1931fe5578a93074631dc63e855f19b2318c7368c7f1f62364c6a7c8e1103a353a63fcc7f174e291c5378b970fda2eac7378a331c0a19aa722ce451b212c9654983a318ee31f42af8cd918c62adc55e8cf711fa301c6a88cb09bcb29ac5bb850f0c32379462286bd164931fe4ed8a93074631dc63e855f19b2318c7368dd9148e292463f49db955e276c54983a318ee31f42af8cd918c62ed24edc74f0cf2353e54983a318ee353a7fac9db1fe92abe5578e6b17ee3cba4efc9df13f63d82557cabd156e2abc78c8d7b1eb2406c54983a318ee31f42af8cd91e0e32346458c5b1866331c4848b95156e2af46038ddb19ee2a246e28ca516e620945d6844f18da3b5280dc80b151132365578f19156e2af46bd8f591e0e301c62d8c33198e33dc0a289d916b602945888c8d151135ee7838c07155e3c644fd8a93074631dc62d8c33198e376c63e855f19b22adc55e8cf70f862e642fb8d7b15260e8c63b8c5b0bee2e645578f19157a2adc80d8fd914b640845338ce69af735ec5328cc89af7322c4ec8d7b20422bf45f8894915123bc465284fb174e347a6bdc9d913f62adc55e8cf70f86160c57e8bf0955f2adc55e8aaf155a35ec54983a318ee316c6198cc71bb63c1c6038c7d0abe336465d8c8b1a2232944128b73155a2ac41478da31e1620126bdcf59173217dc1b88da51af619a265dcbdd14d624245ca850f1cde313c16c8f7319760d1c70e875514a93876170800d0f06387455e8ab7148a371a688cd1105962a22688cab7157a33dc6e28a889e0f2a4c1d18c7718b631f42af8abd156e2ab47838b77172a24246888cf9188229c46648f5919f6296c53c8ab31e32143c737866b16e22cda783ca93074631dc62d8c7d0abe336455e8ab7155e2ab46458ba71e0e2a4c1d18c7718fa157c5db8f651766310c2828b3b146e3eba59dca93074631dc63e855f19b2318c59d8e6d1bb22b747618a4717c236625d9cf6515260e8c63b8a5b155e2adc55e89cd176633dc0a28b531a8229347ac85f7155a2e2c5ea8da51e1619a2783ce3517aa29347ac8b990bee36946bd866895672d445598f0713ee2a22783cf0713a62adc55e8cf706921f0c5448b3510162d9477a8cf117e236ac65c82c717d62f9c5b08f811bee26844b88e8895673c1c4e98a93074631dc63e855f19b2318c7368dd9156e2af467b87c313f62a244058bf102e628c267dcab7157a33dc47e8d091e0529c654983a318ee2adc55e8cf711fa29b45388a5b1e32406c7814cf994ca242467c824f068e33ec3358b9515662abc6d78a3f1492381267cc24f1609344654983a318ee24245ca8c7d0abe2adc55e8cf711fa29bc6648d11156e2af454983a318ee30cc6638a6f19923d644848b9516ee376c63e855f19ee0d2467c8a7915662ab40b38b711c1133e667c901f194a1d5448c902118f6377c4e28cc31881407e4848b951da9344652d8d091e06310451c824f1a2127165a886d3138933264848b95155e2ab42fb87ed1b4a33247374afd88aa2a225f0c2dd03ee2f8256ecadd1a993d964e68a93074631dc55b8abd19ee23f40a28f6517162edc54983a318ee31f42af8ab3155e2ab42fb8afd1e1619a257ecafd1b4a2f7c5ea901f14b6310c5338be519f60cf46974f659eb22d6c54482cb1a823d945c58bb715260e8c63b8c7d0abe2acc5578c4314ce2f9467d833d1a5d3d960508a5b1a12402a646cb6505962a4c1d18ddb156e2af467b8aad156237146468e17194a3c445de8b73104a3d9280fc9cd156e2af467b88fd028a2d4c73f80a11a81330e5328b9515662abc127824117ca33ec19e8d2ea0372af455b879120353c1e55e8ab70b1619047834e9394763a4a5d6caad15622eb46614ddf957a2adc6ef4ee39dc63cba7d8ca93074631dc63e855f19b23ec268fcb731a3e330a6a7cc7d0abe33646318e6d1bb22cec6a74dbd95260e8c63b8f7d1e5d28c65238eb11492258a693cd27147a362a693cd2716de28c45198dbc99cf2abc5568ce70c42407c4a6501b83963c1a684cab7157a3d6480d8d089bbf21b449b8f0693cf2ae455f8f0797d62f9a78eceb511fa2a0c5708f1d17d533ae63e855e956b2ad455e8bee99470f847724d65954e18246b24a5394a6348a58fcca3163d345e68b8b1e93d327a46758f07082e279a675cabd0bfe33ac25f8ddf196534266848b1e9d9727a47654f6793d23d9a7accf59163d41764f4905c943b27a450e4fd99fb2)) (q (ReplayFast.packedGroup 6 0x39b46ec8ab915262c045ba8bdf13be380438a89491f0230f44f3805114622bac51c80970c322d0a4bdcef51edd2af65f889491dea3dba805c9fb13ba402c55e8cf10386289c7c089e69fcb2ae45498b0113a62dd45ef8bbf17e232e47b7863513ce3e047f28753016225ec7fa498d93ee3dba627cc4f1319373655c8a9316022dd45ef89fb19723dbc4f38b6516c237347c04aaf955e338c4fc8ab49e372ae45498b011d9e3c6c78a8b39163e3acc6318ad516ea338c4fb8f6e9bc3252477a8f6e96732ae45498b01163e2ce44ee8ec71bc12ce655c8a9316022dd45ef8c0713f62fc44a48ef51edd3c6e55c8a9316023b3c5ba8bdf1e363b3c59c8bdf15722a4c5808b7516ce32745068c77194e2d3455c8a931602274c59c8bdf16ea283463b8f6f19222d944fb8dab1b0e2fc4678863d099a2f6c2ee8bd704aa320c7418aeb0c6e41842938ad51fae28ac0068d5d1ab6392a5a6cb171e062a6c5a68bcd0c7a320c5158d5d051e2d5c6ad8ab915262c044e98b7517be2fc46488bc508a637f46568d88994f318c7594f1b980e2d744ec8f1b13c22f7c4f18ab915262c0460385831af201fc5ba8b5d139231dc31e8c83179a356c5068ab91922114c6538f169e3735745154b5795722a4c58089f71edd2d764fd858317e12ce663b8b390c7a320c5a88b5d16ae2ae478f8eb31e2e3c6c631863700760f546378ad496732d745ab8b3917be2ae45498b0116ea2d9c4f08995131e278c5df8efd1aee160c31a838d024a39747b78ef512e23a2a4bdc9f71dea2ce44e98bf119e2160c163897112f6384a5b3c9e113ca2d9c3f28d75167a36aa830c2cb1a812a4e55c8f1f1cd2388c16c4abd93f6277407b8bf09ce339b475d4993932637e2671c9d316ae03dc73f817b19e135663c88d5896db072c4fc8cf0965f2cbc0dc8b6d19c52a6e6d58b651edd39be7378a9b1ce133ae6758e6c94c731f42af8cd918c639b26feca67171e21948094ceb99d6318a653c909194e32b46ca4a85950a39ba62dcc5b1a1933ae6758cd8a09713148254e938e1a3a4a4fec9fd16d217cc6fe4aa996e22e642fb8d8a96df2d945b74b7996f22aa45314b1995722c625f7cc7f1cbe37dc7324b1b9cca324c72f8ae116362fba5d1ca49148e2e8a75bceb71d662c446ae4b1f894a0f0c58f4ad993a62b645f8904b86d6279a583c5c90ae62c7a80acab9163240545838b009a2f157c66c8c6298971d94553877d1d6a312c6918d1709d210ac8254eb595720f8478f4f1d8eb23652764cab9132a2c647658ec899ef17cc7764b6f86b2385a6adcab902fe356a59bcb9d16ee2e5c5cf8b369cd31b147344b0f80b62c3c5b74b458cd211bc6914e9795723c7c74b851d1cd537de0e5879113cd3c0e56a8f03162d25c64fb8c0713a62ccc77a880b12e233c41638df695d32cd44e682cb16b62c444bf8e9f168a2ba27facb65101619046d549db93b63fd24efccf713bd2abe5578f1c934b276c4d24dcd99ee3732805c9db2015272e4e58eb4997333dc65c4f0393b63c0a580caaf16012d165a28eb49437276c50d4f819f023ad2504c9db14113bf655e8efc9d93276c7644c0398063ad24bfc97f1d693da67b48eb49c2f385c75a4dc59b8a3ad277acef51d692d0e5578b42a02b2abc80a4b4d95262d324e8c9db13a1353e6a790609ffb276c7fe4ecb955e3b2a709ce131d692b6667b8ad8a0bb2abc82e4a1d955e28727f2cfe51d692c6e58d8eb497df2abc5f74e9f9d3e3ad2776ceed1d6932966528dda9ab3276c6ac4d3993b634e2705caaf1c15379e5578de69c932abc7244cdb99b6376a541caaf15052ade55b8ed899d33b8c6744dfd9bfa3ad26fbcdf71d692b865578ae09a832a4c6a04e0d9c1a3222588ca93162130a64ed8c289d0b276c7424e8393b63a0a740c9db1d0136ae7718daa9cff276c73f4e7d93b639f2694cee31a51361e7718d8699c72fd46714d79957a35e26bbcabd1aed35d65fa8d749adf33dc6b74bf199ee2fc26b0cabd1ac130f667b8c3c99e333dc6784b4192d63dba572ca93180e274c57289f71edd2b9657281cb13de3adc7598d5d13ea2d4c5884ae595ca2d047b74ae59d6a2abc4ed8c071e0634344e98ab91aba36f46458eb30abe2c5c58c8ae513de31f47b389db0c56301c4e98bcf1bf226946a88b57176a3b3c17182ab0212294c5eb868515d61e1c40a8d189ecf3e046fe8f671d9e286c64e82ab021205ec33f84fb14a733dc6b78cf1178a2f545298d96939f33dc4ed8eb5180e273c5af8b3519e205ec1638e7f1bee2cfc4b88e9e945728ac6f04f1f9e3e3dba72accf713a60e743c88cf092f725ec72a8e8a92f725ec4828db896832a4c67b89d908aa2d4c5888d41180e25ac12a8eb719e2072c4f749f588aa3dba618c4fb186125ae75a89f7180e274c599845512de3a7c4b58b3f168227d254ccaaf0b1e190c54c4ddb9bb628b263fcaaf1d961c8c6494ef99d6a2d7c4ee8ef893cf2abc4f38c7f130539967328abf152927d675a8a9313ea27c47e94c3793b630da54acaaf19262a545f58a82945726545154ab995722afc73549e9955e3ad44fe8bdf1a2e2afc1558b011e2a160c4f48b69205d2c1e75a8e071dea39825bac80b1edd2b965728f6e987728ec5ba8c3a98ff2a0c6f5cab517d537265578a8d08022a9c6f58dc8964b29245238e049bd7) (ReplayFast.packedGroup 6 0x3ace62d8d0d19ee32a482e8ad519162d7460389cd1ede2ae478f8cdf1b062fcc6318a5b1e223c54759853f193a2f345e789e10ea638044f789e715563a9429a8e69160227d44fb904b073a33c2759cd0d16ba301c7b78ca920ba2b546318e6d1bb2337c6c18bf319ee322c7888f1515723acc55c8f1f162a39a440d8c791a462a7c5d38d949d672c044fa89f712d6375c7598ba71c022cfc5e28ad8979b39b46ec8bcd0bee2cbc5da881d1bad2d7655c8ca920ba2b547888f1516ba2a4c5804b5d9a1a33dc64589d913ea318c5ae904b1d66380282ed05d17262c9432e900e9e2334346548cf71e22322c56a8a671a1a32a467b8f1119162b5482e846f1062401a788cba710623c442378ab91e3e3dbc583896f18962c044fa896b1c2e2d245928dd29e233dbc5838ba708de2ae458a883118962c0459f8f11161e001c74b8d2298972c545838ab91e3e11bc5538c4b18923a5a59fcb1513b227d44fb8b11167e2d1c74f8e6b177a3912654cab919522c0475a81411e3e410c71182d89b2b2ae478f8eb51b2a031c64c8a6b18e63722654ccf71952301c6ac89f51aba2eec78a8ec919612eee6ac8cf713ea35745dd8df7145638025ddcd0d160e33dc6ac89f5191633642af846f1ede27dc55c8f1f18fa35745ea8ca9180e2eec7898f03171a1ccc31b8e7b0cd2001c0d08c6d1c3e2bac3428d6f013639b46ec8991174629a46938e71151e32c2693c3051a4d356667b8ca91ab235745b68eb31c012db66548c0719ee37dc5b6839d1ede279c4fb89cf142e39545728f1496db34345dd8cf71e2637dc67889f71edd35666868c07177633dc7898b531a822d046ac82551d6e2db457b4ca9962a34344fd8bbb19ee3c4c5af8ca916662cd47b78d0d19ee27d46ae8b3317763c4c6fc8d0d19522ccc4fa8999163229444d9855f19ee35745ec846f1c02322c63e89fb13e62eec7898b4716962d547358b17176a13a40d086370e66301470f8c3115d632743fb8b971ade01444f34df9934a37e259accf117e21f7c4a487f71ede2cd46018e1712fe3a9c59f80c91cfe289c7464bd99a1a38045dd8cf71e262f6478a8f6f16d2279c5048c811bf1266667b89f51aba3aca599ccf71bee380459989f51aba3aca599cdf71c0233dc5998b531aba3aca599cd0d1366157c5ec8c7f1bee38045998ec318ee0e8c4cc8e0096671e4463e8ca913f62eec67b8f1316be3adc59989851df23a7475489b51ca6395c0f8816d17ee33dc75b895d1cf233dc75b8995131e27944f18f1518ee27cc5ee8bbf15720b7447080431cfa3c7c7b78e871b8a228403a8c5f1c1a320c785844716892fde6a08d5d145526ce6868ca9177633dc7898bf31b0633646318c8b1cda26cc4fa8b531bb22c446eb89851df23a9c0648bf71bee28ac7004bf793f633c45f88bf71cfd33de5328ab919ee356c78f8865174e311267bcb250cd52abe7678b75155d3dce5ef8f7318fd2da65b48cf69cab37dc4e98e5519e22b644f3817b14363bb42ca8e809c3f13744048e1e9cd72ae478f8d231b0214745cf8e6a972f072c7b449f39ede343482e8ab915262c045838f1513e62ae478f8f1b10e22e5c7848b250cd527ce7898ab915262c045ef89f316b92c1e78d8237055639aa82ecf1b20ba2c1c58c49f39a1a2ae478f8a9316023c6c5ea89f317ae26fc4e489e9173a15cc5558ac91e262ddc5cb8f090cd628d45208e0497af316c4f98ab915262c0422a8bd517be27f42c18f1f13f63c6c6b78bd7186e3bf458c8e0113de41744f38b9d1556296c66f805115d636f44048b77172e3c244328a650cd60d1c70f8a350e66381451e8b36986f2f7c55c8a93160227cc22a8bd513fa2f7c55c8a931602160c4fd8d6f17ae3c7c78d8efd1c02279c5138051186e30a45a38b4b1bf2318c6ae8cd9162e3c24432855f0e660d1c70f8c7d10122baa77ecab915262c042c18f1f1e362f7c4f189e11d663bf455b8d611aba2f340518987172e3c5c4848d8b12123c6c5cb8acd20ad362e735851d1e161e0c3348d8b15e6369250ecd8318fa157a6c1c99119b2318a4c8c9911bf12fce4c98cd918c53b0e7618bf29e373c6c6c18c5b1e362ae45498b011d9e2dd458c8e01143a316c7008f1b18fa157c66c8c631cda376455c8a9316023b3c5ba8bdf13f6277c8058a5b202a299c5de871512923e0461e8bf113ce27646de8a3114422e3c6ad84850c3234a45e68a84943b301c5578a5b143a3c544c68fe49e372ae45498b011d9e2dd45ef8f1b157a3c6c7008b1915722a4c5808ecf1b9a287478a8fe513ee3dba6e6cecf1e362c6455c8a9316022dd45578ad515722a4c580898d1a1a318c7368dd91c02373455c8a931602274c58c8a8316ea2f7c5f88cf119723dbc6678bd70d0a0b1c4f38beb166a2d9477a8aeb16c23e045678bb115d220244b889a119163a246ad8a6510ca3fd46f48b47189d2af660389fb157a2ae45498b01180e27ec7008b1918ee2dd45ef9015143a381c38a89491e2a39847c08c3d17e22d946e289e717ae014451289c913b232745108aeb1af2361c404807f0c7a2d1c5a88c831d7e2c5c1ea8c6f097a356c7ba901298df357431b8c6f007639c275fcd0d18c6322c73888651d7d2af655e8d0d15722a4c5808f1312f6219478f497b9a1a2ae45498b011e2627245ef8b751c02402c56a8c6312f6))) (q (q (ReplayFast.packedGroup 5 0x3df45cd8a69164a25445ca8e711a4a14d43358e3b146e31f42af8cd918c63b942428f731d0626dc4dd89bf13ba272c6f28c929a4b28dc1798ba712bd2e56592866b1e161e0c2c88b951a4a1dd41278edc94cb34345248a6512c6298c5088dd9151a3aea532ca49148e3df463e855f14ca2c94335896314c633646ec8c631d6232c44ed8c5b049e2e9c5824d1798fa345c6584a11948e284469b855f1e6e3762749cb711d252fbe5f78f7c96bf2d7c7becf7d14ce3c2c2c8800d0f062e9c5224a679efa299c59289511bc62e9c7bf4de39bc62e3c7378ec31ad939be5248a4712c62e3c73886db1d613b0e36d881d1d85378e5c78c7d0abe3cdc4708eba971f34347be8b8f164a19ac5328de3174e39ba6f1ca4714922c943358f0b001a38ec6f18e2314da29945c7901307b634ba7becf7d1e5d29b65cd8a3b14da2de47af8aa11bcd2e8e00f817d1bd737ac5414e8396aa2e8c7414d3993ba2a0c69c8c771d052e8e3ed8cb098ef072c6f54ceb98ee33aa531cc7714c5287650e8ba2942331dc5084f7d98ee3df2652cca919493b0e7618a1d1ba934de50e8d3698fb31dc63e4cdb9952336a6ebcec3143a375a62dcc4118b52a3650e8ec30e9e2a32686cc771a1a31f42af8cd919152a3633c8dd69dcb3b9472f8a8d130539c663b8c7d0abe39c466c8c62957f2a0c55f8ff117d536066c08d23173e2e84705851d1c91287663b8a1c9d873b0c63bcc7719530e8c6548ecf19ee2ae47348b0116ea274c78d8a2b1aba2d6c4ec8eb716de3dba78dcd0d13a632a47678ab91cd22c045ba8f1b19ee38044b889df13f637846458d5d19b22644736855f1bb228ec7858c7d1746121481d8c3b1ce233a464e49fb9a1a2ae47348b0119523b3c4e98b7512e227ec67b8f1317e2252477a8f6e9bc32ae47348b0113a627ec6548ecf16ea27646f08bf093a732a47678ab91cd22c045ba8cf7180e274c58c8a2b1aba2d6c5a08eb69633343455c8e691602301c4e98ca91d9e2dd478d8cf7163238045b08aaf12e233c44c989911cda37644ce8b251bae19746a08c8b1e3e2b547308b871dea27dc58b8cb917e22d4454d89e71d123e026a0cb5b03163502678ce0112e2301c4e98ca91d9e2dd467b8d5d1e3e2d6c6a08e6104aa27dc678497199523b3c320858b13cd2d866038ca91d9e2dd47008f1f1cc227dc65c89e716c219044b84f1f95723c7a734ce2305b22ae47348f1e9953316c6868ca920ba2b546318e6d1bb22c5466f8d8317e633dc6458a5b1e223c5455c8f1f1ede2d7460389cd1d662f7c5498b0113ea27dc4b58e3517e2375c5d387330c6e177440e8aeb176a202470f85f71e39) (ReplayFast.packedGroup 4 0x3df2772cee50f223df2772cee501ee3df2772cee503963df2772cee51d9a0bcc386846f1b2d2a3e5478c0719d6345c5a98bdf14222aa46a78cdb1d86299266dccdb1ce23ef47498bee951f345c5a98a8f1ffa27447388f0b14223a4c72f8df714923992675cd1716a62f7c6758d651bb239c45238d171ffa35947388ceb1bb2274450e8b531e162f7c51b8abf17462e645704a47980e3a4c5f78fbd19b629245238aa91a9d29265d38a48946f29a451b8ee5174e034c4af4a119422258a749ce3b1d252e8e5d18f7c9acb23845324df79bee3df2592cb251ac92d4e7be8b5313aa26924e8cb5313a23df26a7c9d51a9d3ff65328ffd1ef93ef65928fbc948f291c69b8962949329246664a8f951e3df2554c42f1ef93c2e3388f7c962329944ea8b531621257e524895e9b2f365c7858550964b2c9429a4a49964a254271dca47149238ea4b1ca4912c52e665cc8ba7155217dc3c181670626393454c8d8093ab29944ea8f7c96a729945a98f7c94cb29946868f7d172a39c45aa8b250a6a25447118a691a2e2a3c3ed8c071a4a2d7c69c8deb1efa2afc5418a69154e18247428f7d17be2e8c6b281cd15c13a16742844117d609c4578832504b2379a6f5cbef1cca3a1472f84411bd6285c7b489fd1636329462c893b15e92d7e5248a4716be)) (q (ReplayFast.packedGroup 1 0x3b2c7be4ba397462b845f78a8f14d228ec1798ba712bd2fbe5f78ca3164933ae5478a6919d6345c5a98bdf14c637646eb8b1117aa2c946498ee518fe) (ReplayFast.packedGroup 0 0x68b8b5317be2a3c5348ceb1746))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2200040080052000004000000440000000040400000400000200 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2200040080052000004000000440000000040400000400000200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro d mem z inj adj ends l holes seen dbl _s _n orient j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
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
    exact Bool.eq_false_iff.mpr (fun a => (j13.mp) (eq.mp a))
  have b78 : plus l z d 78 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 78 = true ↔ _s 13 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j11.mpr trivial)
  have b80 : plus l z d 80 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ _s 15 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j12.mp) (eq.mp a))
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
  exact peel_all [9,34,58,66,102,106,134,157,160,162,175,186,201,205] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b29,b33,b51,b53,b67,b78,b80,b81,b87,b93,b100,b102]) rfl
