import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 87421711769627)) (leaf 141304224555201)) (.fork (leaf 53795217) (leaf 22541666230281))) (.fork (.fork (leaf 28039358603267) (leaf 139103053717709)) (.fork (leaf 69827243729007) (leaf 62127843434573)))) (.fork (.fork (.fork (leaf 96211495673895) (leaf 106114751766697)) (.fork (leaf 120406926319643) (leaf 58384687))) (.fork (.fork (leaf 70926889525313) (leaf 35738221977645)) (.fork (leaf 132505178546321) (leaf 133606435217507))))) (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 250)) (.fork (leaf 66526426865689) (leaf 85218258280459))) (.fork (.fork (leaf 43756789853) (leaf 132505178579089)) (.fork (leaf 35737416605737) (leaf 114912724066501)))) (.fork (.fork (.fork (leaf 52828443) (leaf 5218911)) (.fork (leaf 4210975) (leaf 47830836387863))) (.fork (.fork (leaf 7194383321030331514884) (leaf 792339658304644129070137147424)) (.fork (leaf 1084509830362490931464203714614) (leaf 4440525))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(endC h 22 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 657)) (leaf 653)) (.fork (leaf 58384725) (leaf 50467438656))) (.fork (.fork (leaf 57285435) (leaf 43085619283)) (.fork (leaf 86322065793051) (leaf 438945358537)))) (.fork (.fork (.fork (leaf 34636831121435) (leaf 4407803)) (.fork (leaf 141303956250817) (leaf 16084238292916330507))) (.fork (.fork (leaf 31339772813353) (leaf 139105066262651)) (.fork (leaf 105015105675311) (leaf 112707257475149))))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 671)) (.fork (leaf 127007083520135) (leaf 42951385169))) (.fork (.fork (leaf 58384741) (leaf 56498907)) (.fork (leaf 827006209981051255601953816590) (leaf 58219437)))) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 4538755)) (.fork (leaf 138003407855771) (leaf 109411541508227))) (.fork (.fork (leaf 141304224751841) (leaf 125906229502117)) (.fork (leaf 4276521) (leaf 58384705))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 25 9 (by decide)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(monoC true 21 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 7129)) (leaf 114912858317001)) (.fork (leaf 34636696870935) (leaf 133606166782051))) (.fork (.fork (leaf 51809779796) (leaf 4342113)) (.fork (leaf 1228113899115955198964373258352) (leaf 69827243663455)))) (.fork (.fork (.fork (leaf 4489677) (leaf 125909315919971)) (.fork (leaf 1158785629363652716749034520660) (leaf 53332555735117))) (.fork (.fork (leaf 4440533) (leaf 121506840682651)) (.fork (leaf 55253571) (leaf 97318389293101))))) (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 112707257376845)) (.fork (leaf 1143928535577249675705230868558) (leaf 136905775440055))) (.fork (.fork (leaf 52228882915343) (leaf 110512261177481)) (.fork (leaf 141304358985975) (leaf 62126769446957)))) (.fork (.fork (.fork (leaf 460020114175) (leaf 15976151900248694787)) (.fork (leaf 4424105) (leaf 26))) (.fork (.fork (leaf 51407077454) (leaf 4334095)) (.fork (leaf 136904298930377) (leaf 140203907735783))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 55531042086981)) (leaf 131407143362735)) (.fork (leaf 99516339658901) (leaf 53328528793617))) (.fork (.fork (leaf 62127843418129) (leaf 136903761928345)) (.fork (leaf 4309317) (leaf 87421577420827)))) (.fork (.fork (.fork (leaf 154) (leaf 4391281)) (.fork (leaf 132506789388457) (leaf 861672761804897222335639683100))) (.fork (.fork (leaf 67626206978075) (leaf 470624609051)) (.fork (leaf 4555181) (leaf 443777786579))))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 455590388467)) (.fork (leaf 88521223381137) (leaf 4407683))) (.fork (.fork (leaf 4391269) (leaf 478410187567)) (.fork (leaf 4497955) (leaf 85221748859011)))) (.fork (.fork (.fork (leaf 53598585) (leaf 172)) (.fork (leaf 101716973658265) (leaf 70926621089889))) (.fork (.fork (leaf 100617059377319) (leaf 43354087511)) (.fork (leaf 454248047345) (leaf 66528305913909))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 4407695)) (leaf 461765157637)) (.fork (leaf 106113677861009) (leaf 4505987))) (.fork (.fork (leaf 132505178579145) (leaf 26941189365777)) (.fork (leaf 35737953558581) (leaf 4489645)))) (.fork (.fork (.fork (leaf 55794309) (leaf 139104127393965)) (.fork (leaf 137997098901619) (leaf 42280214599))) (.fork (.fork (leaf 44964896879) (leaf 134702322573365)) (.fork (leaf 98) (leaf 1247920940039705221737177874552))))) (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 4571537)) (.fork (leaf 68727060930605) (leaf 679))) (.fork (.fork (leaf 25841275035655) (leaf 70927023825007)) (.fork (leaf 4407759) (leaf 53221707)))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 96218610196615)) (.fork (leaf 48856629288) (leaf 51133264076869))) (.fork (.fork (leaf 58384665) (leaf 55417431)) (.fork (leaf 439079592649) (leaf 57629541))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 11 true (by decide)),(monoC true 15 5 (by decide))⟩,⟨(incC true 5 11 4 (by decide +kernel)),(monoC true 27 8 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 138003542139035)) (leaf 579)) (.fork (leaf 4522451) (leaf 69825498701903))) (.fork (.fork (leaf 4325659) (leaf 69827109511255)) (.fork (leaf 792339658304644129070137081888) (leaf 97318390276241)))) (.fork (.fork (.fork (leaf 4399639) (leaf 41877512257)) (.fork (leaf 100617059360903) (leaf 95118293082253))) (.fork (.fork (leaf 4424177) (leaf 437737251523)) (.fork (leaf 69823350956063) (leaf 86322064891931))))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 4456865)) (.fork (leaf 31339638497305) (leaf 4555249))) (.fork (.fork (leaf 139105067229307) (leaf 114912858316945)) (.fork (leaf 4407731) (leaf 15971647750865510403)))) (.fork (.fork (.fork (leaf 455724622579) (leaf 48185458718)) (.fork (leaf 85214231748619) (leaf 112705378295821))) (.fork (.fork (leaf 124802288099427) (leaf 54628696190)) (.fork (leaf 4522491) (leaf 4292877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [8] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 85218258296859)) (leaf 136905372803301)) (.fork (leaf 127008828317795) (leaf 58384719))) (.fork (.fork (leaf 767577832769376733023948816406) (leaf 4522493)) (.fork (leaf 80823433846787) (leaf 55630449)))) (.fork (.fork (.fork (leaf 68725987057693) (leaf 54680061)) (.fork (leaf 631) (leaf 931005867666333557035696324664))) (.fork (.fork (leaf 17043571204103) (leaf 1193447346517305449837751713954)) (.fork (leaf 139103322218701) (leaf 4440501))))) (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 132506789159081)) (.fork (leaf 53332690018391) (leaf 945862961526514563876414799934))) (.fork (.fork (leaf 129207851573347) (leaf 136903762043081)) (.fork (leaf 645) (leaf 2163392811492445440261135065858036871672676356)))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 85221614641283)) (.fork (leaf 140204713140347) (leaf 802244385921482852506127581188))) (.fork (.fork (leaf 767577834835412069279418597398) (leaf 56335047)) (.fork (leaf 45631544647683) (leaf 125909316690019))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(monoC true 11 4 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 2, 98] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 4555257)) (leaf 55056939)) (.fork (leaf 53008689) (leaf 131404458745903))) (.fork (.fork (leaf 70927023808577) (leaf 46732801155093)) (.fork (leaf 434515632827) (leaf 58384671)))) (.fork (.fork (.fork (leaf 452503003883) (leaf 141304224751809)) (.fork (leaf 53959077) (leaf 51132727140421))) (.fork (.fork (leaf 130307497500845) (leaf 1129071441200555326253214793800)) (.fork (leaf 69827243532351) (leaf 4555261))))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 53582199)) (.fork (leaf 99509359501333) (leaf 127008962797667))) (.fork (.fork (leaf 40132468775) (leaf 55990941)) (.fork (leaf 464718308107) (leaf 99509359386645)))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 452771472107)) (.fork (leaf 141302345244833) (leaf 45099130993))) (.fork (.fork (leaf 4276505) (leaf 827006209981051255601953849358)) (.fork (leaf 53330676293649) (leaf 99517815234611))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(endC h 14 true (by decide))⟩⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(monoC true 5 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 4260113)) (leaf 4342043)) (.fork (leaf 4587981) (leaf 38521659407))) (.fork (.fork (leaf 4563499) (leaf 8246941245443)) (.fork (leaf 100615985488007) (leaf 57990033)))) (.fork (.fork (.fork (leaf 54225993848) (leaf 136903762026697)) (.fork (leaf 4325697) (leaf 1158785629216065251710269030484))) (.fork (.fork (leaf 136901614280873) (leaf 442032743119)) (.fork (leaf 1247920940039705215139034103928) (leaf 4358443))))) (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 95115071070253)) (.fork (leaf 35737416622125) (leaf 460154348287))) (.fork (.fork (leaf 94018647187587) (leaf 141304224768245)) (.fork (leaf 139100905971885) (leaf 454113813233)))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 4506063)) (.fork (leaf 56908557) (leaf 133605898084451))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 58384657)) (.fork (leaf 35737953542169) (leaf 138005287166179))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩⟩⟩,⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 473711993635)) (leaf 53942691)) (.fork (leaf 140204578660475) (leaf 452637237995))) (.fork (.fork (leaf 141304224686273) (leaf 53746059)) (.fork (leaf 4309265) (leaf 4489713)))) (.fork (.fork (.fork (leaf 4260207) (leaf 4268551)) (.fork (leaf 132505178595533) (leaf 101717107974297))) (.fork (.fork (leaf 53565813) (leaf 4456873)) (.fork (leaf 56171187) (leaf 141304358904033))))) (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 53331750412365)) (.fork (leaf 53823291506) (leaf 53614971))) (.fork (.fork (leaf 4571561) (leaf 140200551833775)) (.fork (leaf 123705863938193) (leaf 96211495673871)))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 132507191861423)) (.fork (leaf 4432411) (leaf 35736342749209))) (.fork (.fork (leaf 461496689413) (leaf 96218744414351)) (.fork (leaf 58384685) (leaf 1158785629363652716749034913876))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)) (by decide +kernel))⟩,⟨(endC h 21 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 1262776220732490710621275799678)) (leaf 58383297)) (.fork (leaf 464852542219) (leaf 4243755))) (.fork (.fork (leaf 55450203) (leaf 62128917192783)) (.fork (leaf 106114751783085) (leaf 66528037642341)))) (.fork (.fork (.fork (leaf 106113677893777) (leaf 792339655980340863884071403552)) (.fork (leaf 52212482138) (leaf 4374811))) (.fork (.fork (leaf 135805190037703) (leaf 47830433718279)) (.fork (leaf 53332690001951) (leaf 117110136348821))))) (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 70926889394241)) (.fork (leaf 58022805) (leaf 4571565))) (.fork (.fork (leaf 17044108140551) (leaf 66528306044981)) (.fork (leaf 136905372803303) (leaf 461630923525)))) (.fork (.fork (.fork (leaf 673) (leaf 55827081)) (.fork (leaf 130) (leaf 124807791796355))) (.fork (.fork (leaf 4571573) (leaf 141304224751857)) (.fork (leaf 136904835801289) (leaf 464584073995))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 140204577906811)) (leaf 30238650343447)) (.fork (leaf 1079557465668652625655670014100) (leaf 112706183602245))) (.fork (.fork (leaf 476933612333) (leaf 4473289)) (.fork (leaf 767577834835439090877182820374) (leaf 46574649350)))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 1064700371882249584611865968782)) (.fork (leaf 655) (leaf 762606125262424593148619816980))) (.fork (.fork (leaf 107211712913411) (leaf 97318524526737)) (.fork (leaf 4440573) (leaf 58039191))))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 5218380)) (.fork (leaf 132503030833297) (leaf 56695539))) (.fork (.fork (leaf 4538769) (leaf 70926889590897)) (.fork (leaf 4587977) (leaf 123708011454617)))) (.fork (.fork (.fork (leaf 4506097) (leaf 125907840344261)) (.fork (leaf 665) (leaf 88520954912905))) (.fork (.fork (leaf 141304358985951) (leaf 4538829)) (.fork (leaf 629) (leaf 57432909))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 931005867666333557036501762104)) (leaf 985462536780692576485103419406)) (.fork (leaf 575) (leaf 59930430972003))) (.fork (.fork (leaf 4374829) (leaf 62129722466349)) (.fork (leaf 437603017411) (leaf 1257824460501553204927940493436)))) (.fork (.fork (.fork (leaf 53332555800657) (leaf 463241732871)) (.fork (leaf 130303739076653) (leaf 53385567))) (.fork (.fork (leaf 4424109) (leaf 134702322065461)) (.fork (leaf 124808194449539) (leaf 58384737))))) (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 123709890928845)) (.fork (leaf 45636067449) (leaf 96216999387271))) (.fork (.fork (leaf 38790127635) (leaf 100615582834823)) (.fork (leaf 58186665) (leaf 469148033815)))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 96218744414255)) (.fork (leaf 935920755438411884356153589818) (leaf 1049828770395719859609753681960))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 767577834835439091427274178582)) (.fork (leaf 4530727) (leaf 4465183))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(incC true 25 50 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 56924943)) (leaf 4596271)) (.fork (leaf 117111747322053) (leaf 123709890863261))) (.fork (.fork (leaf 56367819) (leaf 106113677893785)) (.fork (leaf 138004481663099) (leaf 119311307448473)))) (.fork (.fork (.fork (leaf 95119231787051) (leaf 110510650499207)) (.fork (leaf 70927023611969) (leaf 1030033819615609698665949691936))) (.fork (.fork (leaf 22541129293831) (leaf 64328208916533)) (.fork (leaf 1143928535060736335292688089166) (leaf 4366867))))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 4440493)) (.fork (leaf 439213826761) (leaf 68725987057749))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 62128917192721)) (.fork (leaf 569) (leaf 4571575)))) (.fork (.fork (.fork (leaf 42817151055) (leaf 1247920940039705221737177612408)) (.fork (leaf 48933703852101) (leaf 66526963769429))) (.fork (.fork (leaf 70927023349823) (leaf 55810695)) (.fork (leaf 4358525) (leaf 110512261243017))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 106115288703129)) (leaf 101717107974313)) (.fork (leaf 1247920940039705221736103870584) (leaf 140204578791547))) (.fork (.fork (leaf 53330676293657) (leaf 4506087)) (.fork (leaf 69826572574767) (leaf 66524279136309)))) (.fork (.fork (.fork (leaf 99509627953189) (leaf 4301323)) (.fork (leaf 68727597867061) (leaf 48934106603545))) (.fork (.fork (leaf 53332690051161) (leaf 451160662759)) (.fork (leaf 911196408632676376074215096368) (leaf 121510330736797))))) (.fork (.fork (.fork (.fork (leaf 4276549) (leaf 136901614280857)) (.fork (leaf 96214716899371) (leaf 455858856691))) (.fork (.fork (leaf 4424185) (leaf 138004481728683)) (.fork (leaf 29140078370853) (leaf 53331750395921)))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 472369652513)) (.fork (leaf 4325725) (leaf 85222151577731))) (.fork (.fork (leaf 53205321) (leaf 54319569)) (.fork (leaf 46843117578) (leaf 132506252353737))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 3 2 (by decide)),(monoC true 9 4 (by decide))⟩,⟨(carry (missingC h 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 58384767)) (leaf 4456953)) (.fork (leaf 911196409186092210184164016208) (leaf 26941189365801))) (.fork (.fork (leaf 106115288719541) (leaf 4358465)) (.fork (leaf 39033266823171) (leaf 4440571)))) (.fork (.fork (.fork (leaf 601) (leaf 119311441764553)) (.fork (leaf 583) (leaf 88521223397525))) (.fork (.fork (leaf 56548065) (leaf 463107498759)) (.fork (leaf 4407783) (leaf 66524279119897))))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 470758843163)) (.fork (leaf 4432411) (leaf 132506252353741))) (.fork (.fork (leaf 57056031) (leaf 871577492225609515379708264480)) (.fork (leaf 54876693) (leaf 34636696870927)))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 69825498701855)) (.fork (leaf 1059748007188411278803332268172) (leaf 443375084243))) (.fork (.fork (leaf 4522423) (leaf 123708011454621)) (.fork (leaf 822024830477183337389646970892) (leaf 1129071441495734758279226654792))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(incC true 21 42 7 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 56515293)) (leaf 123709622509769)) (.fork (leaf 55528894341157) (leaf 4440499))) (.fork (.fork (leaf 4227393) (leaf 467805692693)) (.fork (leaf 52883652708) (leaf 140204444672215)))) (.fork (.fork (.fork (leaf 66528037642281) (leaf 67626341195803)) (.fork (leaf 464449839883) (leaf 72019286777859))) (.fork (.fork (leaf 136905372803241) (leaf 112711552966797)) (.fork (leaf 137997233119347) (leaf 55040553))))) (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 139105067163771)) (.fork (leaf 141304358969569) (leaf 62129722662957))) (.fork (.fork (leaf 4407775) (leaf 58384695)) (.fork (leaf 68726792233005) (leaf 4555237)))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 54335955)) (.fork (leaf 88521223397517) (leaf 881482221023039860632889884708))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 136905775554793)) (.fork (leaf 639) (leaf 69827109511223))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 53975463)) (leaf 111610833232003)) (.fork (leaf 44) (leaf 116008879808643))) (.fork (.fork (leaf 4407727) (leaf 66524279119913)) (.fork (leaf 56531679) (leaf 1138976170440675999679115264076)))) (.fork (.fork (.fork (leaf 4538825) (leaf 4309293)) (.fork (leaf 105015642808479) (leaf 55974555))) (.fork (.fork (leaf 140202833862871) (leaf 4522489)) (.fork (leaf 70926620958785) (leaf 12644987756547))))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 69823350956087)) (.fork (leaf 66527500738601) (leaf 66524816023605))) (.fork (.fork (leaf 122) (leaf 4227345)) (.fork (leaf 138005018599603) (leaf 53332287348821)))) (.fork (.fork (.fork (leaf 4538837) (leaf 52228882915351)) (.fork (leaf 51132727140365) (leaf 52642485))) (.fork (.fork (leaf 62125695672361) (leaf 476665144109)) (.fork (leaf 114912724066449) (leaf 141304224768237))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 6] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 53332287348761)) (leaf 931005867666333555936184696888)) (.fork (leaf 140203907735727) (leaf 54893079))) (.fork (.fork (leaf 4588005) (leaf 681)) (.fork (leaf 57449295) (leaf 127007486189767)))) (.fork (.fork (.fork (leaf 138005018599635) (leaf 46440415236)) (.fork (leaf 70927023825015) (leaf 141303956250849))) (.fork (.fork (leaf 53017886822) (leaf 466194883345)) (.fork (leaf 134702322458677) (leaf 4587987))))) (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 4210991)) (.fork (leaf 136905775308983) (leaf 4571553))) (.fork (.fork (leaf 140203773452463) (leaf 53401953)) (.fork (leaf 54494462076) (leaf 16084304263614980227)))) (.fork (.fork (.fork (leaf 4227425) (leaf 136904835915977)) (.fork (leaf 58384761) (leaf 139105067032699))) (.fork (.fork (leaf 42334217707533) (leaf 57252663)) (.fork (leaf 955748349207967563039883952259) (leaf 120406926254107))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 4456849)) (leaf 56892171)) (.fork (leaf 14844279480323) (leaf 911196409186092210184164016176))) (.fork (.fork (leaf 100616656707719) (leaf 4440451)) (.fork (leaf 615) (leaf 14844950634499)))) (.fork (.fork (.fork (leaf 53332555800661) (leaf 57269049)) (.fork (leaf 136901614297269) (leaf 39058595863))) (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 13745036271623)) (.fork (leaf 846815667870933741150711365654) (leaf 53331750412305))))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 53332690051153)) (.fork (leaf 57613155) (leaf 4424137))) (.fork (.fork (leaf 49796268086) (leaf 131403384971311)) (.fork (leaf 52229017165851) (leaf 30239724216359)))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 742796666782183246296282071052)) (.fork (leaf 871577492225609516479488393248) (leaf 136904835670185))) (.fork (.fork (leaf 58203051) (leaf 1183547452611514839356069363806)) (.fork (leaf 663578176264681548157429039108) (leaf 1228113899115955198962762645616))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 6 [5, 8, 2, 14, 38, 70] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30238650327047) (leaf 54499815)) (leaf 140200686117039)) (.fork (leaf 57662313) (leaf 140203907735759))) (.fork (.fork (leaf 58384681) (leaf 698225385127853240133640929290)) (.fork (leaf 123710025162959) (leaf 846815668756377456688769843222)))) (.fork (.fork (.fork (leaf 4407735) (leaf 87421577486363)) (.fork (leaf 58384693) (leaf 92919001391241))) (.fork (.fork (leaf 35738356211743) (leaf 39192829977)) (.fork (leaf 140204578857083) (leaf 1049843277800703140339202981928))))) (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 599)) (.fork (leaf 56187573) (leaf 34638307647519))) (.fork (.fork (leaf 139104664330421) (leaf 128108608643239)) (.fork (leaf 99517413531813) (leaf 67627817787491)))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 476799378221)) (.fork (leaf 55073325) (leaf 4473337))) (.fork (.fork (leaf 130303739125805) (leaf 41743278143)) (.fork (leaf 1138976170883411369896697167948) (leaf 99509896421429))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 27] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 19 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 112705378295877)) (leaf 99513654485013)) (.fork (leaf 70926889607261) (leaf 4972590))) (.fork (.fork (leaf 16079800114231795843) (leaf 138005152948451)) (.fork (leaf 54532587) (leaf 67626072694811)))) (.fork (.fork (.fork (leaf 54860307) (leaf 767577834835439091427274276886)) (.fork (leaf 58399683) (leaf 441898509007))) (.fork (.fork (leaf 57465681) (leaf 70925010083873)) (.fork (leaf 443509318355) (leaf 106115557138605))))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 473980461859)) (.fork (leaf 128106594902153) (leaf 132504104607917))) (.fork (.fork (leaf 95111044505613) (leaf 931005867666333557036501631032)) (.fork (leaf 68725718556749) (leaf 136904835915945)))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 4309291)) (.fork (leaf 4506055) (leaf 57072417))) (.fork (.fork (leaf 42686259806) (leaf 132506789404873)) (.fork (leaf 1158785629363639204299945443412) (leaf 633))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 12 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(incC true 7 14 3 (by decide +kernel))⟩⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 136904835899561)) (leaf 55958169)) (.fork (leaf 137997233119323) (leaf 226))) (.fork (.fork (leaf 435992208065) (leaf 4235779)) (.fork (leaf 1129071441495703231432567619656) (leaf 1084509830141125496230477217846)))) (.fork (.fork (.fork (leaf 38118957065) (leaf 132505178595473)) (.fork (leaf 437334549187) (leaf 478275953455))) (.fork (.fork (leaf 1084509830362486425114991837238) (leaf 4424081)) (.fork (leaf 35736342749201) (leaf 5021876))))) (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 56138415)) (.fork (leaf 4489725) (leaf 53689057392))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 80823165411331)) (.fork (leaf 53778831) (leaf 445120127705)))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 136905641074869)) (.fork (leaf 47830836371463) (leaf 4588003))) (.fork (.fork (leaf 92918464454791) (leaf 5014111)) (.fork (leaf 133605897429091) (leaf 737863646672391243276268879882))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(monoC true 19 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(incC true 9 19 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 57, 113, 121] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 4473257)) (leaf 95111044505643)) (.fork (leaf 53330676293663) (leaf 141304358969585))) (.fork (.fork (leaf 128108608430249) (leaf 47245819920)) (.fork (leaf 4309361) (leaf 72019286745091)))) (.fork (.fork (.fork (leaf 69825498701911) (leaf 35737416605713)) (.fork (leaf 473577759523) (leaf 140203773255855))) (.fork (.fork (leaf 120407060602907) (leaf 62129856700463)) (.fork (leaf 62129454227497) (leaf 643))))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 4456945)) (.fork (leaf 136904298930329) (leaf 54712833))) (.fork (.fork (leaf 112706183635021) (leaf 106115288703145)) (.fork (leaf 129208120270947) (leaf 4563499)))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 14844413698051)) (.fork (leaf 473846227747) (leaf 35738356146207))) (.fork (.fork (leaf 132506789404841) (leaf 139104933028021)) (.fork (leaf 67627683438675) (leaf 119311441666201))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 1105924)) (leaf 138004616012003)) (.fork (leaf 136905641205941) (leaf 99513654517813))) (.fork (.fork (leaf 54696447) (leaf 141304358969537)) (.fork (leaf 4342029) (leaf 76424849481731)))) (.fork (.fork (.fork (leaf 4588007) (leaf 1129071441495734758279361364040)) (.fork (leaf 129207986053219) (leaf 135805324288227))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 57826173)) (.fork (leaf 58384717) (leaf 137996964618331))))) (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 4596271)) (.fork (leaf 4407767) (leaf 4292961))) (.fork (.fork (leaf 53926305) (leaf 1158778375661147563935220793428)) (.fork (leaf 5014110) (leaf 625)))) (.fork (.fork (.fork (leaf 467537224469) (leaf 62128917192781)) (.fork (leaf 4424129) (leaf 451026428647))) (.fork (.fork (leaf 136905775554777) (leaf 4243757)) (.fork (leaf 114912455172233) (leaf 123705863938201))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 0 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩,⟨(endC h 37 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 585)) (leaf 134705544077493)) (.fork (leaf 95115071037453) (leaf 134702322327605))) (.fork (.fork (leaf 62125695672337) (leaf 4424141)) (.fork (leaf 80814775779332) (leaf 22541666164743)))) (.fork (.fork (.fork (leaf 56728311) (leaf 55433817)) (.fork (leaf 931005867408065628105368862776) (leaf 43891023967))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 58384765)) (.fork (leaf 45501833335) (leaf 62125695688749))))) (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 140204444672231)) (.fork (leaf 641) (leaf 1138976170883411369896697168012))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 133)) (.fork (leaf 57645927) (leaf 70927023808609)))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 57731139264581)) (.fork (leaf 70926889525345) (leaf 911196409186092210183895384112))) (.fork (.fork (leaf 106115691372719) (leaf 1124119076801887445271303995462)) (.fork (leaf 130304007577645) (leaf 70927023824991))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 22 8 (by decide)),(monoC true 15 6 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩,⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 70926889590881)) (leaf 70927023743073)) (.fork (leaf 99515801968661) (leaf 1247918824308831417896466317432))) (.fork (.fork (leaf 42145980485) (leaf 475322802985)) (.fork (leaf 123709622493385) (leaf 53286355050)))) (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 4522465)) (.fork (leaf 95117218521101) (leaf 123709085573325))) (.fork (.fork (leaf 55614063) (leaf 4456897)) (.fork (leaf 40669405231) (leaf 23641312026627))))) (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 85218258313243)) (.fork (leaf 4235779) (leaf 4465183))) (.fork (.fork (leaf 48453926946) (leaf 1228113899115955196763739390064)) (.fork (leaf 4456887) (leaf 673482905652448238364382052364)))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 43488321625)) (.fork (leaf 4555177) (leaf 50064736314))) (.fork (.fork (leaf 623) (leaf 26941055115281)) (.fork (leaf 906244044492244896076461097006) (leaf 47380054034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 22 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 55 [53, 51, 63, 39, 23, 119] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 841863304062557166928214392852)) (leaf 1109271653573455062324326301760)) (.fork (leaf 53332689936415) (leaf 467671458581))) (.fork (.fork (leaf 96214717030447) (leaf 56711925)) (.fork (leaf 139103053652125) (leaf 123709085556937)))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 851768033450220264447797690392)) (.fork (leaf 112711552868493) (leaf 708149458509379421723259224078))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 51129237069837)) (.fork (leaf 4587989) (leaf 4268551))))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 31339772813337)) (.fork (leaf 4522497) (leaf 4292929))) (.fork (.fork (leaf 134702591025205) (leaf 136904835899593)) (.fork (leaf 132507192058031) (leaf 577)))) (.fork (.fork (.fork (leaf 470893077275) (leaf 117110136316053)) (.fork (leaf 35738356211759) (leaf 56154801))) (.fork (.fork (leaf 96214716899367) (leaf 66528440148023)) (.fork (leaf 436126442177) (leaf 4276569))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩,⟨(incC true 3 7 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 127005338427527)) (leaf 445254361817)) (.fork (leaf 4530727) (leaf 47782756376))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 460288582399)) (.fork (leaf 68727329169461) (leaf 4522453)))) (.fork (.fork (.fork (leaf 43219853397) (leaf 14844816416771)) (.fork (leaf 4588027) (leaf 67627683438643))) (.fork (.fork (leaf 846815668756404478286534066198) (leaf 91818415939715)) (.fork (leaf 98416693764227) (leaf 138005018534011))))) (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 911196409186092209084383756336)) (.fork (leaf 443643552467) (leaf 1143923699357457876775989264462))) (.fork (.fork (leaf 4571523) (leaf 42414448713)) (.fork (leaf 105015105904807) (leaf 141304224686305)))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 70927023808625)) (.fork (leaf 4497955) (leaf 58384753))) (.fork (.fork (leaf 4243837) (leaf 53188935)) (.fork (leaf 53332555767885) (leaf 4506057))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 4489665)) (leaf 52231030431771)) (.fork (leaf 50601672770) (leaf 432904823479))) (.fork (.fork (leaf 54352341) (leaf 68725987057741)) (.fork (leaf 940910596906454227163330347068) (leaf 107212249784323)))) (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 435857973953)) (.fork (leaf 16079734143533146123) (leaf 57809787))) (.fork (.fork (leaf 132503030849709) (leaf 1228113899115955198964373520496)) (.fork (leaf 58006419) (leaf 46173003905))))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 4473301)) (.fork (leaf 4588017) (leaf 123709622395033))) (.fork (.fork (leaf 4571585) (leaf 127005875364007)) (.fork (leaf 99509627953173) (leaf 649)))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 58384727)) (.fork (leaf 136905372803273) (leaf 4522495))) (.fork (.fork (leaf 444985893593) (leaf 4473271)) (.fork (leaf 51944013910) (leaf 437468783299))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(monoC true 28 8 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 9 (by decide)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(endC h 42 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 42 (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 871577492225609516479219892256)) (leaf 53332287299617)) (.fork (leaf 1049843277800734667185862017064) (leaf 124808731320451))) (.fork (.fork (leaf 67627952005219) (leaf 55777923)) (.fork (leaf 132507057627309) (leaf 140202833862863)))) (.fork (.fork (.fork (leaf 4473219) (leaf 72018749874179)) (.fork (leaf 1228113899115946189564484649072) (leaf 70927023743041))) (.fork (.fork (leaf 42682916941) (leaf 95110776053773)) (.fork (leaf 57088803) (leaf 53025075))))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 871577492225609516479488393296)) (.fork (leaf 693292364427837485998026178580) (leaf 70925010329689))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 4571545)) (.fork (leaf 4506061) (leaf 127005338443943)))) (.fork (.fork (.fork (leaf 4522401) (leaf 38655893521)) (.fork (leaf 593) (leaf 40266702889))) (.fork (.fork (leaf 469013799703) (leaf 4456911)) (.fork (leaf 4260161) (leaf 137997098901595))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(monoC true 2 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 1049843277800734667185996464168)) (.fork (leaf 57105189) (leaf 70926084087873))) (.fork (.fork (leaf 70925010280529) (leaf 133606032564323)) (.fork (leaf 141304358772929) (leaf 4358445)))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 56351433)) (.fork (leaf 101716972740661) (leaf 466060649233))) (.fork (.fork (leaf 4374801) (leaf 4342033)) (.fork (leaf 43432789811215) (leaf 53762445))))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 40133315338247)) (.fork (leaf 4456905) (leaf 137997233135739))) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 44025258081)) (.fork (leaf 4210987) (leaf 56875785)))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 5021748)) (.fork (leaf 4424149) (leaf 1143928535577249675704961974350))) (.fork (.fork (leaf 647) (leaf 472235418401)) (.fork (leaf 469282267927) (leaf 132507057823917))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩,⟨(incC true 25 50 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf4c16a4a2b8b5a2702514c30f1381289e01b89c0944b1fc44e04a238aaa2702510c29d1381287e4e08025044528764e085810445286e3de89c09433148c4e04a1784d2270250ac6631381284e1e289c0942303bc4e04a0f8e3a2702506c4771381282e0d089c094130c244e04a07938616344e04a0593860afc4e04a038d6a2702500c9c10856270a4ffc9c10ef2270a4fec9c10c0e270a4fdc9c306de27024fcc9c1013a270a4fbc9c10f96270a4fac9c104f2270a4f9c9c10ff2270a4f8c9c10406088a441c883138127be4e08217138527b629c89c093d3197411749b1936226b4408802908d6095413281f3026a15c44db49eb92d61c5c29b843313ca25b44b3896108fa0d9c4f589ad102226c44b6896703e604d44f18571052a26dc1bc8265058a11ac1cf820b01ee27a24f5c25500520bec105826501ee22d44e5c3031396064a4f4c3ff03252796375896713c9279e0ef819293cb1d340c949e3935a204446c88d503e604d42b889b493c326ac371880710d621a402583270e6a0f743eb862f061a1d2419c49df909607124eec4b308fa0d9c45a802905f6082c13280f712ca0ffc0c9483f8f3e26ac37180c10c5e018c39a883f07b9276e4d6881103e604d42b889ba93b327444ec84250f7e11e435589bd0fde0774031891d07b927664e886ab10ca275e48c84e893a314940d289d58d1a07743cf89d313aa20fc4e849d593aa08e42e7868d053607743eb806311f20f724eac0c10dc626aa4e9c84113a3201c4d58735139f18bc37149cd84aa0bec1b349cb87fe18da4e2c6eb09661d3431b89c493930ce41ee49c782420e7c28183ff138b0c0c4ad819293871e6c4df49c189fe26fe2ed8346937b26f4431891b0fad26f648c84e8937726444cb89b986a623442f449b791a6235c4dac353131e17a24d9c9b312d21c5a4d9c26511a61c5c4c9835293631ed44d7c761135b204415549ab8ace124a4d4c1f50881269e1a88440934b1f8c22049a38a8a11024d0c1cd0881267e220832d02c52676220878f02c5266e220822502c52666220861d02c5265e220838b02c5265622086d302c5264e220844302c52646220816902c5263e22082d902c5263622083630c35262e22080930c35262622087c50c35261e220852b0c35261624484f0930706e42784981863e13c24bfc04509e125f63ff84f092f7186c2ae844092f3186c203844092ef065430d4975805e186a4b9c54b0c3525c6343861a92df166430d496d8c361b141c4496b8c3605641c449698c361e041c449678c3608641c449658c3618441c449638c360dec1c449618c361f641c4495f8c3614fc1c4495d8c360a1c1c4495b8c3619e41c4495988820b8405849578882004c0584955888220a405849538c36187c16a49518c360e3416a494f8c3602d416a494d8c361b5416a494b8f5613c24a4c27509e1251e33584f0928b03e427849438e5213c24a0c48109e124fe0d784f0927b16d4278493b862a13c249cc03b09e124de17e84f0926b13c40158222926713c41468222926313c41f38222925f13c40e58222925b1644058492b858602c2494c6bd0161249e05887d30da1249605882810da1248e05887310da12486058848b0da1247e05881bb0da1247605883210da1246e05880470da1246605888010da1245e058862305a92456058838f05a9244e05880b705a9244605886dd05a9243e2c184f0921b0adc278490b8d5213c2484c2d5084602c2483c2d5028a02c2482c2d50ee202c2481c2d509b202c2480c6e105a923fe2c782d491fb0b54397800091f70b540da800091f30b5418c800091ef0b5401f800091eb0b542ad800091e70ee40b148f181ca058a477c71102c523b6180816291d71f9c0b148e98a92058a473c29302c5239602c816291c708ac0b148e182c620d422048df82c6168422048dd859a058a46dc1630f0e110246cc1630436110246bc1630706110246ac1630fbe1102469c16305121102468c1630cfe1102467c1630d1e0e22466c16307f60e22465c163023e0e22464c1630e960e22463c3430445231603882229187143411148c18492088a45fc643044522f62738388917718341c448b987120f6c30d48b78712124430d48b5871207a430d48b382c603ec36848b182c61cac36848af82c6120c36848ad82c606c436848ab824e088a454c7510445229e25d8222914b078c11148a38bae088a450c3410445227e3d38222913b1424111489b848a088a44cc63d0445225e111805709e12256111879109e1224e27982229123088c11384f0911f088c22284f0911b088c0b584f09117088c00384f09113088c2cf84f0910f088c21d84f0910b088c05684f091070d741114881885e1b4243fc1510da121f63be86d090f7138c368487984221b4243bc3730da121d605086d090e716dc36848718da201bc058486f8da21ea4058486d8a161b42435c6d10c8202c2434c6d1019e02c2433c6d108ae02c2432c6d105d202c2431c6d1003202c2430c6d1103202c242fc6d107b2000242ec6d10202000242dc6d10e66000242cc6d1091e000242bc223052e13c242ac1d30445214e00087970da1214600084fb0da1213e00082330da1213619e80009097019c00048498f460002423c50500012116000870705a9210e000868305a92106000873b05a920fe000849f05a9) (ReplayFast.packedGroup 6 0x1fcc5a6caf100192a8e1d58aa309d1271e45a89c693bb27745a6499f933e1c5c4ce847d12b20d9a592c37d164a0b225c2c2e5011525664cd895911a2234c2f48265154a2cc617d81f304a925665988958970728a441b49e793ce05f25bfc41516fd2bd657a87c097030ebc1a68b7f89961a6c4dc4ab392d61c5c4b6896702fa161c1b3847d1566099441281930f922df62d881de96f7176406848dd84ae002446e4b798dd610ca55fc475157d2b7652f8adc96ef25344a785b896eb260432d4b5b80a62d6a4e2c8b5138e0b1429b837908660a5459889c496e72a2441b4b71885a05ba5b7c3f10c412d6e49c8a3509ca11645ad803896db27942194b1b963608ba5b5c4bf0c8a0742595cb2b0e2d2da636b862508712d9e0428353135a145a5b2cac70a4d2d8e04486a30dee1d54587811108de08b41b8809112692d8623782cf012126ce1d785e90d360d324ddc41503e609542c382fb075e09941a684cb0d3626ea5a6c39f13b612cc181895d12be2d325a1caa909660e7c162853706f210cc14a86eb1686174a49ac3cb126a03ca58ecb1d002926c64d884dc93a307bc4e849c79366271a58fcb1f0429276e4ed850296bf26cc1ff4b5d84ca196c17d85fe96b72b6c10f49b5882a26d25a0cb410e092ace45a8ab2939726cc45a89ca96b31f244128264968b2d143fe4b5780060f342d14b55845e2d4e23885c896a30b3c2374b4f879a000a475ca930afa23ac0c34b4d84ca1c5c5a5c2fb16552d263e68191161d2d1e18e80c4968b0dd457b878a968726544ce899f06a6099438b84cb0b620ebc41287c896370c8c58d4b418bd21a6c2f14b3f8146245e08282d6950f2a1c48b4b3d872e13040cf4b2f859e14d2598c8d7132a266c4cf83530bd22cc438b49b7882a0d34265869b136d2bee1d789b5869a132c34d89b495532aa4132899115f611f45978352967717fc32d4b39818a196a59bc24f0b0925664ce895904c92cd620483a49667083c3e74b31954a11f4597c4cb06ce0ebc2c34b2d8b62174a595c36708f92b7e56f87829653296438649d3946a274a593c2e5048d2c9608380510eb5270653b89c096472a2c07049c38faa200a4e0c3350b9a270407e89c296432a2c0c74b1f905a2c7611f89db824226ce4d9820b136300a44d889db04a92c3e04486a3161e1bda58dc4bf01d20e9458cc5790bd92c5e1ad82b9049e2c2658484c2962b15e41918b13897e0e924d7c2fb135e0212588c77b0cd12c3e3aa8111045a28fa586c42d0abd28fe3f28a3f0a8d2c2e309867a9613014436b81070c4a10e41be4b0786fa041c0284b0585ca048a4acc995133e0d4c4e6c717135a273423e4917922e254c4ac898b02d92c0e063877e96031774055849910152bfe31b8432936706ac07b89b306cd2bf654c839c95f725a438b49bd95460eac2ee880b093202ac3c180b90b92065c23884a70722189416584390c260df433d81070656014409784c30f62093c013858506b61efc0788479137a1d244e487d70fde0774569822e95f31bdc3514af7885a059257ac65704fd2bce167872495e30f3407a4aef946a057a576c6d702e618943634aeb91be0cba574c6e7111e08f2573ca3712c20b1c2cb827d0f9a19c42368a2d1206241c49b48ff887e23fc10f4ae593561b8c06089d907561774405849901561e0c05c86d695c72ad43eb4ae18bba1b5c40580b909321e0c0554adf81721b5a56eca89045a1cb4518810e95a30b5c568815a95b72b343924ad981160b941684ad795321d3c27287f293a7294436649c9908627244e94ad5943a08ec31f8328937b154c18684790f7e16144de4ad391ee23ec41f4ad18ef605d2567ca8501b61fcc27281d0959b0b3c41d4acb8cae1f02564c59b158f0b941a44ac588ea26fa561c42d08912b062a08666957f18ac4df4abd8cae064255dc2cf105d2ae647e88fb0fae210c4e983dd067226f43a485850aa62ade3df8478956b1fbc0ee49d182ae1bf40a389d0956725844b38ab18606064c3a680c693671c5c4b48993133226cc55285e911a2235c55749b38b0e0ebc0f984cb04aa0bec4d94aaf86a609944d68aad84aa0bea555caa50bd1272e4b0896713952aa60f9825505f60d9c189847d0f921c5c4128993154f0ebc2658352954b20442b849ad935a04d24d7c9af00fd2a8e35589d093ab1c844ea4aa18ace1d624dfc1eb137d2a7e03d87ae953b144c1264a9b8c920e9a54cc0d50df12a5e2308188952b0bd40114a93904215fa548c2b50d4d2a3e2108140951b1dbc26b4a8b83fe17c2544c359011d2a1e3dd8520950b099c3304a83878603b2540c7eb0a9d29fe14c868894fb0fd408b4a7b8e8e12a253cc1d70b9529de199806094eb02f436f4a73889605e2538c2df002129be413858a94db0af43594a6b88520532534c77709bd299e106860494cb0db404d4a63884e270a530c14b1385297e26d89c294bb081c4e14a5b8bf6270a52cc9c3068a13c252bc9c300ee13c24a5c94b1385295622e89c294a706144e14a5185e2270a527c01f1385293640e89c2949715ec4e14a498566270a523c6a51385291620e89c2948704f44e14a41846a270a51fc9c30c4e270251ec9c30726270251dc9c302ee270251cc9c30b12270251bc9c30bc213c251ac9c3069613c2519c795138528c627b89c2945f08c44e14a2d8ace)) (q (ReplayFast.packedGroup 6 0x9f40d482ff0a4e246456981dd11fa23ec3108bc9173e065c3a28621094e2acc1d7896b0e2e259c4f385b112322b4c0ee88fd11f61b5c312843906fa041c0ab8051162e26f426180f109d2093c5d38ab90fde0f245e18aa5153e2b3a552c62d15660ebc55284cb06a6254c4a68bbf118e2f1c1b58111062e28fa5e1c96d154a132c1a988d304ca0bec2ff8a1d12a6253432d8181118222a45e18bcb137e0dac0888317147d26fe32d8951129a11d449a89bf150a1a5c3158b390b7607425e4c5e911ae099436b82fb0c4a17fc21c837d020e055c0288b17137a130c07884e9049e2e9c55c87ef07922f245cf87450c422a7c34f8acf0cb52f265e48a130f8e183a5e4c3a9143a29c42e04bc1974a27641d58156959f18b45df8a9914e21f1c1b2860f0a76229c42a8b9510fa24fc3ab8981159d2f0e54780bf15d628a40884bc5925a2f125bfcb7f06992b1611d88a706521bec440862b17862b125e2cb9f0b9200cc28f841b08b601d42b0891f171a0a54141896b0e2e26b412a89cb0d7e00b43bf8ab3075e259c4f385b112da2f145e08bc5173e1724019851f0836116c03a8561123e2e3414a828312d61c5c4d6825513961afc01684330faa200c2ec86f70d4602240cb8745094e07943bf8ab30a2e0ebc4b689a1094209f417f852715a6077447e88fb177e2f245cf81970e8a129c55983af12322b4c0ee88fd11f62a94265835308aa1b5c310862508720df404a852d020e055c0288b17137a130c07884e9049e2e9c4318865157214ec3f783c90c1e16cc0e04bc98bd223443b382ad06a61b5c0428621099618945e4841508720f3c3c6837d14e20254296810702ae014458b84c301e2093c5d38ab90a761fbc3ae83c911d603243074bc19782235c20b8b5c978317a455284cb06a6234c1738b5c978b2e7c2e480330a3e106c22d80750ac2247c5c68295050625ac38b89ad04aa272c35f802d08661f5440185d90dee1a8c04481e50efe2acc1d7896d1342128413e82ff0a4e2f145df8bc1168e065c2538ab3075e246456988fd11f623441a986d7099610543c68157162e26f407884e9174e13f45e1853b12162b025a3c5e9154a2f1c26588c706a52f165cf85c90066147c20d845b00ea158448f8b8d052a0a0c4b58717135a09544e586bf005a10cc3ea88030bb21bdc351808903ca1dfc55983af12ce279c2d8896d1342128413e82ff0a4e25444a68bc5173e1724019851f0836116c03a8561123e2e3414a828312d61c5c4d6825513961afc01684330faa200c0f2877f1566145c1d7834d12ce25844f385b112da2684250827d05fe149c52b8951129a2f0423a8935137e243c542862b034e225c497893112662d1c265835311a2234c3368b750bd209945e4889f0d360bec04286cf06ce2edc23e8ab0978b2f2c2f488d1178a0d4c23a8935099626fc4878a850c56069c44b8b46958325444a68ac0979725b45528bc709960d4c46988c116b92d1e20a8aa50d9e17a446b826505f617fc5a34bc992a625340888a3314be0faa5a3c65b113e2d1a5e3c34d12a62534552869b0996169c1a98a1f15d6281c514811114660faa5e2cab3075e25ac38b896713ce16c448c896d11fa23ec46888d706a6099436b84cb05f610542ff878d0cb6131c0ab89bd09d213f45388020978718c43ae802097832e7c2e480330a3e106c22d80750ac2247c5c68295050625ac38b89ad04aa272c35f802d08661f5440185d90dee1a8c04481e50efe2acc1d7896d1342128413e82ff1232254c4a688fd11f614bc34883cf06a604442658a3f082a2a94546878d0bd21b5c0ab89bd09d213f4538881e977f25444a6890f13bb26040d34b8d923223541a98b9f0b9200cc28f841b08b601d42b088d90dae17a45c68aa50efe132c1d78ab2971b247c48e891b0cea0a0c40182950bb2219c0ab86f709d21a8c04489bc938f0e7c4e38b8d13ba1c5a5dec4f905952aa646d88d911aa2aa25ddca1d01ae226c0e14bb9921a26044a4854102b60a7c5888174976f23042ba8715089d2ed63f784ae97671edc2e38892976312741f04baf8cea200a5d6c5d90ded2eae44181c4935f26bc1324af98112176457c4ba99506253c4a88250958326045604b7591a6099446f88d10bd2268455284a103e609f412a818d05f624dc2ff8b74974f00d41fb811b13920c343eb49e589660e7c16280a7037a04b4125801d09aa1c6432e85ed045e15e44f283a5086612fc29b8322974b030437189aa969722d4554caa9136f273455549bb936e26ea4dac5d10649278e1d788ad1162235446c89e3136a145c1108085144a059a583cb070985275e3df858513ad272e4e58b4b13c92e8e46082e701892ab646d89e3155a09925d0c197094d2e7e5728156973b01544fe86989373266c4ca89ad83e626b455289b894770e1451d878890ef29ec50e8877110212525caca7b143a2e525cdc9df03812e6654c8981042601ac3f94b979532260410987a50fe52e563728a1309292e4e537884904bd2e463a28620971f07cc28b4b8d873e2d7c4b18192971725344a781b6971304bc3d84b8794f6252c17c8436962b0b3c36549e9852a2c7c0de812d0496007426a871913d217b44f58b14939b263c4cb899906a627341324959864a17441424af395e61b2a4e5c96d139609924ceca7b1296102c0358213086e) (ReplayFast.packedGroup 6 0x267654c893f13392b5e4bf893f15ad221644285d109d61f6a594c8df020a1ee45944cbd910a1eb43c287da997726341728369012d32e6442851b06fe1f6a65bc885094a18543ed4cb591be195c1da8b289967263432b8603012d2f3e4f88171179d32c64f88161179d32be46f825b165132b646f851916512e5e33e893f172d2b464a18a7514a6243451a8a690aa20f8c3798ad1043d29fe53f894f0bcd32ae54b83d693bf220c53a89de95ab22a453d8ad4995329f436c4a8f915a2a3c3584ca7943a29ec2e04ca5943a29ec0264ca3943a29ec1944ca1943a29ec0e14c9f943a29ec24a4c9d94f6252c21b4a6794ce24142064c9b946a29d43664aef94ea2bba47fca75146a23fa64cca75146a087a64bca75146a10fa64ac04b07ba1cd42a98c2c9357201c39a879f13552ede45b81050e862eda649c8b702262eda4f2c6d702e6279427c859c977b1b5c4f28bbc96170b24585832b081d274616489d10156126259bc157166e13a2551caa302ad2e265c481569923055c12782b8991f055c1d5842496632cc41324c8d84ca0aec13949e7860600b431b86be93b70c0c14a89db13cd273e181802d13b6164a57fcaff06052c0e5818302908b0a541f788450faa012258ec295005a2c741bc49c7852a0e7c4f349c393860a524e5c9cb05060a524f4c9e903ca044259ac111138e2cd24dcc9b90a1e07425bdc1d116f6273a58cc22f163203a2645c02709d12d065a08352971f2e3c0424b1f963e12341f74c898b7a0fba5bec71716fa064a4d8c7170cb626c423e4b2d965a1c5a643c74d03252d7e5af8192990b00b41cf859296df00b437586be96a72d4c5b748938ba2128c4494c838ba20cc2640c5d1067531fe24e87f698fb127402e4c7b893a07e249bc105076224da63cc105107131de1e6851d01cd28b61e68609145931d61e682ea98e70f341af4c71859e027c5164c6f81520434449486d81521a544364c6d815206fa635c7ad0e7e224a575c7ad07da2baa634c7ad0a79290622381d51481319e2238655126d3196223814f1459318e223865298c3111c3b64c5f85ca0ef40734c5d85ca050a62dc2e5101121c628d82c110e1316628d845298af12940e78aea98ab183c100826c98a7183c1ad83c893ab183c3df89d4976b1f5c29d830d02352e963eb853b176a2e924d0c6570e7a2682628c6570f322902627c65708da24da626c6570a6628b2470c83d11c1312e2d38aea94070a2c5014c4987ca224a623c73910e13116094886c988710144364b398dde2ce2620c28f134130fe1f489a0987b021c073496f8db625ba61dc709126d30e62708a2c986f1abc3e44c358fea174a619c17d0efd30c63518088985f0d6c07849d1901627425c1c3f7170530b63a48b83867226aa5adca7516b52e6e53a8b9a973324fc5cc4a7794ee284c0c5843509552e8e54c8ba295132a245c14a8b95161c2a615ca8b076530a654c87f2984f2a642d74c259532155a611ca990621308654f81b2983f2a4c0274a839506094260eca830759306e541864e98332a0c37f485790ae0fca60bca8d096d305653b871a982729dc0cd4c11953a104a607ca8907d5303654e861698172a243424c099512043a603ca8905213016537807298072a2c0654c0195020c6a5ffca810ff92ff654081b697f72a040204bf99502121a5fbca9d10192fd653b81d897e729dc08c4bf1953a13b25f7ca9d015d2fb653886ac97d72a4c40f4be994de097a5f3ca93030d2f96549845e97c72a4c1794be19512059a5efca9d054d2f7654e856a97b72a0c1b04bd9953203125ebca99089d2f56549857c97a72a4c0104bd1953218ca5e7c8b70d852f36534875690e321c435b48e191c21962558ca830bf12ede51b805e96eb2a042dc4b47953200e25aeca6902b52ce64708814959f287456749bf92ae2a442f94bbb94f62eea4f1ca8913c52eae53a8baa96ef2a045bb4b8b95022e2a4e9ca7513a528fe5448a3e94772a7451d4aeb943e2baa5ceca9d17392ba654c8ae8968727145a14ab395660c9a5e5ca99053d2e6e4418a1717352f1e08887550ded2efe1e684c4959f29ec02681ed0929275e4e4847913ae093c0ab4aa594ee0f025e1c9810e452aee55d86ca95730b3c2f74ba78df6226c5ca49bd83c2090c5e24b1787de1bdc2de85d8979328b41728670956b2a0c06c4ba584722e925c4c6130cf60cac5c449b9825a271e0de8b1f963e029c16289c704aa26e41cf8ab50965279e162837893971584422c07513d3116c4e7c41b0a3e273a4f2c11516a72d4c4f28aa913d12ad6554829496a7267c4f249cf806617245cf4ae595ca172423888fd045d27664ec815695cb2b940ab49bb8b0e26ec1d748fb91f62d4c4e748fb91f608ba4eccba5075627624e7cae502ad26ae4e789aa938b234c46d89c4935b26b455a884516fd26b64218ab30fad2dfe403883e95672acc5bf80b10ea60b525bfcb7f0da21a840584b7f80021da416a4ab395662dfc00084d105a92dfe36882af01612ace058812b05a92e3654e821c93932b4c0ee88fd11f6154c3f7874913921f5a5e2cbc50bfa2f145cf85c90066147c20d845b00ea158448f8b8d052a0a0c3bf8ab3075e2dfc2d386cf0fc217144b58717135a09544e584330faa200c2ec86f70d4602240cb8745094e03440f2896713ce16c44b689a10942))) (q (q (ReplayFast.packedGroup 6 0x247c4b389610df62da465184a7032e30c45d689c316da2f6c6a9c455055a35465a58b5f15fd353e4118bbd1711353648c8ba719162ef45c44d4b923e25ac4dd8b2b16d22db42538af993862be40cb4cd790ce335c6738c8b185e2b4c2d989e09a8f35246a38b69185e2c1c6484d499232272455b8b3716d22c1a6a3c9c916d22c1c648893318a534a648c8a8d139225ac5958bbd13762e242e287e1104634e40cb8c311a5234e40cb8d3d160e35046814d2998a631546488c8b15a62c1c6818d3b092e351639b8d4501222cbc6944d45914e247c4f5832312a225343338935130a21545e28bcd10fa0efc6518b6b153e1c7c60f4d4392a225344c0867d0ccd35065098c31175a2ef44b58b2b123e27ac1918a8d129e254c4a8894d0e6e34ec3878b0f04821a746448d41115222844d88b0b130211643338af517f12b4e47e8ad311ee33065da8841108633026a0c49713761f842c38acf194a2a7c60f81a3178a2aac4c28b8f1a7f296c6564d3d91fa2b4c47b8c9113ae30bc4318865176a16cc6164d3b8e6e34aa69ccb9f16fb129c5be8b909a6f247c5cf89c9138634945d68c31032e129c5c88b7d16de03246298d3399222da45834b7d939223f44b58ad316562da44dd8b070b8a1f8464889d7185e314c4318ba7176a2afc4538855172a21f45e64d27925224b42fe852d012a349c48f8aa916fa34cc5ed89c3175a30c40cb84a716d22c1c4eb8c91185e2b4c47e886312662ed269ac8b5164f2d7c4f34d3392d62cac2c38aa9123e27ac546896d11fa254c4a68ad30192204c0348d31135e34cc51f8a5f164e32245d68c31032e129c5b48b071922275c617886312662ed2699c0c9123e27ac19188fd15a62f1c6188197094e2da45838c9113ae30bc4318933176934c648f896712a625344b088b511a6235c5af8ce115fe34944228d239a4628fa5becaa9123e27244b3896118a632445838b69094e065c6188bad13862f6c69789c918a632445838b69094e065c6188bbd17122464645882318aa247c4f58323151a254c4a68b7d178e28fc601870e9a5f22d4696cb5f15fd2f6e4b38c3698072b4c47e8863176a34846954b7d92da25ac5958b311392314c6488b0716d2129c0cb8c31175a2b4c5de8b891046315447e89191916218c5da89bb0f1a247c4f58323151a02cc3b186ed191226bc6908d2b00da168c5be8a5b178a2abc3818507180628ec54882ef17a60b9c4d84b7d949e25ac59589bb0f1a2df43818bc5155612e427e8bef17a60bbc20b89b09a4330c4432886312d62cac4dd861911fa23dc6908855157e30b4075841102122dac4d8884d046e16ec5ed4d2b966634a65328b8a9a4325ac59589bb0b8a10440848b6b1a4226c2693c91f13d60c8c589891913922db45b78b031a4e25b465d8c3316b2247c4f58323162624645468b9f12a6253451f8d291612339c618881300d22eb46718d23191134a648f89c913862eb46188197094e2da45838c9113ae30bc6298ad310c623f44998bb49a4f34940648ce718a6270c6488bad160e2e866188ba116d134964f58323173e27a45e38c8d991a270a691ca5f164d34861df88ab179924ce432886311fa23dc520c5b3185932be44e80eb17992c0e65d896712c22c0a593c2ff164e038c63c8b51076e295c47e8a4f16fa094c3818bc5097232bc4998a4096fb293c6018b8d135212e45e24b6f9976259c6438b6e99772e7c5d789cb175a32324fac953129a29846074bf3942629cc0f88aed031610d45f989f517d1290652089f3197530ce619896712d62df268fc1f1192d300e4a9894f180534764ad8afe9a37335c4348867198e246464549c5938a27342594d19955212ca68bc8a51152340c5924d15900e012c5598c649a2714bc22a8c4a9a231f1c6294d0f88163272686c91d123628b2663cc53198d342e3af8c969a1325945af4d07940a29345238d0313ca226c682c2f71941340e5a98b689a032fbc5798bca99ff13946144cfd8d3e06044db4aa392322a8a67dcb5916592ece27e8be299732afc65c8065176533e64208cf7900e32524e5c91f139533d638a8cb099e71f84463852f07f2312c4fe8ca499e328ac6584cef85ce312a5c0c41517012c0e45a8c87160533b655388d7155530de5af8c8496832b7c5804c8d98622c2261acccb11b6236446a8c35165a32344c989991681332e66588db11b2235461b8b591322265c5a04be5915a22bc5f385ab17c927564ea8919166d33ae433891915452c260cb8b55094e2c246674ce996762cc466fccdf155d339e66b8867191627546298b37139233965838b1919a9338e46c88d519c32e3c5b38cdf931e2aaa66ec3a30c7e26bc59d4cdb96a62da45838867156e2e9648c8b3699b314b448c89d5177a21a4433891b19b22c1c5b48b53012a2e246698ba499b3219c59b48f9974a23e429d8553023523e647a88f9107d335e5de8b8899ab129c5b44cd39916314a668ca4b1935333e43389d6999b21ac4348ab3154307045504ccb91b2235420a8afa999333244338919166d33264348ab7198f247448d8ae316fd33164a08b2513b12d165408a3516892e0e02583dd0e6a1f5c29d82010cca16a45c14ac594f62a4c5624aa1900e012c5504cc395322d6a616c04b07ba1cd43eb830d1859330602583dd0e6a14ec01a8b82997f287453d82f70929) (ReplayFast.packedGroup 6 0x27ac1918b13151a32ec619896d129e254c4a68c31175a270c45788ad155a339c5e980c900d218fc6928ce3167628fc1c082ef19721c3a562c197094e2da269bcd27123e27ac191892b125a2a345cf89c91a6e1f1c5628bbd1712246448f896d12ce25ac4b08c91160e340c64588671aaa2da46a58abf094e1f843c6819718622eb44e18b6d17b62cac6a98d57111e22a445089b1161626045288d51194e27f450a8d131a5e3562562cc2f15a62b14537891f151a32ec6198bc1160225b44a688a713c2229c48c891f151a2f04580896d12d625345548b2b13761f845a2896b165626ec3f08aa9114e247c65d88fd12ce23dc4b088b516be2bfc4f389c3175a30c40cb84a716d22c1c4eb886310ca356c42a8abf185a1bec0758c4719452d165988b4512da25ac5958b3113761f842e288a7151a341c42a8bcd13ba275c43e8ca308aa0ab44db4b4597b6270c5d68c31032e129c5b48b0713ae218c4328cc310aa2afc0e086fb193e328c53281ad140a28545048cfd164a26bc57689b105de04240f88b4493c32db45818b6f16b2278442a8847199e275c6ae89c3175a30c40cb84a716d231b41d18455055a2bec67085c50fc229545e6887d077e299464f8b7b1412284457689b5164927864b68cbb18662d644538a6f177a247c4f58323151a253455f8d5d160e31643f086190f1a31fc17b81370eca2da44f284a7148e29940cb8c31175a270c45788ad116627845e98ab1035a0e8c5b58b0b136a338a562cb911a06336c0cb8b071862275c5d689c316da2f6c5468af512d62cac4dd85c5129e25444a68ac510ca218c0cc81c0958b2f3442a8a65158934de48f89eb06462c4c48c8cd71a4e24ac496891f1a6e34a45b689c3175a30c40cb84a71a8e2b4c6998c2e9a6f349c48f89eb064624b448c8a8d173e254c4a68bed01be11a455e8a3f1a6e2db45ed8d6101922c3c0cb8b7c9ac32ef45c48823123e27ac1918919151a27246298c551922322c5838b69094e300c0cb4cb996662fe25cacac11361315e6188a8d12da254c4a68b2f16a228fc5e386ed18ae26ba66ec91f15522da4253819718622eb44e18bdb1aa631643f08bbd171224644e48ca51426314c6458d551aad359e5468b9f13922f044b58ccf1922275c629886310ca359c6678a8d019201a46af886510c632ec6198b9f178225b44a9894d19ba2f045808b9f12d62cac2c389bb0fc22e544b58b2b13761f84085886510c627ac1918bc1129e254c4a68c31175a2f1c4e18a3f0e1e2ccc65c83c70aa22fe454a8b9b164a340c5d38d5699730f8c5c54b95832e129c5c88a13174e2e545678ca51aae062c54f863f08aa349449e8aed136233841f18981149232e266ecb6d1606270c6928b59175a28fc618870f032e2ccc2538b9116d2284c5d88c17152a2e6c59286f308b22e3c66e84150fc232926b3cb6f17b62cac4e189bb175a042c6188197094e2e445b48a1307c62d2c4d88d6301222cbc60b8a9508b22c944508b9a969725ac5b78b2b13761f8465d896712c222a45678ca503022d2c5af89e69abf27ac1918b9f12da25ac4a98951129a357c5b68b2b1aca26bc6b38c1704fe2b2c55e8a3f178e30c40cb8b91115226c41f18d609abf333c5cf8bc1129e254c4a689c31a4a2eb451f8c310e1e065c59984a717222da44508b2507c6357a6b3cbc112d61bcc1778d17136135964b389611a5d358e4a8894d1ac326043334d5f8aa22ff260bc94f129a30041e38bf898af253c4a685510de630025d8c10b17622bec33b8ca49973297c1778d0095eb29944b588ab136226044a78951129a34845fe8af50ccd2b16690893515ea2ff2636c86510aa229c50e8c6d10ca218c0cc81c098db2f342b185bf100a31b46348079194a2b144fc87a11971211e4538b0718b217145e68847160e315c48f8c31175a27844e14c57832e129c5b44871967e32624dac41103e21bcc5a24c7f960e2ef465d8c3312da25444a68c9f1946281450a8a09142218fc22a82ad1616338449c8c7f175a270c55689e5136a2cea63fcc31032e129c5b449b59302060c0d38d1f122e17d262cccbb1866332c6a54d5d92da32ec6198b59114e333c4eb886310ca357407586fb15f6328c081828507be19dc62c89b518fe32bc44888890382212c23f884902fe21c4477819d04b2237462b8a291442305a57dc41508aa0ab457d4cc392da25ac5958b3113761f842e288a717822f3443e83bf14ca327c6518b7b140a284467e8cc293bb25b44b58b2b166226ec367878d0fc22aa44538bbd160e2da4253819718622eb44e18d53194a328c6798a05142a284455789cd16162aac47988f117a626143d08d5917b226c2683c96d12d62cac59889bb0d9e1f8455488a7177a272455b8951129a2afc6ae8b37160e2da4253819718622eb44e18d53194a328c6838a091422035c09b89e516162aac0f88939139a299464d8ba30b4a26c456589dc9abb1f8445388fd11ee218c43286fb01d6328c6168c478cbe21246234d5b92d62cac4dd87e10b8a229c5e08bcd10fa0efc5328c9f15aa2dec5028a11198726c459289811985356655789af0baa296c0c18cb5087a2fba6a8cd5316da259c4b083a911022f4c2978d509aaf354c5b6878d0fc22afc4b3896119460ea44408bd30a5e2d2c5af8afe9aa72db44b389611aa535566a587e11136)) (q (ReplayFast.packedGroup 6 0x2d8c5b6896d197630cc5ac892b125a246448f8d27150a34441b2827116de04fc51f89eb06462c4c5468cbb186625b44a9894d155a332c67387e1142603246528a6f1a4928fe4e18bad1862065c2538a3f16d22c1a6a7cd4f1ad602545c88cdb15f1305e5098c52947f04fc6188197094e28fc4dd87e116d22c1c6af4a3f950a2a3465d8c331392254c4a68c911abe314c3f080c900d210546928b8f147e1c3c6398b33183e305c26382ef167529be5378b61147d2d8e48f89eb064624b46938a85151a2e7c4e4896d12d6254c4a8894d15522cac5b1896b165626ec3f0892b125a246448f8d27150a2a344e4896d12a62534688836504e2255c0cb84a716d22c1c64889d718a6284c5d38abf127a348c0bd8451142625ac59589bb0fc22a145468bc112da04fc03484c71aae26bc4d88a53130235645038c4a9a472f6c5a588471362358c0488b2f16a2305c51f82ef1a4627a25b1cd4f1ad60d9413880951722340c0cb8b07186232445d68c5313862f6c064806916c62f1c4d784c7147e26c46a5870e9a4709044d7495792d62cac4dd87e1155227ac1918a85151a27744e4895312a230c45d689c317b604fc4ab896b150a253c4a884c708ca26c46918b6a92af2afc5b18ac50192334a691cd6309ca01f42938ac71839357e53d8a8d139232446298a13019201a46af8ca49a9f30bc6488b07151a25b44b5891f123224b44948d4f177a340c5c485fd0a5a322c62a886716d2129c0cb8c31175a270c5b68d6517b62cac064881300d2348c4d74d6b9a22349c6b58ad297432c0c6b28847175a2e824aaccbb186625b44a7895112aa255c65c8d291676149c2728ac7150535ae5468cbb173e27244b3896b12c224b44948d6b15522cac4228587116a35945af8847175a30c40cb84a717222da42fe852d160e279c6488c530192204c0348d30908b24b448f8a85151a2e7c4e4894f129a21144b58b2b1552247c4968a8518622eb44e18d0718622eb448f89eb064624b45428a8d139225b44a9894d0eba036c5ed8b6b0f8e17f46958d030e1e125c5838a3f19222f1c62982410d3a26bc4de8c889a0f34a40488b2f151a253c4a68d06908b065c2538b9116d217f42968b071922314c4228c1f01222cbc6834d6b925a2a145468b9f129e25346b58b6d177a2e2448f89eb064624b448c8a85151a27244a9895118622eb44e1886719b6322c2fe852d18a62dbc3ae8b7c9ad7065c5c885fd16de1d7460f89b5936a02425bec0c916c5348e48f89eb0646254c4a68bad178e348c644484592d62cac5548a85151a25b44a78953129a04c43ae89b117b6211c695870f0b4628fc4f482410d3a26bc4228a4f05420bbc5fc8a3b17de09fc3818a5b134134466938cbb12ce25ac4b08d11116a2c0c6b28b5f1656211c4dd8bad0fc230c40cb84a716d22c1c6488c2f15a6275c6b087c716fa279a688c9dd1a2230bc6488919160e322c4338d6b123e277461789191916219c6488b0716d2129c0cb8c31175a270c5b689eb06462ef4495892d104629ec6938a8512d635a445488a113622c2c4c08d63040a318c5f6892d125630bc64887c71a8231525f6cbdb17da11945288b5b16d535a64b6896b123e277461789191916219c6488b0716d2129c0cb8c31175a270c5b68b2b166231643f08d271ad22f6c09f808d1946329422883a913fa312c4db4d6b957e35a46aa4b5b8fda2d6a6b4c91f13ba30bc48c8c8b10ce32445838b69094e065c6188bad13862db4495892d10461f1c6a08c54936b2cbc683ca6517f934465698d27150a2a344e4894f129a24b4688891f13d60c8c589892d12322b4c6938a85151a30c45d68a65171609fc051867315962c445638d2902621d7406d8b6b15ae2dbc5b687c7138621a46734d11832e129c68888a7150a2f044b58b69160e275c6b08cfd026226c45328d5d164a29444a28d069a232da45838c9113ae218c4328a6517fa09fc5658c1f0eba2dbc4da8d10983f25444a68934937b26f41858c1e99fb25ac59589bb0fc225b45988bc112a2253455f8ac50df624d454f8cfd193e17d44d88a1514222c4449f8981135e2c940c18bca96fb1d7409f8ac5157d35864eb886510c632444e489b518a52b5e4a7896b12a2211c4d88bdb09ca2b5c541871f178934a64a8894d12692ac667e8ca490d321ac43489b58b6607026aec86510c623f447b81ad1859211e554899f138521f64b6896b16562cc453288a7197630cc5ac8b07132a1f845098601159e32945858aab19fa27344d88017128a11644d78a53133527765de8b889a0f11644cd4c4790a223f447b8863033230b25a2c4e5183927863788bd69337253c4a688711801265665d8c3312d626ec6658b2b16d22db4253819718622eb44e1899513362e0257ec8c315f9281e59888d11556281c51089af0c76294c0c18d0094530dac5148c4a94df32ec61988a9167624346b14d518e4e07026abcca511422da45924d4b96660bbc60b4cb9933626545cacb3118af315c5574b6796ce2e3c62bc8d115552e6e44c8b9a958b226c37d8ca29acf11541568d3795562a9a693ccbb186625b448f8919125a24ac6938d3706ca09c46b38b071a0631643c68ac5160e2ef448f89eb064625ac5548b2b16d2129c0cb8c31175a270c5ed8d6519ba22845858c57115202445ca4ac596da2c0c5b78b59158a) (q (ReplayFast.packedGroup 6 0x116437989b1135e286c3788beb1a86304243ecabf127621f45328d511616292c5008c990b4a2b2c49a81a7082204244c28b6b13622abc2dd8cd2926724ac4968d3d17b634ec5b6896b165626ec2e28d65177a349c4ee89c915a624cc569892b125a34f45ed8d3b16da267c4f5832312d62cac4dd85c51aca2ef469389dd139225b442a8af5160e2da468184a70a5a065c6188d4d16da35945838b69094e065c6188bad133e27ac4b58b2b13761e344b68b3115622db44cf89eb06462b4c690896b165626ec3c68d6512da254c4a8894d180626d43878d630cce2c3c4d88985079e2abc1738bd49a9b322c6298d4d1526214444a88a311562c2c4d88a4b130211640848d63133a17d45e28b1111e52bd64e48c9113ae218c4328a4112d62cac4dd892b125a267c4f583230f1a349c5cf852d1722065c6188bad15ea1fec3968c89178e0e541e78be695eb25ac59589bb0b8a21544cf89eb06461e344a78953129a2bd45e68a6510fe34845fe8be704fe0f3c5a44933957e22744998abf113a24b44cf89eb064625ac59589bb0d9e17145cf8bc112da14b45c88d03032e2c1c4eb8caf112229946ae8d21164a34a45288939040a024457b8b2f193228fc5c5493392662c1c681893b16722db44cf89eb064635945838b69094e065c49d8ad3157e22744b58b2b13761b3c2e28bbd12da32bc4488a651aba34845858d29149608144da8af7147e326259ccc8b18a629943008b0b14962ce45378b6d133e27ac1918d6516d2129c0cb8c3112d62cac4dd8221039225b44a8894d10b6217c42c8be913fa286c50689af13ca0f542428d1f178e16945f08acb0cda27840d34a6f90a2213c47e487188b221c45bb4ce796d2340c2538197173324fc6188d2916d626042fa84e5162230a45cc812517892b5e49f8b9f17822e446818197186234a45b589810bea13945888b4708b235745924d4583e2279259fcc99167e2dd2669c89f174528064b58b6d165626ec16981c91aca25b454a84590de626c44d78a1b0de22fa45008c1090fb24ec5b68d6512d62cac4dd878d12da25444a6887b086a2f9c5f589e5153e238c52181e7155e32744c2800d18e6069a6a1c87b151328045f44d2b975a25ac5b68b2b13761e344b68d651662267c4f58ab093c326145574b39949625ac5b68b2b13761b3c6b2896d1672266c4488a9508b21bcc4f04933939232444eb893318a528fe54a83d508b227864d789e1136121465e6885111f92a4e4dd82210392216c42f885917d227f450d89af090a2f1c1e78be09a9b2db44b58b39115626c408489b51ac52ce64b58b6d165626ec0e485c51aca2ef44b68bcd14ca16cc300885103822c2c42d88591282292c4cd8be90de6286c4d74ab1956213f41ca8aab191227342ac852f135e205c5ea4ab192d62db459589bb0f1a267c4f5832312da35945988be717d614bc1e789cd178e2aac2428767135d290662988fd91fa23dc5204bf987aa0a845e548f3824a2f2a69ecd3b13921f1c2fe8d03160e324469e8c529a77246469d8bdb1aa625ac5b68b2b13761e343f0899f13d60c8c6b2896d1662349c4ee892d125623cc5428bf9150a354c4b58b6d165626ec3f08d65177a25b459888a70eba15b45588ca519462afc4d889af140a28245088ac501ae24fc4eb8aab160e2c2c31d821313ca060c59c4bf995a630bc6488c8b160e2b145b48abf094e131c2328691032e26c45d98be31862358c5558a9116d6149c1098bf89673309456d8d1e91e72f6c6a9896b16da2cac4dd878d12da35945988aa913ba2f545f588f315a630bc6488c8b160e355427e8abf19e72aac29789cc91e72a446a9896b16da2cac4dd86cf0fc235945de896d166227744e488a71562329465189af141228445098a7911e622045558c8b13ae27346298b07161633cc4f28abf03e2037409b8939174626c4532863b0426274c5a78b389a772db44b58b2b13761f8469389dd104624b449587c71ad62c1c5b484a7032e30c469d8d4d150a30c43e3892d16da25ac59589bb0fc225b46b28b311a4e229c55889af152634a451f8a85136935365698c551a9a2afc51f817b10562a145b6899f13d60c8c4b58b2b137608846b2896d12a625444a68d2b136a1c3c3338b0f130a27b45448aae9a772c1c5b484a7032e30c451f8b6d1aca25ac59589bb0fc225b459889dd104634ec62a8a130e6e26d46a14d3b96da35945838b69094e065c618896b165626ec3f085c5177a27744e48ad31a76125c43e8d4519a52fe65638ba895272a146188bad1526267c4f58323129e25ac4a6813101b626c45b582ef07a22fe4051867316222b1c56b4a3f975a25ac5b68b2b13761f840e4899f13d60c8c4b68d651662277441183d108060c5c4d78c89178e285455888a715a630bc62a8c8b0d8227b45f44ab1942a2b3c6528aab002e27326a6c9dd104630bc6a68c549a87350c4d888a9156135ae6488d611ad534464e18d4f96d2357e5d68d5f094d255629b8323150a30c45d689c3108e2dbc3ae87b30ada25545b54d5f9862065a6b5cc2f15a52d8e4a7894d14ca2ff24dac94f129a26d2693cd2719762e7c4b3896b12c2247c496892b16c6236c45a8b031aca2d7c4e18b2b175a26ec61887e1032e129c5b48b07192230bc6b5836504e202544f38b91027e357a5b1c91f173e27245b18b6d1a9e) (ReplayFast.packedGroup 6 0x24a455f89b316da26541b28095136e2c1c681889b19b926de4ca836517b602544948abf13662db44cf89eb064625ac59589bb0d9e1e343f0896d1aca2cc46938b9f139232444eb8c53174e2e440cb8c31136e26541b28bdb125624b452b893d16da267c4f5832312d62cac6b28d2712da253c4a88ac10a82260410285270bea2b1c5f38a91046e33cc5b54be7962226ec3c68be717d6238c54f8aaf165230a451e857318cd26de4d889b7132a0d945ed892d12d62db459589bb0f1a25b46b28b311a4e253c4a8894d00fa15a449a8527158e306c60e8a910d762fac20b8aaa936f227c4db8b6a96a3226c5098ca4978724344a8894d0a822f0a4dbc2370b762fac5d18417136d33ce03e8c1a9253265404a89b312d62db459589bb0f1a267c4f583231aca2654693896d125a24a4495836517b633cc5b48d03094e33746a9819711522f5461889b10a5e0f3c5608aaf178e2d440484cf3932a0d945ed8929125a26cc4b58b6d165626ec3c6899f13d60c8c4b68d651662349c5cf89c917822c1c64889d718a6218c4328cf3153e354c5c88197186227d45f388eb046e2aac5b589cd14ca35441738817164a26c44d7894314a6060c305849b19322b6c61249f5953e2db44cf89eb064625b46b2896b16562cc429783cf139a2abc5e38aab14c227d420b80e3136225fc59449b384e22652679cbeb17aa13f46794995932a26cc53d8d3d12662b4c29b8323125a17f42968a41150a23f45838ba11abe2dbc3d9856d12aa32ec619896d155a339c59d495592aa065c2538b68948326cc296891f1a7a24cc5698d271482335c5838c590f1a311c4e18ba891fb24cc4e48c9113ae314c431886511f92ea65d68c31032e129c5b44cd79266272464889d718a6218c43288fc9367246469e893315a627744e4891f136624b466b8a851a7a31544ca893315a614dc1918d27197630cc4b687c717522e8462c8d5f0f1a2dbc3d9856d16d2129c0cb8c3112aa34a45b588af115a2ab42fa8be316762c446b54ba9950a2afc65d8c3312da2c1c4eb8ad7183e149c04885f5158e31745978b1117522a1460f85f516222afc44e8cbb12ce25ac4b08b2b19fa26ec45a87e116be279c56287b30ada2a7c5bd88f713612ea65818b6f16b21ecc2b68b7b17521f845b18ac50a620ab41d1845519c12ea64dd8b3b127e26042728ba9185226a46a78b62936726cc5838d3b1916352462984a7032e30c45d68869138526ce4e48c9113ae314c431886511f935ae54f88f699ff260467f4d4f8ff626fa47bc4e5127e26046144cd7923234f462a853706462c4c48f8cd7125624b448f89951a7a349c3e388f718b2357c3c68b6f17ca270c6a74cd799ae270c5d68c31032e129c6a48d3b160e35aa47bcabf126632ec619896d129e25ac4a8894d160e275c56b8bad1862065c25388f713762cac5818b6f16b22bec5628c690a222fac54884fd046e26cc5bd86bb08222a0c5b2893491ef2afc37d8ad301d62194431889d17822c044a8894d11ee171434087e1195e327c5328d5d1112282459281c115da24e442581f102fe274c54b85a505a22b2c62d8b05126a069c208892f130a299c5e285650969265648c8d3d12662b4c4ca81310eba2a146b08d5f16de27744e4891f0f8e34ec6458d4918a6129c0cb8c31175a21a44e14d6192662c1c4eb8bc112d635843e38a651aba2dbc5928871136134ee48f8d3a90e329444a28870932b26546188197094e2da469e893315a6351c4e48b071922275c296886310ca23f46294b5196a227d24cacd3d12662b4c6a38a411a4e32ec619896d175a211c56b8b03160e2d644ca878d188e247c4e14c47915e22b45f34a419266290442385fd16dd29065d68c31032e129c4e48b69160e32444eb852d10c621945204d479a7a24cc56988551a4e31546a38c47197630cc4b6884716062d6456b8b07132a1e345f2891f1385311e5d68c31032e129c6238bad1862065c2538b69160e356c4eb4c479606311c5b48b069a8f34f44998ad310aa34f46a38b071abe2dbc6618d3d0a6e0c8c58987c719ae247c4e14cc3975a30c40cb84a716d1351e69e893315a6333c4eb891f13862eb46188197094e2da46a38bad1862065c5698cbb12ce25846618d39116a1f1c5934d4796de1f1c6a34c4792da32ec6198b5910aa275c6238afb18da32bc4ac8ac4988f229c42a85c5188e2f3256bcccf123e270a62acb9f13922e4466d819718622eb448f89c29abf211c6af8b68926727746178c91123e24645838c8b1a77219c6884d3d923234f45ed8d3b16da267c4f5832312d624b44998a8518aa1d743d9856d1362339c5838c9113ae30bc49689c910c6219456b852d1732065c2538b69160e324447e8c5298ab2a144968d3b177a349c4ee882315a630bc6488c8b160e218c4328d030a5a31545bb8b6d15a630bc648886510c62a145de894f12d6253426389b1128e29946a88b0b1496116459f4b779a5224ec102809115ee2cbc5328d5116ee2c2c5008cd1086a3512499c92b125a34f45ed8d3b1a4e27744118933185e32446458b071a0614b462a8b6d1aca2c1c5b484a7032e30c44328863133e27ac191896b165626ec3678bbd12da25444a6887d16da35945838b69094e065c618886510c625ac59589bb05a61e340e48bbd12da34ac5328d5116162504525899b152a))))) (q (q (q (ReplayFast.packedGroup 6 0x30cc4e18c8716f12cb65d78c3313862cb45bc4bad90462e265de8b88975f2ebc5d68c3113962c245704c959082201c4218c9495f723ec5728afa9907320c16e4c7998f2028a67ccb1319f22c4c5718ce5156e2c4c65f88070e4e18045598b8310c62cda67ccb19094e34cc62989ad19f22c4c58c84a7165d33ee45a8cfa965f2da45838c91198d33964328ce51749320656f8b1917213356600874117f52cde59b8b0716323352571c9ad0c0223e24e7c9cf190a28a64ad8b5e918f231c5144d05941234124b3ca0912cd270e4e18bad186223ec5728b7f15c633aa63dc8c518912b361f18acc924f2d9c50a8ca5159e249a57dcceb16fd275e53a8a111aad2b365ae8ac3801e2b0c5668aef0276275a634c64d16b92ec60998a45196532fe65f882293af006c4b7489d913a1bec64fc39b193d2b8e5aa8b40981f302460784bd150d2f9606d83bf179933b64698cec924f005c69b4a0b94161dcc5d5492593020ddc5a34cbf977a2e224b3c2f712ce32fa4e1c53706462c4c5e189c3124a249c5bf8ceb17ca2c642534ceb99d6210c5714bc399922c1c5b48b19094d2f9648f89c310ce2da45838ba498ff247448d8ceb107d2e965d28ab69967326c1358c96971f2a9c00b8b8e976f260c27a8bb693e727cc6594b0393022c0a5a0cab71682323a6a4c97b12f2313a616c807185934ee46488cf140534d609c8aaa92c3327c4b3c5ab194133ae67c8ae291f333e447c4ae195c233aa4d9ca71136532ee65d896712c234d262cc8c51961333e3458c9899e323146784b6f943e3122581c10908b22f2a4b5c417063a2f624fbc9f913ee31225a5c74f1a6d337e59882ad08aa337a510c8a114222b3a4eeca2113b9315e598812500d6315a62acb310a0e12e462b497f92fe296c65a492b8a5e312a496c52f118e205c5108c4a92db28842ba8c4a93932cc419f840118ad26ce43789b293bb02644608c4a9a4f105c1738d36932b01ac09282a116cd26ce4d989951a4e277465d8c33139225b448f8919125a24ac1b28271012a31545a58abf113624f44b58b0316de2d646678b0718b234ec3f0878d1916352463f8c53094e035c5098197194a30c454f863f074611545d68ce113862ab45f28b3b150a2f0c4c085f516220bbc5e54ccf92da32ec61989b3132a09c404a8c5516962afc4b58b0316b20d945b7893d11362874495892d123e29a469389c9199e32444eb8c531a76284c5d38bb10fc2040c142867718d226ec57d8c7b19022afc4ca8bc30a8202445978b7499032cec6408a850a2a307c5cf820500fa29944234c818a22320455f8bd517d621ec27e8be911ba27fc4728ba31126213c1838856908f2b0c5ae489384ba224a4b5c9c912d62cac42389bb175a1f846188197094e2da46a48b07174e32446294b4b93662654495892d123e32ec619896d16962f042638465150a253c5838b9f15822cec5568d10929f2f045428b4b08ca26cc4ca892b125a253c4a8894d15ae2dec532893d00fa2b1c5ae4b9f8a6e0c8c5cf8b7b16d63232563c59b10662b1c5658c1d0cce1aec4c28bc495832b045b28b4497832d2c4d9891f1a4e2f045838c590f1a311c4e18bad1862065c2538b68978325b465d8c3317822c0c5ac8b4b1366265404a8c5504e2349c4eb8ad7175a30c40cb84a718522bec156863f08aa31cc6744c29939232446298a1313ae333c61489b7194a329c5f5888f075221e406985110c8e237463d852f15122baa614c10318d214445f58bd509fa14bc46e4bc1969626cc4ca809518aa09c44e4896b1656211c2c389bb175a1f846188197094e2da45838c9113ae314c5098c73136222a431f8ca498e72654138809518aa24f4495892d1a4e15044c08ac1040a17d46398af716222f0454f82ad074611546148ce1042634fc5e24b4b9366265404a8c5504e20d94495892d1a4e32ec4e4896712d625845b78b2b108e26ec5d68c31032e129c5b48b071922275c6298a13169624f44d8854113022b0410285f518e62bdc5888bc11a6a25b45988a9f1852084c5e28aab16da32b25e0cbc116d227245838c9118a61f84509854303922c046ab8ca717e6062c5768a4508b2325a5b6c13914b626ba4d9c9b312d62db459589bb0fc22aa44ca89dd139224641b2809517b6359455f89291a06354c44d8d55194a322c60b4929932a359449e8abf06ca2f6c04a892b125a24a454289b316da267c4f5832312d62cac4dd87e102162e7c4e48b071922275c6298ba71722065c6188d29040a2b0c5cd8a851a5202445978b75157d2e6e4d8851516d601f45328b5c968b253c4a8807d16892dd643288631782253c4a68a6516ea2a5422c8b9b164935964ca836517b60254495891912522a144d98b6d133e27ac191896b165626ec3c687e11aca2ef469389dd1392131c232869113622b245b48d03094e354c0cb8be318622dac4db88811916314c5098ca511422c2c2a8894895932db44b58929132a0d945ed84c713621a442328095150a26cc4cf89eb06462cac4dd878d0fc2349c5cf89c9160e32444eb8c53159226544958a6512912b265b58c31032e2e446a98a1315912206348896b165626ec3c68be30fc225b45988bb311022aac6538451139a27f468949b7939232444eb8c531102284c6534ac997c6220465349499292253c4a8807d09ca2d745648c1c9253) (ReplayFast.packedGroup 6 0x26946494b0b961616945a7885d0b46296c52e89a11a5e090c4214b0b979e347a42ec8b9116a322c2d28b4f0b462fbc49881e113412f3e3b5881b1a5d32fe5aa8b4115f534de45c8b5911ae234c28384b91a6d2b0e20c83551a5d2b9645a8c8b190e2e244ad8afe912f225c4c08c4911522cb2627c9bb0fc22e9a481cb5f19d9241e4838903189d25a64b4896518df28a455aca211655278e4f189ed1a35242648489051569276e6478ab7165d27166768b43138a2aaa556c4d30aee2ab46978bb91656264c4cc891f19f6276a505cb691376042c5808b2514162bb264fca090316327a5fdc3a9194d298e02d8a6292eb1f745788b3316ea25d45fd4c2793e2230c44f8bd7184e0b8c35c8c6e984f227c461825d17a124c65f789a7181930966128931184d343e5278d0e95c3227c57048e79822239c5ef49c395ca270a4d9c9b315852b364d98acc99cb26cc67248fb936623ea4e7c9cf138530ce4d98c32990326cc6404cf9936633e25e1c9b3178534564d98d149a1b26cc6864c71936631c2642cc8513852c664d98b1892df26cc4b74c39936630e257fcaff138528b64d98a2c989b26cc6264b5593662d5265ac985196929a632684ad14d126ee40389ba93e727cc62848d58dda2f72573ca3715cd2d3649d82131a1e2d346114ae78b2e2b9c48ac911122a3142492c109124926ee4d98ccb06462c4c58c84a716d226ec4fc88d50b4a247448d8c4c94c7260c5318c92937726cc665832316262c642538b69160e26c44dd8cbf1366332c1918b131632129c5b48b07192230bc48e891b107e2e0c1388cc098df31bc5e74cbf9366332c1918b131632129c5b48b07192230bc65f81ad185926ee4d98ccb06462c4c58c84a716d22c1c6488c2f197e1c9c61648d591aa24e44dd875f14ca2bba4ddc9bb10ba2caa632c9b318c92c6e55b8d2c91ab21744dd813b1655304e660883e979308ec5624c65923a246c6324ccb90ba332a490c26312bd248e4d9892312422f245c2898d13120a8c1548305182534764b28969190d28a668e8a2898ff31fc4e14d1d9386322c46a8d1c966f270c64589bb166e2fe457f48db9366236c45a8b6914522c6a665c9bb19962cea4fccb25191e2adc6964cc79922331a5c1cc531a5926c643189fe96372c6c2534b598b0e26c45ac4c37986e270a556c8d51442276a697cd2f138523664d98b1891ab161c46a88d9155a26444cb8d369443161c5af8ced155a26444cb891e91a32cb45c48aad19d92e064dd8b811771328e65189b30752234451087e117060c8c5898b19094e2da45838b9e944323c423183a9143a288456789f9161621bc4d986cf11b22afc4238abf11221ba45ec8b2d173e2c1c5b48be9094d211e42388c317a231244298a95197a310c4208a6b100e012c5cf8c39160e2ef448b8d1f13c9211e596887b108e129c5b48b07173d2c2e4d989f911a2236455f89bb197e2e0c596832311862c4c58c84a716d22c1c4378b0b10da311462184b1110a2f643748c6a91cb2cb443d8b8893ff2e9469648dd957e18d44158bd297d3211c43dc8d711a2264c4b48aae908f26cc46c8b8919da0c8c5898b18973f201c5d28d2c93b32da41378af713b22c045928c1f9a3e2bb25bac93f18452cbe4038d2c9617218c5854b3790ba26ec4ad8b2a997f26cc4dd8ccb10ba2cec1918b1319ca26b242ec9bb13622ee44c9899917012c2e5d28c949363270c45a8c7f991634765fc8d1d16552ee65ac896912ca2caa459c8ad11660ff248fc91f19f7235446c8d3698d312b46344c0f8e1e08a46074baf975e258c4b289ab19f622d44d78ce3167526ae4e1896512c6256c57f89db155a2fe2675c8f919d606b44d54c77901e098463b4a6994d22a645dc4cff927e0a9467f4bad9566201c5d649679136259a667ca511286333a616cab3185921ae4358c7e93e724544f94c87975e26c46434b2b975e2cac6434b89936212ca5fccb2b0965251e4a38bf8924b24fc4924be590aa2f924b5c89f12d52c0e4a28b0293bb1bc44ee4d0b9272342a677c8c119dd341644d8d0498af315c2c3497f8baa25fa663cb89198d336653d8cd899a325046684b899712325267bc9ad19ed34b64d68c7e95e718ec3e88467184e2bcc51d4a2999da28a44ed495f9386257c4b28d2c9917270c4ae89631a59342667684b31a122d7c557896316552e0e20a8ccb16852ebe5bc89c39366270a522ca1502722eea5c4cc5310c624645c44d1f9272291468f4b95942a3282584c7ed161131ee4f88c7a938f04c45eb485390a6213c624491f923e22d44e38d0916be258c5ca8bae96df247c4e38baf138a2dbc4dd4b3b923e2eba58ec91f10ce08ec58e4d19923e14dc58e8d191909276e48f89da965b2cec5964ccb99962cb25d6cbad17052e265c48c8a977b2ef45854c3f923e30fa620c91f1881268648f89a099db247c4e34b5996b22cb262bcc57024a01ac6764ce191a6235c6704a0390b221745014cf1906233c24b6c8c112d92b8e0f38c9c9417226450548438ca2134c51d4b0994a23262570c4cf063a2f424b8cb8d12e22fba5a8c11d16a133d645f8a2319e9272e44c82631415343e49d8d0e91f326b447c4c33956e32045808c8e975f271c59584b295cb32144b28b5e91f723ec572883f19d62d545a04cbb916a32ec4e789c2965b0c4c5968963175e)) (q (ReplayFast.packedGroup 6 0x2b8a46aca2511a92ece27e8bb30d222faa641c6c905da02346548c83151d2ebe6818b071749338e5dc8ce3175e2d7c67648db946a250461d4a17916a34225dcc8b50b0e2ee25c0cb81116b22d404a8807123a285c48d88db160e32446178c12942f285c29688b4942f201c50b88db160e201c4d885b3158522d645a8a2906462c4c45c8c33165d22e645c8b591382338446d8b07116a2cdc3f08a151a5e2b946978ab7191e22e45ac89d111ae234c46d8b071922232465d884911422c9464a88cf0cfa314c52888ff184a2e5c5a548499a5e2adc64788b916b227046708a15109232544be888310b22b0a424c9d11a5e232465d88b916b227046708a15116a2cdc3f087dd14e2329454f8c2508f6201c4244ae595ca033445488751749233e55b8c8f160222d4514832316262c6425388db160e2cdc2a188cf1196201c5d2884914ee169460f48ff84de11ec57b88ff109123265a08b5518622adc64788b916b227046708a1511b62c1c64888b514520c8c59b82d30fc2232c46483a317ee2f7454a8a8d00d21bb46298bc7198a22845928b090fda04241168b1a998b21d45d24b1b95ee0dd45ff4d2f900e34b24bec8db116a2cdc0858a95192a277c5924c25979630944be83771a5d32560fd82b11a5d27464e88c9513a222e45ac89c119c2285444a88db160e22d459b87e1174a21d4066893f15c9325664a893911722d644e08ce1142a225445a88db166e042c4038ac313f2277c041893f15c9274645a8a2906462c4c6408c3313a22c0458d88f5127a33aa4e8c93913a121d643a8ca49637323c58d49c1938227ec42c8ac3198a22d4514832316262c6425389db16022fd45764849923624746264bf5916a2cdc2a188cf119621245fa4ac391b62c1c6488c2f116a28a41918b1319ed33164e0885911b62c1c6488c2f116a28a41918b13100e33145618cf6998b331440388db160e27044ff88b514520c8c4ed8b131632129c64589f913f62cdc3f08a9f1a6e283445088751aad33166628a8b14922fbc51d8a5d181133de6168ce519ed21d643a8ca09917201c5458a49138227ec45c88db160e22d459b87e119162f3c68f85a5169e31044258a9f1a6e273c4ff8a0d0476329445489a115c9347e5e78d1e9343175431d89a094bf24744f7cbb5107d33166628a8b149227044f78005161a297c5328c0494bf168c5a78005198a236c2a68d151586297c662854d162e228455c8a0c962f00144e088b5145233142a688fb186234540188b1711b62c1c4ff8a6d13f62cdc27787e1119623344268b21072a21dc65d87751419297e68f89f8958727044fd88b511b62cdc0858a9515862f3c57289f9114a277a55cc00516e2292469b8ae2998b27044ed8b0115be201c6628a8b149222d4514832316262c64632879d15722e445388a5e981319446974a5f94be2a2c52489c113f627bc45a8a2906462c4c58c84a7166e1f843c983b7000a3024603805b150e34bc1298971181a2a7c5e78d56998b22d4514832319892a2e4e088b514520c8c5458cc5116a09ec4e7803d151a270442c88db160e32446178a29166e13bc46588cd15f62c5c5918b9e95f730c45aa8b4115f5331666289ed100e2f1c61888fa998b236c5838cc69517201c07f89c110b2236c5838a1713fe2a2c47d49c1900e2702425c8b9116a322c12181e1187d32d619b8cb49617323c55b8d2c942f236c5838c911727314c6964cbf8a0232d2571c93b15c5283645a8a2906462c4c6198d2c938329c446d8b071362324461789ff10ca30b44ed8b01116a28a41918b131632129c4e08cc7141a2bb465f8cbb1726284c50b8c8113f234dc4a08bcf1492299464c83d118812e4e45c88db160e26c46488c2f13fe219461689db160222d4514832316262c6425389c1198e28345768a49197e32ec59b81c919162e4c546872713f22f3c5854a0d82aa22d459b8543119e232c5068bf590962fd265fc8db160e2e7c45a8a29064632fc61889c111b62c1c6638cc501922f1c66789db1a76293c52988829a772c0452f8d3b116a28a41918b131632129c59b8543119e232c4988d3b1a6e2fbc68685a29263220c6408a7715da299411689311a3d331666789c111b62c1c66389b1192230bc45a8a2906462c4c58c84a7166e07244ff8865018630b45c989db140a284c50b8a0d16022c9469d8a6519022bb46628d37193231065a78af71881333e4e088db160e331c4d88cbf173e2a2e5468c3111b62c1c6488c2f116a28a459b84ef119623344328c2d02aa15644268a8b162d27064e088071a592c8e4328395185a0b6c59149c19236247446d8b07192230bc45a8a2906462c4c59b85c5156e33945d28c8f10c6201c5508b7f189a16944e0852d1866220c5e78ccf1982066442a839b114e2f343ae8ae693832c0452a89c10a5a220a573c7c71975270655f88b514520c8c5898b19094e2cdc2a188cb179e24e468f8c9715da29cc325800b138131062d18c409107236c45a8a2906462c4c5808b251106320269dc57709a634ba441c883116a2cdc50e8a111a7528e667581ad15652ae649d8d371296079c64e882f16e22ae458a8c41147225c4697898315cd28e651c8a5d0b8634bc4b98aa4988322e445a8c8b17de28ec52d80dd188124c645c88b5191616945a78af70b460dd45f78c0d126230044bb89a11a5e) (q (ReplayFast.packedGroup 6 0x2a8c5d28b2511f2132432681db121a2b3245ac9691376231454f891f1332090c4688d19098e22d4513892a920726ec4818cf513552ede38a8a2894bb29742bb8bb697032cc4611c98f1555303e4b4896306ee26046078c2298a7247448d8c4c981f175431d8c3e930f201c5858b691649265e6648d1b199a1c9c5de499185a626ea5aac6cf13752e3e3c689ba968313bc4dd4c13844226ea5d3c7e11375295608589ba914f17144dd4c6987c6243463448e9923e28a24b4c969012a23a24b4c96906462c4c58c84a716d22c1c6488c2f114e2dfa474c8e914aa25a41918b131632129c5b48b07198e2e9c609896906462c4c58c880716822e445c78b55186226444cb8b6714aa129c5b48b071922261c6078c5317022f1c1168a32981f201c6964a339a1a1e745198c0e970328544b4832316262c642538b69160e26444cb8b810fc2231c55389ff15561b945fd4c13900e29544b4832316262c642538b69160e324460989f917261c9c67b4c139826299448d894314a61bcc5688c99120a31342d24c7998f22ffa5d3c8a712d20c8c5898b19094e2da45838991132e2e043f08abf174e2e9447c8d6706ca270a6b3c991132e2e043f08d6716a130ee49f8a3508b2154461d8aef0bca2d72609c8a712d20c8c5898b19094e2da45838c91185e246c48e8c12914f29544b4832316262c642538b69160e331c2d98cf792d20c8c5898cf6993f229c64f48ab9156230c4e34a5594aa323c55b8b2e94ab265c4c88a551a3a2e345b38d3512d20c8c58989671602295468e8991132e2e345b38abf1702257c67a882b15fa14b46404d358e2a257a5c6c967157e295468e896906462c4c58c84a716d22e344b4832316262c0452a8d1d132e264469a8d2719021dd44e14b8d971a24e45ab4b8d964a2e343e389c2971b22944618991132e2e0436784c7171a2f5a52ac96906462c4c58c84a716d22c044c8899717021f844c38109130224fc52a8a6512d20c8c5898b0115be2d546188967157e2fac58c84a716d229445928927178e1cb45188987131608b460583b7161a1c3c5998a47141e04245fe8c0512023432602cb0112d20c8c5898b19094e26444cb8b810fc230145388a4d1aae3202523ca9d12d20c8c5898b19094e2da449f8b01132e26445768a470f8e2a943e38a4712d20c8c5808adf16aa259c0848abf1862265c4c389651316249c5e3822d14621cb4605870f076e0bfc63a8b33177e2c3462e892314ca2ff460289130a9a00c451689bf14fe13944844aa5964a1fb422c8aa5193227645a78b0304ee308252acb6714aa14c45ab82ef1a022c9454f8995190229c44eb4a51953a24fc3f68a5108b2326457b826f16062d3c3e38277132e26442968c20924f249c131895e924f26444cb8b8119e2257a5f5ca9d12d20c8c5898b0117d62e3c4e187751901259e4b4832316262c0458c84a7132e26444c38967146a29443f68927151e2bb44a28b5716ce3414640894b170a347422c8c990b4a28bc4f9496792d20c8c5898b011632129c5b48b2512ce2b0c4c482a9041225a41918b131632129c5b48b07136232446178a3919ca246c5508a5e93132b0c4b48323162632044c48991132e22645398b81021628445d5892116ce14c44c38a47152a30342d182a91a19259e4b4832316262c642538aed1322265c5c087e10a5a32044b387c713852e165078b85168622fc4af4b439686227c4c8899717020b4c367895f13e21c545118cf517a22f5c6088ae104ba2aac5538a1f12da31244398c82970b2d0c44f896906462c4c58c84a716d22c1c6488c2f1322265c5c086cf1186257c38a8bd702622dfa682c991132e2e043f08b8f1a0925164b48323162626444cb8b810fc225044a28c811a3a34d46824a8f92721fb454781f105a22e142d28bb114a226344c48c15122624746264a8f83e2274a5d8ca5102662ec456c8a8e924f25a41918b131322265c5c087e112862d5c1048c81113629c44934b578fda29444c489870a621bcc6068b5719312e361dd895e954306b45504a39947223e2561c89912d20c8c5898991132e2e043f0810b1586291c4b48323162626244c38531171a291c2d1800518c22a3c6864b8d971a303454f8a9518a214b46404ac396ce28644af8263175614b40408c81171e2e52628c8991322265c5c087e102162844650808117552a964a5893914a228d44c68989130e07c40f38aa503fa0d5c5a78c510dea274a547c98d1312153460a4d35932e264434f8d349687265c4c884cf0aea2d0a5f5c99713222faa5a0cb411a5927e64b4832316262c642538b6913f133de58c84a716d22c1c6488c2f100e26c467b48e992d20c8c5898c33165d2dfe403891b198224745bf4afd9322265c5c086cf118622a457e8bd711d234d60c08b42971f26444cb8b671a6a2e3a5f5c767102e2d0a61ac99313322d0e5558aa6916726ec3f08b31135e2914555498f931e265c5574d0986aa30da5bccb3516312ee64c085411795278e4f18bb899f733ec5dc491f923e2ee245ac8b516f234241c388b296f3265c29b8b79082a30d45a14b8f971e2ee2493c9271771337e45a8cde96cf2d9c5dc4c55916a31524e4c8b51391359e6b38bb89a4f349c5dc4995932a2ee2557c8b5155d2a9e5538bb8966322d459849af916a26ba656ca5b130a0e646564ae39486) (ReplayFast.packedGroup 6 0x2e7c5838bbd16d22794685875f094e19441688c5f16321c4c4dc4bd394662ebc5f284c7153e22bc4568a7117a52e564e48b19094d27264318b69160d218e4318b9e935b21945b48b0699cb33944d648dd91ba2f0c58088dd14662ebc5f28ce3176e2cec67689c9160233b446e8b19094e2da45838c91185e28cc5d78be519c62edc54f88c316aa2e546408903127629f431a882b13962ba45eb8c35114a261c5bf88ed149631bc1f18551173a2a3458d49c9957e2a7464089c91a322bdc54048dd94662ebc5f28ce3176e2a7c46e88fb11ba33b459d8a33175e2f946718c271392346454088bf1451309e67188dd167628cc5d78be5176e2a746818a33175e2f9457b8b0b160e32446178ced184e28cc5d78be5113e2cec5988bb7153e2f5c5e88ae114522d7c54b85bb04ba30d455589f1144633d44dc8a1f1396269c5b78a030e2621cc5928c8318de24e43af8ba7187a281464b48fb957e230c47d8a33175e2f9455f8ced16762edc54f8903139218d44158d1913962ba461a88ef14e22f4a47dc8fb161628cc5d78be51a2e27743af8ab493bb2c2c5198baf17ca345c44a8a9f176e33b45ca8d03160e27746488c2f14662ebc5f28bb7153e2d5467686351056272c5748c3500862dfc4dc890d00fa154456649dd99ea28a247dcbd7105633d45144b95918622a45ca88fb17a205ec47889cb18692a065198baf17ca227c5db8a9f15022f5c5708a290ada30d44e589dd0cda02344fb8ba695ef22fc5144c9795ee325a613ca33175e2f945db8a9f11862b845148c351446287c61389ca953b22cc54e88c1131d23765198baf17ca338c46e8d1910ce33ec6648b071a062edc54e88bf1451213e4158cf51451219e5198baf17ca2edc54f8abf16aa33ec433884f14ea28944548cdb154621aa512ca33175e2f945db8a9f157e230c5eb882b19ea28a2427cb0b14662ebc5f28bb7153e2afc4618d1717ae20ac67a8a2891bb22b44578a33175e2f9454f88dd19c6213c5198baf17ca227c5128a9f176e28a451188bf18222f5c034841f0ada329466c8d02909f2c1c4038ca891bb2afc2638a7117a5218646184c717ad28965148a9f14662ebc5f28bb7144a21845408cf5117e237444f884f13ed23764578a7111b9213e2b68bd693ef22fc67a889f17ae2f44263825d109e27da512c8ad116228943768be113f6304263ec26317552ebe5198ab5100e2494632826e91f7230c45480cd17ad27b66488b8290cb21945cf4a9d913e28540668ca1026e2f4244dcabf142a226c54e8cc9167625a443a8b9e96e72dcc4f68cc697771a7c5dd4973830223045e84c9b9822288c5144c99993225cc64d49839632129c5b48b07192124de3b38c3496372c6c64c4b0196022c2a6a4c4c717a9312e20b8c4a93672314513852f182531a60ed84c9127231a451a88331a9226ca51bca37130624da59dca33167526ee5c08c8511562e22557cb89165a32144d7892d155d2c2e4038b0a93df247448d89ee9723333466489df177933ee200833f19f5234644f896b17ae312e1738c3492db141c25c8cfa920728cc59d8c5712062f924bfc4a716d22c1a579c67d13021a4c4c88af31476247c21e839912fd2646519835515692e3e3398cd4979328cc4338b3b19be2f22677c52f19dd2ace51985eb156931be519813b18dd27ce52c8a3514a6296c4f949258bd624925e5c98102122ab45e54a2d900e012c5598a2c92d3338c4598017131d32b65198ab5195a119c47448ab83021a7c61a4a0393e222641318a1913be214c5018c2c974f288c38a85751821327e5d38c9e96ab2d5445548b392d222ca5d9cb8f176521d65d3887491ab264446a4c2796aa309a665c969199625b462588d1153e005c5a68b90972b2e9c5ca4897912e26ea473c99111cd2b865aa8ae097cb25a44684a03940626ea4e5c96d137529165d38a4499472e9c6514bc9974e2f2246ecb8f11b931ee63d89ba90a7214c4dd48c7918e26ea62ccc59137533c667889ba99eb33d44dd49b392d226ca52aca5513952d465d38b50959b25a45664c5792d2315a44ecba71139229e4538be499bf25a466f49f793ee26ea4b5cb5512d531564b48c54939325a44e449dd93ba26ea496c92d13752abe4b48aae996332c44dd4cef99de26ea5e3cbc711f52eee5d38bba959f2e9c5674c3f92d230fa4b7c96912dd238647089ba96d72dac47d4b3192d22cc2609cc4b137526be4b489ae975729545d549df94aa277a56acba715a9329e5d38ca6994b2e9c6524c1193223042650cba719412e764c88b9c96e7304c5b94be3971e2f8a5f0cc1317c12f7e4c88bde97bb26445ee4bd996aa2f625ebcb5517ad2f565c78bd497a72e3c5e94ae996aa2ba25e8cb5517a12b1652a8abf113e2b1445f8a28958b2b140c08a17199a33245de88e51422277a562cac5175e28a2562cbbd174e2afc5cf8a71158932a65d2886a956b2ad4514484f909e31f4654484f909e1fa442b4baf94aa2d5445283bb1422277c5d58abf03ee33345e88181142d23961dd8a2895bb113456e4c31982627f44fd8b7291f730c447d4b8192d2337c31f8b2c986b25a461a8b8117f12e265c4899911c925865d3896091cb25a459688e515562cc247dc80711f52e964338ba495472a8c5198d03175e2c9447c8943125528ce4c9899911d124ae4b48d03160e)))) (q (q (ReplayFast.packedGroup 6 0xc5c58f8b351062278c5158ced06d62d4c61a85fd0a52340c09c8bdc997f298465f4c1191662afc59e8ce31452288c5468a1904c6304467888af160222cc55f8b3d19c628a4511826318b218d46788a19151a30444738bdf118a2acc4c08adf1466100c18b8b35178e2c645e18b1f094e2cec67685f7166230d45768aab002e332c5218c80915f346449b8ced115e22c45e18ccd16262cd4426872d097a346c58f8595168230aa459cb0b151a2acc59e88dd152e22cc5858a2914662ad45468ab3167a23746718a97124a0ddc13781a916e229546778b3d19c628a45118a33156a2864131889918fa30445ef88e714e6205c54d8c3518be33b41308ca899df2c946778b3b19da22ec50a8a0f155922ee49b8b69094e2c645898a8d14aa2cf46718a2311ba30445ee88bb18262cf446e8ce3148a1f0c5564c13986a304c3368b350e5a12f44ea8b1f1a0617dc4a348b39a3219bc18b88b319da278c59a8b19094e2da45838b2519522e9447a8a6919d522ce5a988b314662fe45988b3d19c628a45118ab5130223741318b7311ce2aac3e88b5116e922ce5858a3317f22cf46718a97164a2ef45b484a716322cd42fe8d03116625a44c788c711352d4e5858b3d19c62a5c50a8a19164a17f46814aad9a06251e57189e4926f2cf46718817126d295659e8ce31446237454b8b07177a28641318a55182227941d18ae31a05235646a8529163d2cf65808b0b167a251c6818b07192230bc5568b53139226b454b8b25190225b468c8a33156a28a44308abf1132312c54f8baf17ca239445f8a0b17ae30b453286510ade145439389b9198e1c4c6858531171d312e5858a97167a251c6818b2516a627244d68b0718962c2c4308abf14522cf44a38d03160e32446178b53139226b454b8b2512da346451989fd14662ad455689250e4a2c5451d897714ca26424fecbe511ca22fc6168cc914ca33b44fe8a8511a1312e6488c2f0a62331c3938c2c90c328cc59e89471a0625b468c8861175e2f92430cb0b152e2c9445288e5160e21846258cc919d9251e514894718aa293c55d85971276327431c83a114f228cc23d8bcb17ca29c4687843d0bbe2fbc2ac8531151a2ab44b68d19123e22fc46f8a5b17e22a6c4cb88ad19da312c61a831d12d611cc470499794662ad44b68d19152e25dc4cb8ced189630d45f18bd5152202ec3148a85163e30645b54abb97de2ab462a8a33156a28a455d8a5b038e247c6878153001a31dc6294abb955a28cc55a8c55157632d4474494797de2ab45278c551466251c5f78a29157e121454b8a27160e2ef45b488e5094e33c45bc4a2792da346455f8a270a622a3440389ed195233b44ff8c4b1765251e5f289810212251c23d8af1169a32d44744af198aa2fbc4c08109128e09bc5b88af11466296c6878c3e97df28cc5568c55149e2fbc21e8ab50b462ccc5328cd504c2314a4b6cb0b167a2a5c4b68b250bfa340a4b6ca2912da29941e88a33155a1cdc5798be513fa34545168005195a28ea579caad12da28cc55a83d113022bcc4ba8cac93fb2ab445288e5117e277c4fe8a0519622fbc53e8c78932328cc55a899119aa028c599893f1622303a59eca33167a2ebc5f24b3d952e2cf455f8bbb11ca2ef453d8d191792201c4ff4a7b952e2eec4728bbd167a2afc40387c713da313c4ff4bbb952e2cf45dd8bbd14f633246764a7b967a2afc54b8a7b063a30d446f8ac494f72c2c53d8a971a2e22ac5e888bf14512eee5858abf14f62a5c68b8a1117562eec0fb8b9112e6271259ecaad1616230c53d8a971a2e287459e8aef13e228a45858a9711ca2ef45778a7b1a2e2e7c5858b3d15de239444a8b3b144231bc2538a97177a2a641e88ced164a2c6446188bd14f6345c5028a0914262fbc4f28cc7087a05742b78651157a342c56e89b9166a1c045298bd9008630d25cfc875173d27c65e88bd70dd220ac3808a2913e231ec62c8853196e27f40528ca111e232aa54ccb0b19da29ec54b8d17153234645148a27186a328c58e8b9e912b2a5c4728bbd19912bbe54b88ab19da2bbc4728bbd19912bbe4558ced152e2bbc5088bbd19912bbe58588ab19da29ec54b8d17172131be5858a7b152e345c4d689c916d22c1c5928c9111ca284461789df18592a5e49c8a33152e31bc55a875f14ca2bba54bc5a5100e314a54ecce3176e2a72581ca9f16062e025d9cc3501862eca677c8071951289e5138cee9577293c68784671575342e218871318bd2fbe5198ab514762fbc2338a5b11d12d4668a826e96e7226450c814918f928ae5158b7295772aec5f849d59792337c5a889d494a7060446348bd94522c2c62a8a33175e2f944b68d19117a28cc55a88dd0ed6294c68585a5100e314a45ecd1714662ebc5f28a9f117a21824b6c8dd03c2090c4744c5591ba31544b68b3a917b2c2c5198ab5175e2f9446e8a95117a2a5c4468895116a296425c89851346345c51a8a531a1616944838915100e313254bcb0114662ebc5f283bb152a2a7c4d984c7156a230c46e8bd9152e25844038bd3167633b450b8c55186a29644c28c8116a6010c4dc89870e2628d45298d0b0ebe24e42d282d118be241c3288c4d122227ca4b0ca9f14662ebc5f283bb152a26cc54f8a33175e2f9426388c317b22a5c55a88dd17a633b461a88f10086258456a8a051412) (ReplayFast.packedGroup 5 0x30dc1f18b03194a221c445888d1152225c61d8b2c98d3295c4858c689273201c5fc891d127220fc58988d9185e258c5c14939923a246c5808b19094e24e462985a5107e2c4c5b48c2f160e33044ff8c9f15da07c453289d292ff2c644bf89fe91b3246c46c8bb5094e34cc61749bb93762c0250eca1d16013396300872719c92c065808919186602542968b3c9867201c5fc8c331496314c2d2893919a2299464c4cd1923624746688c530b4a34340068c7118723194487897b12de22dc5af893914962974659801b13260d3c5318b87193a2f1c6428a71153e25741e786ed1a9130ce6198d2c99a3246c48e8abf1272314c2d28c71187231945258cd1121e299464c4993932626bc5954cd198a616942668a6519a1243e52b890f128228dc46d897912dd256e00b81391847308c598495d92ba256c6438c5718fd32965098c8119492b3e4548b31159e260c6524c818dca27fa4c1c18118452c4e589898291b32c4c46c4c33962630ca580cb1319022c0259ecb3d19f12f1e59e8bc699cb33945ca8bac976b2e545da4b1996262c62585cb2516152dae59e8b6a985b33945ca8c2c95db2bb45804963972a33944b14bf996262c2c58c84a716d22c924b1c5b3185930de61b8c8512c62fe24c9c99313322d9a4f6cb131632129c4f68b69160d21ee598899910f62aaa5cacb13172933966728b1396262cf61918b3d19c62a5c5198a2317ca2edc403889f19522ef450c88a51721227e44f8807167a338c5198a2317ca2edc54b8ced151a2d54461884f177a218c6488c2f012a27ba461cb0b1466288c5f28b3d19c6227c5db8a8d11862a5c68b8bd7105633d4514484f9466288c5f2889f11862cf46718bb7114a213c5eb489f900e2cf46718a3314462f945db8a97157e227c46e8ca9177a28645c848dd961628cc5118be5157e227c4038b3d19c62edc46e8a97167633b454e8a8d17a221944318c91185e21bc6298c2d0b2e2eac5928ab51a0626ac5718cf5117e27945708bd7141e326c61a8c8313952eae50c814917552f466768a8d157e227c59e8ce3176e2a5c5de8ab514322eac4d581f7117e2f42546cb3d19c615d42678c34956b28cc55a4a23944628cc55a8a8d1566098466a80a31622249266aca6519a9288e632826f1466249455a4a8d96162a3459e8ce3152e28a451188b3157e30445928bbd16d2129c58c8b131a322c2c54b8c11164a2da42538b1916262ef44598abf14522a3459e8ce3125a2cd44598abf167a338c4968a97182228cc55a892508f62ef446e8a17100e32a250bccbf142d2cd659a83cf106230c46648a2b19da1fec49b88d51869346668c84030cde)) (q (ReplayFast.packedGroup 3 0x314c5dc4a11960228444508874913b284444e8b00914f22844534cff98a633fa627cc4f160120fe1cd8b0093bf24e44508a1113bd314e629847a923b201c48e883e98a7201c62948a1927222845804a1192722844580493992722fe449c8b19094e31a45b48b0a97f32fe4580827113da284c629847b18ca25fc62786e5157e0d9448d8acf17122c0443d8b31127a26042a08ca716022a7c4ad8bb9030626ba653cca707522aac1098b47056207ec4b74b8993762e246538c850752308c46f88c713662abc5e38aff1036298a48dc91d123628745808a5718a620cc13889ed06ca11ec2d28c7112162c642538b69160e) (q (ReplayFast.packedGroup 2 0x26bc4dd8365189d26ee4dd8d0918a52c4e627893d12fe284454f8b13185e30b44ef8a9518a630dc5c08b00986f0d9461b4c4f989e2afc4bf8a11153e247441f88a716d6339449c4b6b96d627b467f87c71375313e4bf8c4f113a27b4138891c92ff201c4bf49ed900e27b248ec8d91239256e4ad8b0098a7) (ReplayFast.packedGroup 0 0x4bf8a11153e313c49e8b1312b6337c580495b92b6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2200040080062000000000000440000000040400000400000210 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2200040080062000000000000440000000040400000400000210 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have b2 : plus l z d 2 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 2 = true ↔ _s 1 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 1 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j13.mp) (eq.mp a))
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
  exact peel_all [4,9,34,58,66,102,106,157,161,162,175,186,201,205] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b4,b17,b29,b33,b51,b53,b78,b80,b81,b87,b93,b100,b102]) rfl
