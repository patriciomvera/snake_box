import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 67627817787491)) (leaf 58006419)) (.fork (leaf 4473317) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 112705378295877)) (leaf 14844816416771)) (.fork (leaf 583) (leaf 43433863553039)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 4555261)) (leaf 653)) (.fork (leaf 68727060930605) (leaf 54628696190))) (.fork (.fork (leaf 129207851573347) (leaf 5021748)) (.fork (leaf 55401045) (leaf 1049828770395719859609753681960))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 137996964618331)) (leaf 51944013910)) (.fork (leaf 106113677861009) (leaf 792339658304644129070137147424))) (.fork (.fork (leaf 122606218076303) (leaf 4506063)) (.fork (leaf 4424149) (leaf 128107668971721)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 66528305913909)) (leaf 85218258313243)) (.fork (leaf 4588027) (leaf 124808731320451))) (.fork (.fork (leaf 53017886822) (leaf 56711925)) (.fork (leaf 4587977) (leaf 66528037642341))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [104, 108, 116] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 15971647750865510403)) (leaf 123705863954577)) (.fork (leaf 42686259806) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 4563499) (leaf 1178595087991454503742496538716)) (.fork (leaf 101716973494325) (leaf 54712833)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 47380054034)) (leaf 250)) (.fork (leaf 439213826761) (leaf 4505987))) (.fork (.fork (leaf 4538769) (leaf 681)) (.fork (leaf 4407759) (leaf 4522495))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 35736342732825)) (leaf 138004616012003)) (.fork (leaf 4276565) (leaf 57252663))) (.fork (.fork (leaf 140204578889951) (leaf 99513654550581)) (.fork (leaf 1129071441495703231432567619656) (leaf 132506789388489)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 127005338427527)) (leaf 455590388467)) (.fork (leaf 105015642808479) (leaf 85218258280459))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 4555183)) (.fork (leaf 98416693764227) (leaf 14844950634499))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 445120127705)) (leaf 1005271996146377638875499642902)) (.fork (leaf 469013799703) (leaf 18143619719177))) (.fork (.fork (.fork (leaf 4506097) (leaf 4473257)) (leaf 72018749874179)) (.fork (leaf 58384761) (leaf 132504104607917)))) (.fork (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 138005287166179)) (leaf 4596271)) (.fork (leaf 693292364427837485998026178580) (leaf 827006209981051255601953849358))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 1064700371882245078263190896686)) (.fork (leaf 1064700371365736244199323451438) (leaf 4588003))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 97318389293101)) (leaf 53330676293649)) (.fork (leaf 127008828317795) (leaf 24740957921293))) (.fork (.fork (leaf 106115691307167) (leaf 1183547452611514839356069757022)) (.fork (leaf 713101822022495500225963294736) (leaf 478275953455)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 51129505521691)) (leaf 53331750412365)) (.fork (leaf 1228113899115946189564484649072) (leaf 432904823479))) (.fork (.fork (leaf 4424177) (leaf 70927023825007)) (.fork (leaf 137997233119347) (leaf 123705863954585))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 67, 91, 107, 11] (by decide)) (by decide +kernel))⟩,⟨(incC true 25 50 7 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 32, 80] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 4563499)) (leaf 45631544647683)) (.fork (leaf 96214716899367) (leaf 64328208916533))) (.fork (.fork (leaf 4588005) (leaf 1064700371882249584611865968782)) (.fork (leaf 136905372803273) (leaf 4440541)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 1158785629363652716749034913876)) (leaf 452368769771)) (.fork (leaf 4432411) (leaf 132506252353681))) (.fork (.fork (leaf 70926889525313) (leaf 43085619283)) (.fork (leaf 53778831) (leaf 140204444672215))))) (.fork (.fork (.fork (.fork (.fork (leaf 65425170161703) (leaf 106115557138605)) (leaf 4407799)) (.fork (leaf 1079557465668652625655670014100) (leaf 54319569))) (.fork (.fork (leaf 94018647187587) (leaf 1247920940039705221737177612408)) (.fork (leaf 114912858284177) (leaf 140203773255855)))) (.fork (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 871577492225609516479219892256)) (leaf 470758843163)) (.fork (leaf 16079734143533146123) (leaf 136905775440055))) (.fork (.fork (leaf 54663675) (leaf 114912858316945)) (.fork (leaf 119307280490633) (leaf 114912724066501))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 68, 108] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 16084304263614980227)) (leaf 69827243532351)) (.fork (leaf 92918464454791) (leaf 44025258081))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 4456849)) (leaf 4522465)) (.fork (leaf 48856629288) (leaf 1138976170883411369896697168012)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 140202699514015)) (leaf 53332689952847)) (.fork (leaf 58022805) (leaf 43354087511))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 18143888220177)) (.fork (leaf 434515632827) (leaf 139105067032699))))) (.fork (.fork (.fork (.fork (.fork (leaf 1267728283010415679234809266304) (leaf 72018481422339)) (leaf 663578176264681548157429039108)) (.fork (leaf 140203907735727) (leaf 121510599237781))) (.fork (.fork (leaf 62125695672337) (leaf 15976151900248694787)) (.fork (leaf 455456154355) (leaf 2698708711537573147103288501221146424141955106)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 4276569)) (leaf 671)) (.fork (leaf 110511187435657) (leaf 134702322327605))) (.fork (.fork (leaf 31339772813353) (leaf 4358465)) (.fork (leaf 129208120270947) (leaf 66524279136309))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 6 [5, 8, 2, 14, 38, 70] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 74] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (leavePort h 48 (sub (by decide)) [50, 51, 53, 57, 33, 17, 114, 115, 117, 121, 97, 81] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211063) (leaf 30239724216359)) (leaf 955748349207967563039883952259)) (.fork (leaf 4489679) (leaf 4522489))) (.fork (.fork (leaf 97318390046765) (leaf 121510062301261)) (.fork (leaf 1223161534459014884902752075886) (leaf 95118829920301)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 132506252353737)) (leaf 1153833264669796396540917596242)) (.fork (leaf 22541129293829) (leaf 47782756376))) (.fork (.fork (leaf 109411004637315) (leaf 4522493)) (.fork (leaf 141304358985975) (leaf 56154801))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276549) (leaf 62125695688749)) (leaf 1188499817268446144018875940960)) (.fork (leaf 688339998553290462583100424198) (leaf 4587991))) (.fork (.fork (leaf 106115288719541) (leaf 57731139264581)) (.fork (leaf 80814775779332) (leaf 57809787)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 70926889590881)) (leaf 53582199)) (.fork (leaf 11545476112387) (leaf 4292961))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4571545)) (.fork (leaf 52822711) (leaf 141303956299993))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 1 2 1 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 58219437)) (leaf 114912455172233)) (.fork (leaf 4473321) (leaf 91818415939715))) (.fork (.fork (leaf 67626072629275) (leaf 4506085)) (.fork (leaf 4555201) (leaf 4424137)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 99509896421429)) (leaf 990414901474535384244131266576)) (.fork (leaf 641) (leaf 4440499))) (.fork (.fork (leaf 4571585) (leaf 62129722466349)) (.fork (leaf 139100905971885) (leaf 911196409186092210183895384112))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 5021876)) (leaf 469282267927)) (.fork (leaf 1247920940039705221736103870584) (leaf 53188935))) (.fork (.fork (leaf 62127843418129) (leaf 123705863905425)) (.fork (leaf 106114751783085) (leaf 70927023743041)))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 4260113)) (leaf 4440493)) (.fork (leaf 76425118900227) (leaf 131404458745903))) (.fork (.fork (leaf 132503030849709) (leaf 53401953)) (.fork (leaf 4227413) (leaf 4374835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 64328745918563)) (leaf 58384685)) (.fork (leaf 53795217) (leaf 97318524526737))) (.fork (.fork (leaf 110511187370119) (leaf 56351433)) (.fork (leaf 35738356211759) (leaf 53332555735117)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 4292877)) (leaf 911196409186092209084383756336)) (.fork (leaf 129207986053219) (leaf 4243797))) (.fork (.fork (leaf 44964896879) (leaf 68725987057741)) (.fork (leaf 57645927) (leaf 1257824460501553204927940493436))))) (.fork (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 443777786579)) (leaf 136905372803301)) (.fork (leaf 66526426865689) (leaf 476665144109))) (.fork (.fork (leaf 4571523) (leaf 125907840344261)) (.fork (leaf 134705007239381) (leaf 133605898084451)))) (.fork (.fork (.fork (.fork (leaf 96211495673899) (leaf 473711993635)) (leaf 1129071441495734758279361364040)) (.fork (leaf 112711552868493) (leaf 4465183))) (.fork (.fork (leaf 130303739125805) (leaf 37933755179011)) (.fork (leaf 87420906365063) (leaf 625))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(monoC true 6 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 141304224686305)) (leaf 4440573)) (.fork (leaf 42334217707533) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 42817151055) (leaf 55531042086981)) (leaf 46440415236)) (.fork (leaf 56908557) (leaf 42951385169)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 643)) (leaf 53942691)) (.fork (leaf 45636067449) (leaf 55810695))) (.fork (.fork (leaf 4374827) (leaf 4473223)) (.fork (leaf 615) (leaf 26))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 1049843277800703140339202981928)) (leaf 87421443301511)) (.fork (leaf 575) (leaf 58384657))) (.fork (.fork (leaf 4407727) (leaf 96218610196615)) (.fork (leaf 52883652708) (leaf 4522393)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 4489631)) (leaf 136901614280857)) (.fork (leaf 95117218521101) (leaf 116008879808643))) (.fork (.fork (leaf 55614063) (leaf 4276579)) (.fork (leaf 46732801122309) (leaf 127008828350631))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 649)) (leaf 53332555767885)) (.fork (leaf 113811198697607) (leaf 451160662759))) (.fork (.fork (leaf 132505178579145) (leaf 435857973953)) (.fork (leaf 138003407855771) (leaf 137997233135739)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 54843921)) (leaf 139105067163771)) (.fork (leaf 4588017) (leaf 112705109844037))) (.fork (.fork (leaf 40132468775) (leaf 62128917192783)) (.fork (leaf 99517413531813) (leaf 70926621089889))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 1064700371882249584611597336622)) (leaf 461765157637)) (.fork (leaf 95115071037453) (leaf 141304224751857))) (.fork (.fork (leaf 70927023808577) (leaf 132507191861423)) (.fork (leaf 132507057627309) (leaf 101717107974297)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 53332287348761)) (leaf 1084509830362490931463398277174)) (.fork (leaf 100617059360903) (leaf 62129722662957))) (.fork (.fork (leaf 56548065) (leaf 80823165411331)) (.fork (leaf 139103322218701) (leaf 4538849))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 53331750395921)) (leaf 35737953542169)) (.fork (leaf 141304224751841) (leaf 39192829977))) (.fork (.fork (leaf 470893077275) (leaf 4309293)) (.fork (leaf 4555177) (leaf 123709622395033)))) (.fork (.fork (.fork (.fork (leaf 4276519) (leaf 22541666164741)) (leaf 56892171)) (.fork (leaf 66527500738601) (leaf 472235418401))) (.fork (.fork (leaf 95111044505613) (leaf 26941189365777)) (.fork (leaf 35737416605737) (leaf 40266702889))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 23641312026627)) (leaf 822024830477183337389646970892)) (.fork (leaf 4292907) (leaf 41743278143))) (.fork (.fork (leaf 54352341) (leaf 440690401997)) (.fork (leaf 1228113899115955198964373258352) (leaf 48934106603545)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 132507057823917)) (leaf 473980461859)) (.fork (leaf 4506031) (leaf 112706183602245))) (.fork (.fork (leaf 57465681) (leaf 42414448713)) (.fork (leaf 58384717) (leaf 97318390276241))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 6 (by decide)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨(endC h 37 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 56875785)) (leaf 4588001)) (.fork (leaf 4473239) (leaf 470624609051))) (.fork (.fork (leaf 42334217805837) (leaf 35737416605713)) (.fork (leaf 871577492225609516479488393248) (leaf 53385567)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 135805726941411)) (leaf 123709890928845)) (.fork (leaf 29138736029701) (leaf 58384719))) (.fork (.fork (leaf 136901614280873) (leaf 53746059)) (.fork (leaf 4506061) (leaf 76424849481731))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 46173003905)) (leaf 96214716899343)) (.fork (leaf 911196409186092210184164016208) (leaf 62127843418185))) (.fork (.fork (leaf 25841275035655) (leaf 172)) (.fork (leaf 103915460059181) (leaf 1109252612881106658073752371264)))) (.fork (.fork (.fork (.fork (leaf 140204444672183) (leaf 33538661785629)) (leaf 67626341195803)) (.fork (leaf 136901614297269) (leaf 475188568873))) (.fork (.fork (leaf 136905775554777) (leaf 127005875364007)) (.fork (leaf 4260193) (leaf 454113813233))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 673482905652448238364382052364)) (leaf 62129454227497)) (.fork (leaf 53330676293661) (leaf 926053502972490749277473914934))) (.fork (.fork (.fork (leaf 4325665) (leaf 841863304062557166928214392852)) (leaf 4301323)) (.fork (leaf 4497955) (leaf 123708011454623)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 4440525)) (leaf 1030033819615609697566438064160)) (.fork (leaf 4489725) (leaf 29140078338053))) (.fork (.fork (leaf 122) (leaf 467805692693)) (.fork (leaf 122606352326811) (leaf 50064736314))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 4342101)) (leaf 110512261111943)) (.fork (leaf 64328477483107) (leaf 4440469))) (.fork (.fork (leaf 4456857) (leaf 55827081)) (.fork (leaf 35737953558581) (leaf 123709085573325)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 99517815234611)) (leaf 1143928535577245169356555534414)) (.fork (leaf 121509793800269) (leaf 4972590))) (.fork (.fork (leaf 4227361) (leaf 141304224768245)) (.fork (leaf 4210987) (leaf 1138976170440675999679115264076))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 51, 27, 123] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 139104664461493)) (leaf 906244044492244896076461097006)) (.fork (leaf 58203051) (leaf 58384765))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 57269049)) (.fork (leaf 4432411) (leaf 100615985504407)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 58384705)) (leaf 4555235)) (.fork (leaf 4522497) (leaf 54893079))) (.fork (.fork (leaf 4407791) (leaf 4506087)) (.fork (leaf 136905372803303) (leaf 443375084243))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 68726792429613)) (leaf 114912858317001)) (.fork (leaf 50601672770) (leaf 56335047))) (.fork (.fork (leaf 43756789853) (leaf 55024167)) (.fork (leaf 4424161) (leaf 762606125262424593148619816980)))) (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 136904835899561)) (leaf 4456945)) (.fork (leaf 85214097530891) (leaf 96216999387271))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 1188499817268455153417690808416)) (.fork (leaf 57088803) (leaf 4440571))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 55 [53, 51, 63, 39, 23, 119] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(endC h 61 true (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 96211495673871)) (leaf 1138976170883411369896697167948)) (.fork (leaf 106115691372719) (leaf 47830433718279))) (.fork (.fork (leaf 28039358603267) (leaf 24740957888517)) (.fork (leaf 4473315) (leaf 29139004497941)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 140203907735783)) (leaf 4456953)) (.fork (leaf 122609976598687) (leaf 38521659407))) (.fork (.fork (leaf 55531042021381) (leaf 1010224360840251973481186525208)) (.fork (leaf 96217938911367) (leaf 57072417))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 4505991)) (leaf 141304224555201)) (.fork (leaf 58384725) (leaf 4334095))) (.fork (.fork (leaf 100616656707719) (leaf 68725718491165)) (.fork (leaf 123709622493385) (leaf 119311441666247)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 54499815)) (leaf 69827243728959)) (.fork (leaf 4538777) (leaf 26941189365801))) (.fork (.fork (leaf 107211712913411) (leaf 4243789)) (.fork (leaf 4440531) (leaf 107212249784323))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 990414902064898750246649167888)) (leaf 4522491)) (.fork (leaf 4587981) (leaf 62129856700463))) (.fork (.fork (leaf 53330676293657) (leaf 113811198828687)) (.fork (leaf 473846227747) (leaf 70926620958809)))) (.fork (.fork (.fork (.fork (leaf 4260207) (leaf 110512261243017)) (leaf 96218475782191)) (.fork (leaf 137997098901619) (leaf 95115071168557))) (.fork (.fork (leaf 4440533) (leaf 4440451)) (.fork (leaf 99509627953173) (leaf 69827243663455))))) (.fork (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 58039191)) (leaf 101717107974313)) (.fork (leaf 35737416622125) (leaf 141304358985967))) (.fork (.fork (leaf 140203773452463) (leaf 452771472107)) (.fork (leaf 4210967) (leaf 451026428647)))) (.fork (.fork (.fork (.fork (leaf 69827243663423) (leaf 585)) (leaf 87421577486363)) (.fork (leaf 473577759523) (leaf 53689057392))) (.fork (.fork (leaf 4292909) (leaf 70926889590897)) (.fork (leaf 1143928535060736335292688089166) (leaf 53221707))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 469148033815)) (leaf 846815667870933741150711365654)) (.fork (leaf 4473237) (leaf 55990941))) (.fork (.fork (.fork (leaf 455724622579) (leaf 4489665)) (leaf 125909315919971)) (.fork (leaf 101716972740661) (leaf 1084492905179650891422031331382)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 135804250415303)) (leaf 111610833232003)) (.fork (leaf 56187573) (leaf 132506789404873))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 139103053717709)) (.fork (leaf 24740152582149) (leaf 58384753))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 1247920940039705221737177874552)) (leaf 131407277777123)) (.fork (leaf 57662313) (leaf 4456929))) (.fork (.fork (leaf 57285435) (leaf 62128917192781)) (.fork (leaf 69827243729007) (leaf 138004750229731)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 1228113899115955198962762645616)) (leaf 132506789159081)) (.fork (leaf 118208171548823) (leaf 50467438656))) (.fork (.fork (leaf 135805190037703) (leaf 46732801155093)) (.fork (leaf 132507192058031) (leaf 53286355050))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 136904835915945)) (leaf 106114751766673)) (.fork (leaf 70927023349823) (leaf 4424081))) (.fork (.fork (leaf 54696447) (leaf 110510650499207)) (.fork (leaf 593) (leaf 132506252353741)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 125909316690019)) (leaf 841863303177095435342177665044)) (.fork (leaf 123709890896077) (leaf 1134023806189564056888371396682))) (.fork (.fork (leaf 134702591025205) (leaf 96217938927759)) (.fork (leaf 135805189939383) (leaf 1163730740281207899548793618518))))) (.fork (.fork (.fork (.fork (.fork (leaf 95119232770093) (leaf 88521357615247)) (leaf 4473241)) (.fork (leaf 140204578660475) (leaf 851768033450251791294456725528))) (.fork (.fork (leaf 96214717030447) (leaf 4538755)) (.fork (leaf 69826572574767) (leaf 55974555)))) (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 7129)) (leaf 25839664226311)) (.fork (leaf 132505178595533) (leaf 119311039013063))) (.fork (.fork (leaf 130307497500845) (leaf 757673105447744466510940487698)) (.fork (leaf 40669405231) (leaf 46574649350))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 22 (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 4538831)) (leaf 639)) (.fork (leaf 1064685864255900868649226977326) (leaf 134702322573365))) (.fork (.fork (leaf 106113677910161) (leaf 4407803)) (.fork (leaf 130) (leaf 68725987057749)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 57629541)) (leaf 131407143362735)) (.fork (leaf 127007083520135) (leaf 139104933028021))) (.fork (.fork (leaf 139105067229307) (leaf 141304358969537)) (.fork (leaf 141304358772929) (leaf 85222151577731))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 125908377215173)) (leaf 67627683438675)) (.fork (leaf 990414902064898750246514917392) (leaf 4555189))) (.fork (.fork (leaf 4325695) (leaf 85221614641283)) (.fork (leaf 68727329169461) (leaf 7147429601283)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 1129071441495734758279226654792)) (leaf 140204444672231)) (.fork (leaf 4407711) (leaf 911196409186092210184164016176))) (.fork (.fork (leaf 88521357598865) (leaf 100615582834823)) (.fork (leaf 1247920940039705215139034103928) (leaf 22541666164743))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 4407755)) (leaf 46843117578)) (.fork (leaf 132506789404841) (leaf 1228113899115955198964373520496))) (.fork (.fork (leaf 55450203) (leaf 141304224751809)) (.fork (leaf 101716973658265) (leaf 92919001391241)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 70927023824991)) (leaf 599)) (.fork (leaf 4456905) (leaf 1247918824308831417896466317432))) (.fork (.fork (leaf 136905372803241) (leaf 66524279119913)) (.fork (leaf 29140078370853) (leaf 57990033))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 4366867)) (leaf 58383297)) (.fork (leaf 53008689) (leaf 4456911))) (.fork (.fork (leaf 53926305) (leaf 58384727)) (.fork (leaf 72019286728707) (leaf 466060649233)))) (.fork (.fork (.fork (.fork (leaf 44535523155985) (leaf 657)) (leaf 106114751766697)) (.fork (leaf 132506789388457) (leaf 4571553))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 62128917192721)) (.fork (leaf 56171187) (leaf 4555237))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(monoC true 2 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(endC h 42 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 461630923525)) (leaf 127008023060679)) (.fork (leaf 53205321) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 53598585) (leaf 140204577906811)) (leaf 54680061)) (.fork (leaf 55073325) (leaf 4555249)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 53762445)) (leaf 134705544077493)) (.fork (leaf 53332690018391) (leaf 440556167885))) (.fork (.fork (leaf 58384741) (leaf 88521357615255)) (.fork (leaf 35736342732817) (leaf 124807791796355))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 97318390292525)) (leaf 629)) (.fork (leaf 99515801968661) (leaf 4440549))) (.fork (.fork (leaf 16079800114231795843) (leaf 136904835915977)) (.fork (leaf 635) (leaf 1188499817268455151218130681952)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 141303419248833)) (leaf 69823350956087)) (.fork (leaf 437334549187) (leaf 69825498701903))) (.fork (.fork (leaf 53565813) (leaf 132505178579089)) (.fork (leaf 54876693) (leaf 438945358537))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(monoC true 13 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(incC true 5 11 3 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 827006209981051255601953849414)) (leaf 136904835801289)) (.fork (leaf 100617059377319) (leaf 4456873))) (.fork (.fork (leaf 4489723) (leaf 122606218076311)) (.fork (leaf 105015105871919) (leaf 1158785629216065251710269030484)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 137997098901595)) (leaf 4596271)) (.fork (leaf 132503030833297) (leaf 133606166782051))) (.fork (.fork (leaf 112706183635021) (leaf 4235779)) (.fork (leaf 54494462076) (leaf 45099130993))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 128107668906183)) (leaf 445254361817)) (.fork (leaf 117111747322053) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 70925010280529) (leaf 990414902064898750246649135120)) (.fork (leaf 792339658304644129070137081888) (leaf 39058595863)))) (.fork (.fork (.fork (.fork (leaf 673) (leaf 85218258296859)) (leaf 1138976170883411369896696709196)) (.fork (leaf 70927023611969) (leaf 679))) (.fork (.fork (leaf 7194383321030331514884) (leaf 133)) (.fork (leaf 911196408632676376074215096368) (leaf 72019286745091))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 53332287348821)) (leaf 439079592649)) (.fork (leaf 1010214688548219814063071363096) (leaf 466194883345))) (.fork (.fork (leaf 136903762026649) (leaf 55433817)) (.fork (leaf 55530505150469) (leaf 56695539)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 4506057)) (leaf 55056939)) (.fork (leaf 31339638497305) (leaf 51132995575837))) (.fork (.fork (leaf 49796268086) (leaf 1208304440598833875863278518376)) (.fork (leaf 5014110) (leaf 112705378295821))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 34638307581975)) (leaf 4456879)) (.fork (leaf 1049843277800734667185862017064) (leaf 53328528777233))) (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 472369652513)) (.fork (leaf 1267728283084202655529647472768) (leaf 85214097530899)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 1105924)) (leaf 4473301)) (.fork (leaf 138004481728715) (leaf 141304358969585))) (.fork (.fork (leaf 67626206978075) (leaf 66528306044981)) (.fork (leaf 140204578857083) (leaf 119311307448473))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(monoC true 15 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 11] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 133606435217507)) (leaf 130304007577645)) (.fork (leaf 55528894341157) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 435992208065) (leaf 5218911)) (.fork (leaf 141302345244833) (leaf 1025081454921766890906921844766)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 633)) (leaf 112707257376845)) (.fork (leaf 123709085556881) (leaf 140204578791547))) (.fork (.fork (leaf 96210421899303) (leaf 136903761928345)) (.fork (leaf 569) (leaf 4522453))))) (.fork (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 53331750412305)) (leaf 55958169)) (.fork (leaf 141304358969569) (leaf 96218744414351))) (.fork (.fork (leaf 4440523) (leaf 117110136316053)) (.fork (leaf 940910596906454227163330347068) (leaf 990405230067978467210733617168)))) (.fork (.fork (.fork (.fork (leaf 4538837) (leaf 103916265447477)) (leaf 139104127393965)) (.fork (leaf 53959077) (leaf 118210990497927))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 66526963769431)) (.fork (leaf 443509318355) (leaf 92919001325703))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 62126769446957)) (leaf 4587989)) (.fork (leaf 623) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 4407779)) (leaf 792339655980340863884071403552)) (.fork (leaf 4424129) (leaf 66524816023605)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 66524279119897)) (leaf 926053502972486242928262037558)) (.fork (leaf 443643552467) (leaf 4473271))) (.fork (.fork (leaf 4424185) (leaf 53002939)) (.fork (leaf 4571527) (leaf 841863304062557166928214507588))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 58384737)) (leaf 454248047345)) (.fork (leaf 4530727) (leaf 95119232573485))) (.fork (.fork (leaf 141304224686273) (leaf 476799378221)) (.fork (leaf 100615985488007) (leaf 140200686117023)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 57432909)) (leaf 871577492225609516479488393296)) (.fork (leaf 631) (leaf 452637237995))) (.fork (.fork (leaf 42682916941) (leaf 47245819920)) (.fork (leaf 4391267) (leaf 55630449))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 51, 43, 27, 123] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025212121) (leaf 85221748859011)) (leaf 136904298930377)) (.fork (leaf 444985893593) (leaf 139105066262651))) (.fork (.fork (leaf 58384681) (leaf 35736342700049)) (.fork (leaf 70926084153425) (leaf 72019286777859)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 737863646672391243276268879882)) (leaf 95115071070253)) (.fork (leaf 57613155) (leaf 59930430972003))) (.fork (.fork (leaf 138003407790235) (leaf 475322802985)) (.fork (leaf 58186665) (leaf 136904835670185))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 141304358904033)) (leaf 140200686117039)) (.fork (leaf 70926889607261) (leaf 26941055115281))) (.fork (.fork (leaf 128108608430249) (leaf 1109271653573446052925511303232)) (.fork (leaf 56531679) (leaf 43891023967)))) (.fork (.fork (.fork (.fork (leaf 119310502125765) (leaf 1262776220732490710621275799678)) (leaf 5218380)) (.fork (leaf 58399683) (leaf 460154348287))) (.fork (.fork (leaf 4374801) (leaf 138004481728683)) (.fork (leaf 965653078595662189055595044870) (leaf 123709085556937))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(incC true 19 38 7 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 127005338443943)) (leaf 140202833862815)) (.fork (leaf 62125695672361) (leaf 134702322065461))) (.fork (.fork (leaf 132503030833321) (leaf 4268551)) (.fork (leaf 140204713140347) (leaf 4407683)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 53332555702301)) (leaf 1109271653573455062324326301760)) (.fork (leaf 53823291506) (leaf 22541666230281))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 4456919)) (.fork (leaf 68726792233005) (leaf 52642485))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 4440501)) (leaf 122608365592731)) (.fork (leaf 137997233119323) (leaf 84122371432583))) (.fork (.fork (leaf 4587983) (leaf 136905641074869)) (.fork (leaf 57449295) (leaf 140204578824415)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 56515293)) (leaf 74225826193411)) (.fork (leaf 141303956250817) (leaf 467671458581))) (.fork (.fork (leaf 22541129293831) (leaf 110512261177481)) (.fork (leaf 98) (leaf 67626072694811))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 1109271653573455062323789299776)) (leaf 114912724066449)) (.fork (leaf 647) (leaf 13745036271623))) (.fork (.fork (leaf 42145980485) (leaf 119311441764553)) (.fork (leaf 665) (leaf 67627683438643)))) (.fork (.fork (.fork (.fork (leaf 38118957065) (leaf 118207768879239)) (leaf 112713566560333)) (.fork (leaf 4325697) (leaf 226))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 4424141)) (.fork (leaf 138005018599603) (leaf 4489645))))) (.fork (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 141302345474265)) (leaf 70927023743073)) (.fork (leaf 131403384741935) (leaf 125906229502117))) (.fork (.fork (leaf 139104664330421) (leaf 742796666782183246296282071052)) (.fork (leaf 138004481663099) (leaf 881482221023039860632889884708)))) (.fork (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 53975463)) (leaf 136903762026697)) (.fork (leaf 655) (leaf 4571565))) (.fork (.fork (leaf 58384665) (leaf 478410187567)) (.fork (leaf 45501833335) (leaf 42334217674757))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 11 true (by decide)),(incC true 31 62 11 (by decide +kernel))⟩,⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 2163392811492445440261135065858036871672676356)) (leaf 4407783)) (.fork (leaf 105014032031895) (leaf 57826173))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 4555257)) (leaf 58384669)) (.fork (leaf 4424105) (leaf 13745036271621)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 69827109511223)) (leaf 99513654485013)) (.fork (leaf 96214716899371) (leaf 4538829))) (.fork (.fork (leaf 4571561) (leaf 8246941245443)) (.fork (leaf 39033266823171) (leaf 802244385921482852506127581188))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 138005018534011)) (leaf 436126442177)) (.fork (leaf 48051224604) (leaf 55417431))) (.fork (.fork (leaf 56367819) (leaf 43488321625)) (.fork (leaf 437603017411) (leaf 127004935774343)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 119311441666201)) (leaf 4391287)) (.fork (leaf 68727597867061) (leaf 4407687))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 1158778375661147563935220793428)) (.fork (leaf 132505178546321) (leaf 4489713))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 2, 98] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(monoC true 20 8 (by decide)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 577)) (leaf 120407194820635)) (.fork (leaf 131403384971431) (leaf 70925010083873))) (.fork (.fork (leaf 51809779796) (leaf 39033669476355)) (.fork (leaf 70926889525345) (leaf 42280214599)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 141304224768237)) (leaf 4571537)) (.fork (leaf 136904298930329) (leaf 4243755))) (.fork (.fork (leaf 57056031) (leaf 55777923)) (.fork (leaf 645) (leaf 62127843434573))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 1010224360840251973481320742936)) (leaf 931005867666333555936184696888)) (.fork (leaf 14844279480323) (leaf 5014111))) (.fork (.fork (leaf 4407775) (leaf 4309291)) (.fork (leaf 54532587) (leaf 78624276406403)))) (.fork (.fork (.fork (.fork (leaf 727958917284660587363893002246) (leaf 106115288703129)) (leaf 106113677910169)) (.fork (leaf 70926621089897) (leaf 1143923699357457876775989264462))) (.fork (.fork (leaf 4489697) (leaf 54483429)) (.fork (leaf 70926620958785) (leaf 4358445))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 119] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(monoC true 17 5 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 3, 51, 83] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 70927023808609)) (leaf 4530727)) (.fork (leaf 124802288099427) (leaf 4456897))) (.fork (.fork (leaf 4227393) (leaf 41877512257)) (.fork (leaf 4506001) (leaf 127008962797667)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 29139004465157)) (leaf 1049843277800734667185996464168)) (.fork (leaf 128106594902153) (leaf 99513654517813))) (.fork (.fork (leaf 4506083) (leaf 460288582399)) (.fork (leaf 54303183) (leaf 66526963769429))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 53025075)) (leaf 123709622509769)) (.fork (leaf 44) (leaf 87421577519247))) (.fork (.fork (leaf 476933612333) (leaf 38655893521)) (.fork (leaf 80823433846787) (leaf 16084238292916330507)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 931005867666333557036501762104)) (leaf 118211393167559)) (.fork (leaf 53331750035473) (leaf 70926084087873))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 1228113899115955196763739390064)) (.fork (leaf 124808194449539) (leaf 87421577420827))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 55040553)) (leaf 1158785629363639204299945443412)) (.fork (leaf 136905641205941) (leaf 463107498759))) (.fork (.fork (leaf 67627952005219) (leaf 54335955)) (.fork (leaf 1059748007188411278803332268172) (leaf 141303956250849)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 437468783299)) (leaf 70926889394241)) (.fork (leaf 58384693) (leaf 4473299))) (.fork (.fork (leaf 69827243728991) (leaf 4473289)) (.fork (leaf 4497955) (leaf 127007486189767))))) (.fork (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 4211031)) (leaf 53332287299617)) (.fork (leaf 4407767) (leaf 1124119076801887445271303995462))) (.fork (.fork (leaf 48453926946) (leaf 14844413698051)) (.fork (leaf 4309317) (leaf 4473337)))) (.fork (.fork (.fork (.fork (leaf 113812943986823) (leaf 138003542139035)) (leaf 463241732871)) (.fork (leaf 99517816021045) (leaf 455858856691))) (.fork (.fork (leaf 51407077454) (leaf 4407751)) (.fork (leaf 136905775440087) (leaf 53328528744465))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2ae257fcab711322ae257ecab7119a2ae257dcab70476097a57ccab70d1a097a4afc95f156d2bde55b824b15712bd61e28ab695e7030455b4af1913e2ada577c5c3156d2bb615a8ab695d71c7455b4ae995721ccc199877b0b3a2b9e0078ae5861a118a554caa9154a238c01584d505120a5c116815f0bee2aba571c6df156e26144c08aba957f29643e185c1092a2b6c52d8a55149e13c41dc8ad3051200ac19e8243052e04544c78345157e070256dc79d14aa2b6a570c2370d1228f452087a295bf08440e04add8f3a2b6e40181c095a72a9447189b9136a08b40af85f715592b664ab8ad912a62b4c1274ad993f2228256bcaa30f2e236c4ac895700aa0da43f1843311421b441a787fd07112b5647b89530aaa093a496c92d03e52b4e17d868b09d222fc4fd820b159d2b46417855f04a52b3e42f8acf122624543f1843300ea0fa2567caa30f2e036c36880750fc624642194ab3954a238c116815f0bee2ac2566cac5159a121444584e901562aca566cac5090a02ac4a8824e959716d4562c1cb15931cd4105885f158e2b2448a891915892b2656482730cb21cd4165820b114201d44ec84329593036c1f487971546244c3f189d313aa10cc450858705961962563c91712362b1646d8aa30fc62b0e368879695830a2419e83b8957f116436b4abd871210ca559cab313f622fc219820b00e92aee10680569573216455a4ab78b022ad6337839a956727e4127894f11412ac65418a89075626c43404aaf936626dc556c3ab15021a02555caab14ae1f0a555c29713661f0c54283aa955321f4553c819154b238c1734aa38bd61412550c75709412a7e0b084a0953b19f42504a9b8752128254cc02f09412a5e45784a0952b17342504a9383f61282548c4a106ee0632547c4a1109e0632546c4a104c60632545c4a10d760632544c4a107b60632543c4a10f120632542c4a1094a0632541c4a103260632540c4a1062e063253fc4a1076e1ada53ec4a1015e1ada53dc4a111221ada53cc4fb0ae929de0f1857494eb0d942ba4a7380a215d2538c8d50ae929be35b85e7094129b635b82db094129ae35b8743094129a635b84610941299e3e286b694cb070c35b4a6380661ada530c8b50d6d297e22186b694bb188435b4a5b8d6e1de41eb4a598d6e06041eb4a578d6e20ec1eb4a558d6e09441eb4a538d6e1aac1eb4a518d6e0f241eb4a4f8d6e228c1eb4a4d8d6e0ae41eb4a4b8d6e1c7c1eb4a498942069c0664a4789420c940664a45894200540664a43894223fc0664a418d6e1b041894a3f8d6e0f7c1894a3d8d6e03441894a3b8d6e1e2c1894a3990e215d251bc2ab0ae928d638885749467108c2ba4a31822e15d2517c7d50ae928b62798574945707642ba4a298c7215d2513c3590ae92896023857494470cfc2ba4a218aea00b412f4a1f8aea1ca412f4a1d8aea10ec12f4a1b8aea04a412f4a198aea07e412f4a178aea191c12f4a158aea0dd412f4a138aea018c12f4a118aea212c12f4a0f88ae0332506c1410199282e29580cc9413083c0664a078cbe0332502c38d0199280e03c80cc9403218c06649ff8b1603324fec0cd085e1e124fdc0cd0fbe1e124fcc0cd09fa1e124fbc0cd0d8a0c4a4fac0cd07c20c4a4f9c0cd01a60c4a4f8c0cd0f260c4a4f7c2f90ae927b61898483019927ae1898171019927a618988270199279e18985530199279606c831293c706a418949e18c320c4a4efc76f0625277618987dd0001276e18981dd00012766189835f0001275e189804b0001275618985e50001274e18982d900012746204818c939f03f40c649cd8f7a06324e5c4dd031927260df818c938f0d0c0c649c5916606324e1c5d103192706133818c937f063448584a0937b063431384a09377063442084a09373063412b84a0936f06341e884a0936b063445584a09367063415e84a09363063439284a0935f063439b83d6935b063422983d69357063409f83d69353063440083d6934f0e5c12f49a58112097a4d1c86d04bd26862cc825e933f0a0412f499d8dca097a4cdc83907ad26662b483d6932f09341eb49958d4e0f5a4c9c3d70a061ada4c8c1e907ad263e1eb821f0d6d26360c681190f09262e0c687d70f0926260c684f50f09261e0c681db0f09261647a825e9307052412f4981900e097a4bfc53504bd25f610b825e92f7199c12f4979872a097a4bbc86904bd25d62ca825e92e709f412f49718dba097a4b7c25f00ca15d24b6c25f10a215d24b5c57704bd25a612f82650ae9259e12f86bd0ae9259612f84a70ae9258e12f81950ae9258612f80c70ae9257e1d9825e92bb23443c2495b8f0a021c06649598f0a1b8406649578f0a039406649558f0a130406649538f0a23ac06649518f0a0bb4066494f8f0a1d6c066494d8f0a10c4000494b8f0a047400049498f0a1f8400049478f0a1404000494584be0b142ba4943826a097a4a0c7f704bd24fe28e825e927b081412f493b8ca2097a49cc38304bd24de00088550f0924d6000857f0f0924ce000826f0f0924c62978000925f0e3c000492d80fa0002495c58f000124a600b8000924f17e4000492585d20002491c7530001248600087b50625247e00084d70625247600087270625246e00087eb0625246600085110625245e00083730625245600080610625244e00088490625) (q (ReplayFast.packedGroup 6 0x18d41084c8b8f3a125255ac4e71569321e51c8c86991329ac5378530990f2dfc2778774990b28ec51e863a98e315941718c7098d701746354c0d8af23032641cb8f1219320647c80b098ff12440cc4c7d888e1b0a638ca3b147a28fc5108c7107f931ee2cf86e70c0614e4342836702062afc1364c6b944a2ce42b284c318d6010a63ccadb092930fe29683ed0c361dcc2e08adb187e09b263bc5390dce07fa625cc4b0f852f9e2348be70acd30e62498a2b187131d63c686c709352a9605183ab154a169a606cb630c023032639c653169130e63df868318720132638cbd30b6d31be149804c98db1d441d34ab188e608b4144860f067a100414b83a70a8e1d445584a21883a288408749a9971e26a260ac4b118292aa6554855a9597089c5654ab395661632555caab08b131ae5f5825a955b11cc55649ad935a1eca5dbc98f176d31a644988f9052d319e13684e10c9d31965af8a7916d21ee45f7828d18c70c3426d4c618e8a317e20f8002938b2e6430389c5036d31761d0832d06d930fe1b38c3e986b30d405249ad8d021d4433c49a9935226b40024c5b81763166090831493ef2e344fb4c4f87c614ec0e34c51861a16fa543c9b7150e2a3454883ab0d0231443e14aaf88e60e9c2a38751155d30462008aad874e151c3a88aac981b2cec6064bad975a0a5c5418c1109e2313c1d54c578d2a1bf2611ca8f18460a5a62ac46507e5314e123889a98a32ea42788c4f8a8e0ee4200860e989b18d43304c4b877213c25f8cbf1107d31265af87b8957b2ce455e4c47978e18aa622c32d04fd310e091805b102131065c880f69567050c555caab04862aa60158aa915660a22618c0a50ec630c43d44c3f8a72040c1f98c3d8c061a12614cc290a7d30ee29c83f29873010c61bcc0b0b7d30d63b184950f521704336836711ae202c38d812f0ee60d740184add95ba1dcc0184aa7867a2a9c0514c3390621c2a618c80b025e09ac6164c2f892217a2616c8b1156e173a615c6ad0e4130a602d878d02461b1c24d83ca984f0f2c091805a984b0cb40a24c23950e2a441d58ac18f862a9456084f093ef27dc5208a4714fa065a610cb930cc5307e06f8834983b19c4062850b11b9306e36b84949557075408a8aab0771303603588d3181a192a60cca6b0651305e5cf83ea982b15b445281f10bde0e7c5654c1391b61f8a608ca570f85303e248818e981b1be41594c0b861a1f3a604c41f02212f8e4f78be2980f2ce40c44c05843a300e3c6819b0d8e1df25fdcbfb12261f8c1f48acd07f619c446e850b018a20fc06a878c980326f41bd4bff8f32259413a4bfd893e278412d4bfb95461e5c06d8acd07f619c446e850b018a20fc06a878c97f32ee44504bf78ce21e3446e80d50a1620fc0624bf593a610ca5f9c4e90d16093a5f8c0d50f192f0e5e1891097df2e3c13587db166a04b25f6c31517be060a5f5cbdb0f9d2fa6053832d061d2f9e18c81210fc92af65ac8780958f247455e8ac697ab2dfc514811317a92f962a2878097c7172c0c14be193ae276c5674bdf906206825e7c9ef05762f745e7883c97bb27bc53c83e505761c225edc30d12212f6651489ef147e28ec41e8bcf0f992f5e37c888c97ab05443ba4bd3865a0e825e8c83106312f3e44686f912112f3624884ae9797172c3844ab58d9a2ad25e4c2b3178f1be40de4bc58b7e2f0e186800e97830c7c20f8008977f24445dec30d12052eee44584e8977322fc1054acb82fe1eb40b98aca976f293c52a8bb5868a070440180de95571f0c52b8a8515162aac5d48681136226dc5d94aab8c1e1004116854705120cf45554bb387560a5c5528bb185120cf25d7cba90d012eb61168289067a0ee41ab84f111261f0c47c8a85175710042a383aa9753238c2fb4aa5954a057a553caa701312b160558ac495931f2c5644ba78bd6203a55ac22115692e960478874974716841424ba18dd60fda5cfc0eb0f552e7626481b897370cdc0114b9991e618225cbc2f70ecd2e56240816c972720942a74b91846e1a225c7c3af01512e3644285b097170a643824b89882604125c3c34b00712e1645d85d497070b1c3974b81889604da5bfc7f90a3d2df6103865496f70e140374b7981ae1e525bbc4b303492dd6191801296e723f430a4b7186021daa5b7c82f0abd2db6122869c96d70eec05b4ab989162ae25b4c17715712d9e4168ab896cb155c55c4b63847e2ae25b0c69315712d7e55c83990ae928e651c8ab896bb131455c4b5b836a2ae25acc33315712d5e00f8ab896ab23bc55c4b538c0a2ae25a8c2f515712d3e3b28ab8969b11f455c4b4b82d22ae25a4c27115712ade55c86c9156d2d1e55c81a3156d2d1655c8321156d2d0e55c8011156d2d0655c88fb156d2cfe55c8613156d2cf655c82ff156d2cee55c86770ae92ce655c83a50ae92cde2f5806c966b15ec55c4b338bd610a41894b318c622ada597c353156d2cb601f8ab69657230455b4b298bb62ada593c2cf156d2c9655b802504bd26164c28ab696472adc305825e9643221c55b4b1f8b662ada58ec29b156d2c6e3838ab69633105455b4b17820e2ada58ac7c9156d2c4e0e48ab696230d3455b4b0f9572185c55b4b0d95720c0c55b4b0b8eda2ada584cab7091e2ae2583cab70ac22ae2582cab70d3e2ae2581cab9077a2ada580cab70172) (ReplayFast.packedGroup 6 0x35a65cf86329acf2e7c2ef4d65973e0d526b1cb9900b135865c483fc9abf2e243774d5d96de12626adcb6f107935665b7856a9aaf2dbc3bd4d559736166a6a9c945089135465ba835092b7256c39d4d4f96ea12325bdcb7b09c935365d1846e9a972e3c21f4d4997461aca6a3cb8f0e5535165cc85ec9a872e643a54d4196e6022a69fcb9908d134f65c887a29a772e141b04d39970a234a69bcb8503c134d65c2804c9a672dcc2ce4d31970a13e248fc91f07cd34be5d188de9a5b2e8c2b84d2b9746032a694cb9911e1349e5b982909a4b2e640db4d239732131a690cb990669347e5c781909a3b2e7c06e4d1b973e12e268ccba506b52c765d28048976b2e643034a079732008261acb9f0da5343e4c9877695b72dbc4064d15971220aa56fcb890d212cee59d806a955b2e1431d4ccb973e010a5dbcb6f030526fe4df88e69a1b2c8c6864c9f92b611145aa839d02a213bc64e873b193e0c1a67bca3919ed33ae5bf8cea999328cc6644985930a077a669cb8f19a5336e5bc8cda990f2d546434c85970a3212656cb8519592af65bc8abc95c72dfc5714c2d971e30b2660cba319812b565b98b44966f27c459b4c01964a300256ccb8f0f0e2c242514bff973e2ffa5eaca3917a9330e5178cc295a72d5464e4cfb99f60da267eca3916aa33da60acb9f05a1338e671817f182a0c2c356872106de055443c8cfd13b6296c52a89d712ae25644dd8ad3175a2b6456a829705120a1c20d833d0a7e016c09183cb09362edc6658401106a2ab456f81270c6a34543c6817f13ae2b64143853f00b6048c1e5849b0d8e146c0e28bb713b6305418586ad0e420dbc0aa887915aa106c5d68adb08422e645b78a3d147628bc2eb85a31a1e15ac354800f061a16fc64281e10f4e2e4c1ae8c349a2b1a541848d15084228f451d8b7305921c540f083c1095617a45a28a071452343a68ac6a91a2a25b451b8cbf176a1bf268ac42116de28fc51d8d14997f257c58e8cbe986b30d45778cd29a2f10845b78a3f1476168c5e74ce393ae338a68ac5a3179d344e097880b0f51344620f85409a1f03245c28b6f147a28ec16487150ad62f140f04d0d96fe015c111850699e72cd46794cd193b613a4668828702fd342e5bd87029a1328dc2e589ef15a12ede5db88350e36235c33687a90ec602940e2851b0d8e1e325f2cb3916f208245f24d0794ea1f325decbbd0efd2fd64818c13861a1a1a48ccb8901e1335e2c3827307d2335c48c89151825335e5fa8cd6994f1ab4390836f194d34160a78d0383ca248605f830507da2eb42964c15977215f43c64aa388f616bc551838118292ee60998cd9975a3362551c0370c9e0d245fd826c955f183c557840095872b0c5514d019a022ee4490891519fd340648e8cfb114133fe46d8ace99fb29643e14cfb99f633f40668809062533f667e87850ebe033267ec00110420c4a67dccfb19fa00042a4831299fb1e1417880cc99f703340a58312958f2e8c12c4bb594aa293c2068bb493b72f8410589dd13b6176445f87fd158e2282566c9d719ae2b341fd817e99f32cac13c846e99ef2dfc2b34bcb947e28ec5e54cf5947e28f45c484cc99e72e3c5208a3b02362d943954cf18dda1514662cb7916722dbc662877a99c72eb466c813315b2338c235836f0e421ab43c68cef8afa0c2a5d6c9bb137226d45d64ac5958a093a676cb73043533ae59180ed12e607b2674c9ef14ea28dc2e5818305a2339e61981a0968b19ac5a2886e99cb2dd401e4ce3850e05fa670c8bf0a49337e38d88d699bb19b43d44cdb92be07ca553caa7052d2ab64da89b91559330e5bc8cc2979729d45e54cd98a5a0fb418280bf03ca053c141801d0a9a1f1c37f868504da180c56d83f3092a14e42e0836699af036c1f487970fc6244c5514cd5931e2eb65d68ab195822eba557caaf1561334e2008987131626d44dc8ad3155a169c12e80a316560642613cc270a7d334617d868b049d333e4cf832f01b9333651c8b7f0ee92ec64dd8ad317620a5a665c71b11ae19b43d4878d0ec61b1c05281c50a352fee4eb8bfb02fd332651c8b7f022620da60acc150f19331e20f831e998b2f0c3c04cc38e662af255dc98516fe25cc58d83ef157533061e98b47108532fe496889503d532f65cf8a750492020c4614cbb973e29d41248867118532e659c878117862b4265bccad178a2b425efc31917be2b4265aca2516de175c21b89ef0b462e146568bc5030532ce3fa86c2996308b42d34caf82ce1d3c4224cad947628f40f04cab8fce2f9a654c2b1120e2972653c15510f132965138b7f1472240c3e784970db2230a651cb7f14721dd419d849699430c343bf4ac195022a2454583ab15820a5a605cc0b0efd327e19682d2993b289c0a88c8699372dfc51c84670106092424b88c3193330240044c978436325657289029927006c2bc88d297cf2dfc51c845d07ca2f9a546ca2d13f227ec0a88c87060e240c15883bf0e2e2444599854515792a3e286826098df059c6374a9195221f0c54784f1151a0ee2621c3cb18860c22611c32d014d2a365468c2297532cd43ed859c9847308c4d889b30d020a5c5d48a87867a08b41444c23950e308a648cb2f12192b7e56f81ae976f29643e18a5b14aa06bc30783b909e22eda647c7d10e2a21ba5dbcbb7052e23e40e08893191b))) (q (ReplayFast.packedGroup 6 0x3a0e5ad8bfc9d0328a45ad8be49cff245c48d88db1c0d39f63e08d0e9cf722b44d385b908a230045828e1a9cf32cc46874e778126356a73ac98f1ce737ac60f4e71975626dc5d74e6f955637a2736cbf118392e366b88e5e94fb29f45c64e6b987a276c72788f712a637da6bace69137626e44da8d75189a37cc5428a8b135939a660889bb137226d46bb8c6915062a244d64e679bf6254c5644e65930e2624692862f1a45398e4c6898713421152730c9531bf22b1272fc1c518ce146c614cc2919a139764ed8d989cb7315c5438e4b9c962eca726cc27187a393272cc9f113e633b272bc9871312281c6928ba507de2e4c72a8b631a5539564dc89b51ca732c45528e4b95022eba66bccd918ea309c4a98e429ca339444ab895313f2074c2778cd719b2392c5f94e519c9e23dc4ab895313f2044c6fb8cd693b3335c4ec85c70bb204ea4ecc9d513b22b3a727ccef194d393628d8c749c9730a46fd4e4987f211146ab8ae719d9391e5a98e0c9c8b38345df8ccc99a3254c6684e439bf62fca5d3c95912ae33ec0f58ba6982326e44da8473182139064ab89531bf627ec4fc8cff17e62fe25b9c9ef0be22b4261ccb9f170a30e25d3c8db00aa2e9a574ca2f16e62ba265cca2f16f232e271fcb9f18d52a365bc8b531519324602a84330fc622841a78c909713015421987e30b8e00ec5c44e3d96462dfc19c850699372e7c5158c9a98df11345c28c6e9893258432e856f114d26f64de81211102312271dcafd01861f642f14e3992c2030c0c288a69c6f25842d583cd114d38d64b085170d5e229a719c9bd0df210146244e3194fe1be434c80b29a1f2bec0c58d0e9c5f258412a88a69c5b26f404d8c489c5726f42d48c48968b074c5b98657088a2d1267ccb2119f132ee3918a2b19752fb65178b7916b627bc59c8b6f0bae10dc3d38bed04b532be59c8b79089a32ba632c9bd0b06319253dca7b1742056a714cb83147a19fa713cb9d085924b64af8b79125938965c0878e935726ac5d0860c9c4726ac5d084869c432df40484a43972a290c2904e1f96e225241344e1d96462dfc3204e1b96462dfc02b4e1996462dfc1b54e1796462dfc0f64e1596462dfc2834e1393e62dc42084a4796ee03ba5c6cb8d148e12a2708cb7f1472125a707cb7f147220da60ccb9d183129165cb8a450aa1383659c8b790f01301e5bc8c069c172ce45bc884497fb2de459c8bfc9c132de459c825a94932de459c849e97c728dc5b78be2970f28fc5c38a490d452cde57b830d04062cda703c05508661f8c2ec8c909c0b2bdc37c864d166d2b0e46d87e310be2b0a59dc99302421fcc59d4e039326107c28c8b3a9c03264c1868201167537fe4c986f90c962cea6fec99302622cea5dcc78d03362ee42be862499df1e345dc8cee98570c24615836f08d52b2e1848acb018a142a653cca702fd37ee0bf828705f537e60bf83fb090937de12786a90aaa106a564c24f0d521a2c5644df5849e15540854c81852e320437e4a87950e0a5a6f9c29705fa0a9a62ac34500621b5c3b94ab3868a00c4559861a9837306c1a24c1f983e0d12551c12f03fe2a8c40580e89a0704bc6818c549a0b34142cf81fe987b09b461e81029be30eac05185470de926b64d683aa98db028c3408c6d0de932c665880a29243248427f84409bdf18fc2204c8d8f8632340e04aa98f861bf455484f0989b31343e14ded8f86011403d4deb90060702555caab038137a601883ed0c3531f6018879d0ee5336666c8c7c92d7197428a896a9bcf19741bf4de58cba01024c8c50d0b8a26426f1c50d1191378628680689bbf143404a4a5d824212b452e4c73824231ca6eec121121d376e09085e09bb3107c2d681009baf107c0cf8a5c923f107c42e891e9667107c3508b329bab107c16a4dd3883e0ed26e8c30d063a29726e7c30d0b0a247a6e6c30d0431372e18686be9b930c3411a4dc78186079a6e2c8730fde25aa6e1c8730b91288e25586f7144537062558387123d36fe2558179166536f625586f295270cb42898a929b770cb4207810092b70cb4169895a9b730cb4367891e9b6f0cb42384db5865a06b26d9c32d02dd36c619680ce9b5f0cb44194dad865a17fa6d5c5ab005136a62d5887e9b4f16ac1be4da58a2e1ae26d1c5170bb9368635482390541367e35483b108353676354888b1591338645085c7069e04ea66bc8a10b8e338466b4d9b8df21fb45494d998df2003452e4b498df2215c5a44d978df213645114d958df216f45994d938df21cc26c8c6f907b9363e37c817a980318b46004d8d878e2642585c2bf1615362e0fe896a9b1310e44b549858a1e26124dfc7a1137d361e0958a929b0b0b045494d83887a2a4a6c0c79114b935fe3db8a229afb23144ad4d7b80e6247a6bcc563166535de3b488929aeb231c3304d73835e20d26b8c763014935be1d8810a959723745654b89889e2e22648c7fd17130e245614cb7970a32da64bcb850a962e8c159849d009a29944214c6b96f231aa655cb9919552f9e5cc8be6994b2e7c6524bcf96de2f3a65fcb79197d324e5c28c92991f2dcc6474bd996de2f6264ecb73156e2d1c64e84ef192d30365c2899314ee303267ccba319f132f65158cbc999f2e7c6674ba996e62ea2638cb8918e12e3e5c78c9097232e442014d6d971e00126b5cb9f1185) (q (ReplayFast.packedGroup 6 0x2c5c58c8d71185637dc623887b0be631dc6358aa8988f31e477389db1d12309c63a851b038a35c478b88f714b2312c55788ad19aa25fc70d8b191bee33bc58b8c2b16222ee45868a5b150e3c045538e19108e2afc1b38f03176a34a45b589d1175e2b043898d13045628946238cf29c7f2a045214ef59ae2335463c8abf06ce3b9c6778a5918962abc7768af31a261f6c7894ee3816a225c5608ab51dc62eba635c8bd14ea31aa623cc471c1932d64a987d11e2e23dc4ed8e891bea37dc76d8f1994b231e46258a5b1dce2a1c55788ad12fe3c045538cef084e3c62780cb1b1a1a386c5d7801915813c0e4a98f029e4335c40e24edd9ade31d476e4ef7986635aa49dc8ad12fe24ec77b8e1a9e073c0c6b18f2113b63a247808c269e433c5c47b8f0313b63a247908ec71d8a296c6348f05115a2eb40e9842119de37dc7648b1901c202040b58e1b1d9a39544bc8c2b09ee32d2767c093176d2b1e5eb86429e07276c7908f031d12309c5638bad18f2170478b88f717162e4c4ed8d7119ba30a466c870d1d9227fc50284ef1bee3b3c47280851de9358e5d68e749cd731446984f039e2e23dc6fa89db1d123c0c6778bad18f217041b38c3b1e423b6c52d8d71176230a428d8ec71d8a276c7448f05115a25fc7358bad18f217041b38b931e423b6c50289ff1ae233744ed8f05115a25fc78b88f717161f446fb8b191c362e9476c80850a122b846b18def096a1d546894e6b9d9221ec2f9816b18ee315c70d8a75161a2c5c58c8c2b1cd622f471f4f03838a146c63a8c26937f302407a89be9e3728fc51d8a209e43254c7904f1394b2312c78288ad1e462b8c70d8aa912da25e46158b59117a3c4a791ca5b161a2c6c58b8aa718563bfe3d38a25117a3c2278ace9d1c353c864ed8e89184e3c8478a8eff13763c5c52d8ec71d8a31a478288f71bea3b6c5b58847172628f451d8f2319de3c5477f89bb1e2e296c4ed8e891e0a22b447b8df51db635c466e8b6b12fe2e4c51e8a59147631e46258abf06ce3c646fb87d11da2335470d8b1b162e2a9c61589ff140a3c6c59a8f0319e53c6e689881b1bde1e9c5708f1b1a753c8e2e08c2906ce146c61d8bad13fe26244c38bb11e3a39ac3e88ec9140e2e941f786df1caa315c5ae83311a760f0405d8c2f1bba3c7a790c1c50a3631d278fcd41156e34aa78ec95912ae1c3c31b81ea9e37314c0424f1994b629646258a8716d625fc78288ad16321a5c6868e1b18562ebc74e8ac11552006451884c3154e2d6c7844f1799de329a78accd1184e3c545634ddb9bb6204a563c1c50a3631d278aca5b1d8e3b144dd8c691e0a211c5c989db1ae2337478a8cd1184e3a8c4a989bb18f233bc65388f7152229646258d7113b6296c3868ac71da13c562e08c2919b226244a98987175a393c47b8a0313fe2814277870d1bee3b244728081140e37bc72a8ba515c22d5c3348c7f144e3842789c4c31e113b2e3878eca958f13bc5638df716ae02045534ac799de329c47b8abf06ce33745c989db14b6290451d8a0313fe28142778df701c223940408d131bde2a9c5708b650cd2165c63f8bc7185a2b1c54c8a271c212b1e52d8a59158e366a788c5651ac13c3e68d8f0d88ee0cbc3d28e529e171e9468d4f09947a28ec76f8d3a9e0f18f468e4f059d8e39a47624f0396b22e4c2038c2f117a350277fcbad1dfd3b8e4b980ed1c313c060898ea29deb2b846f74eff9dfe3bd45ca89ff03a628140898f0118f217041b38c3b14b63b1c7628e7518d22e4c614851b19b226245d88e6b1cd2239404088471bde39545038ae10dbe02147718c569e0333746b88e5f17f53bfe2108ec89dfb2bac4a189849df7269c6004ef98fa622540f54ef796062612774ce1b12f231d46214ee398a60cc47714ef598f217041b38c3b1726290451d8ef5038a35c466e89ff03a6281473580e111ca3b347748dee9deb146c6144ef19de22eca779caa519623bc64d88bae9ddf25c465f4eed9286225c4c24eeb975e2eaa774cc2d15c231141a04ee794aa293c76a4ee5947e28ec53a87089dc728f451d8d3b083234c2770c989130e281a76fcc5b1c11335663c8a55149e12fc1758cd51556306a76ecc271bf53b6e4ee8be113ae2e266708917123624745c44ed98fce3b3a76bcdfb18ea309a563ca2716ae1ec42c98ac7177a3ab276ac98f1da72aac60d4ed194aa39ba767cc5316d632b2766cabf06ce2fec6898b8c9d9718dc6484e759d8e29545278e749d933b1c52a8deb18f93b1e5fd8cdf19ba2e326a5ca4114762da46a54ec59ae6295452c8c8c9d8708ac5244e0394ee019c7014ec19772309c7204ebf93f627e46ca4ebd9496306a75dce4f11ee255c4a989fb13f233fc6fb8bf89d732eb42964eb792fa26047518c429d6b236c02a8cfb1b7d3ace2dc84bf18013ac65ad8a489d5f168c6ab4ead88ce3842755c81714913aa636d8aa69d4f2c345aa8b4f1d462ee44b98ea58672385a751ccd918e93a864fe8a929d3f28ac2b28cca9d3b1d640d88ab09d3708243fd8d9f13b13a6625a87e704d634dc61686fb13ed3a5e6fc8ac49d2b220c53d4e918ba605743fd8b59144a3a441708abd167a0c3c749cc231a153a46512854516b21fec7068c6119d93a3e6fd8ac89d173a2c55e4e8d98d23132745cdb9061d3a266fd8bf29d0f26846c44e85944a) (ReplayFast.packedGroup 6 0xf046288c2f03de282a597cab51d1237d476d8b2f1e8a2aa47a98ea31e2a37dc4ba8c791dce29646258aaf115a296c5438f01154e0abc77f4b2f956a25d478b88f713b63a2463c8a91157e0d9c7738c750a3607146b88a5918962abc4568a5b150e3cbc51f8a3b165e2ad44ba8c7915223cbc52d8a5919562ad44ba8c791dce29646258aaf115a296c5438f2f147a28ec5158a750e463d043918a75145631e45488a5b14b228fc51d8b5519fa326c004861f1ba63d246cd4f419d463c0455382af1e9532ae55487e70e2a3bfc7518b55144e33dc655830718fe3d045494b2f9bee1f9c5978c7915223cbc52d8a59147e28ec5158f51156a31e47738a5918962abc4568a5b150e2c647808d0d1c2a38f45538baf16fa2ee44df8cba9ea33a8c7a7823d054a288465d8f50965f2aa478a8ea3144e3d3c11e843514422e5425a83e51a262ecc6c28b2f133e30042fe8aa7082e109c6a14f539e8e2a1a7a8c3e51b093d3e63f81511c1d26fe20b8249137d3bfe52c8c7918962abc4568ee719de296c5438e9d1e023a9c70d8aa7162e3bfc6154f4d8f4e3c227a5c331182a30dc6984f4987ca28827a3c39308ba3bc2796ca351e59270e2848d429e8730ac5a98a2d19ee002462f8e0917361e9c60b8d1b154e270c7a14f2d96d61a5c6158b531e5934fe76c85091a7d3c564c08f149e8b296463c8c4b155e22b452d8ee7150e232c39f8ea3154e25fc7804f438bfa2ac2505cad51416350a7a0c435082e350a79fcc3718293cf656d870118ed3cee2068ed29e73309c74489da958f2b1c69f4f3796a633da79ac1c5196531ee26187151e1130fe5c585f116a334a43658c769e5f254c7974f33816a267c6004e7594b21b7c72d8aa91ce93c0e21b8bb6996b11dc1978ab09e2b2c6478a4965915a3bb45848b031c3638744b289d11d673acc5584f2f9e5e30a40898cb49e63020c0a382d71de53cbe4ed8d63175a3cbc7648a5b1d8e3b1478288ad196a3c5c47b8f31175a3cbc7648f05108e3c0c7998b5114ea32d42e589db1d122ad451b8c27175a3cbc7648ec71e0a211c7818bfb174a397c7328c751ae2146c61f85651e3a3c4261fcbad0a5a0fb418280bf03ca053c61f8c7b006213440ff4f339312261c6904f3183a637dc58c8e5b1c3626045d88c569cb73b1c7628a5b05d61b7c25f8e5a96a3276c78b88f7196a074c6fb8b1919de3a246138d63175a3cbc7648a5b1d8e3b146348f05108e22b478189731c7a343470d83ef097e2ee47298b5112ae25647328b8b146e3be461585d71e593cbe2108cb4971b17041b38bfb18ee2e32788ca3d147e024c7884f2792e62c6470d4d0793de28fc51d85cb1a0d32d64a98cb49293051c6cd4cb5996a17041b38f031d8e3b145fd8a5b147a28fc4a68edb1292289c5028a010e1a2eb47828ec9108e3c9c5c5887b0be626244c38bb11cbe348462b8d71174a29d463b8d5f0aca3c72793cf05108e349278ecef7102525264a68edb1e2e23dc4ed8c2912923c7452d8ec71d8a358c6348f05108e32d45d68a01140a2e2c2e083671e062fec51e8a3f14761f44764887b0be626244c38bb11cbe348462b8d7107de31dc72a8d5f0b760cc473582289e3b3c746fb49499852253476d8f031e2e23dc4ed8bad1e0a19140fb89491e0a211c78187d11cca3b224a4cdf716323c9449989491d953cae579869b13093c2e2128c829e4b25fc58c8c6b129325244a38d269a4b26244c38d2498533364614494d9e2e23dc6fa4e3f95d63bb265ac953196936f60928f2c996b32d463c8a91157e0d9c7818f1711ee276c52d8a3d14b228fc6de8ed1140628145008e891bea309c76d8c751d46146c27781c51bee35c471f8b8b102a21ec2f98c771552289c63885651abe29d43398813186632f44a64e3f98f2309c63a851b038a35c452c8c4b155e19146778e3f156a25d45138b6b0d2e30ac5a98f251e162d4c4ba8a5918962abc3c18645157e0d9c23681250e8231dc5548e090e0218f45ed8adb120625a47954f0b9dbe3c2c7938969129231aa4a6cd6b1532366a795ce11174a347271fcc7919de29645b58697185628b45a98e3f13063cac7968aa89c7f31e455f83671dce309c63a851b038a29646258aaf127a35c43228a5b18d6253471f4f2d89863b7e76f8c849e5729644c1812515513ca67048c5b15593c9e52c8c7918962abc18881f71dce296c5cd84c30f4e2aa45538b210f4a349c5848d4c97eb2fd45bd4f0b94b231e46258aaf0f063b9c52d8f0a9e4b2d4c52c8c7918962abc3c18ee714b638fc78489691e172e6c26187a7154e3c2c5544c6b95b624d4765494d955e09740fb8949129a251c6938b0516422a9c27b8d13084a347a71fca5918f2312c55781f70c8a3b9c6778a5b15b62dac31b870f0d2e24d40f58c2b1292251c5168b531e12349c3d38b21154d3b2e4ee89d71d95353e21582d7182936f665a89db0e1a3a24623cea3184d32d663c8abf06ce29646258aaf108e22b452d8ee7150e3c0c51e8a3f16fe28145008cb51da233546238ee3176a348449d8b8b09123b6c6b78edd1bf6146c0e28d7118ee357c0ab86731b7a2f5c5e38d931a9e3bd455a8f1b12e62aec70c8aa713a233cc71f8bae988f32d47688cd518f22afc1b38a5918962abc4568cef1e2e23dc4ed8e891bea309c76d8c7512fe146c70d81c5161a)))) (q (q (ReplayFast.packedGroup 6 0xd9c52d8ee7150e3cbc51e8a3f14763b8c5138f13154e2ac47a7823d02ae101c5108b9519363cbc6278ee3144e31e47738ed1195629646258a5b1e262a9c7a7823d171628fc51d8a21172a0a945438ab1155e211c5488abf06ce276c53a8f2b197a35ac4a28d850aca160c5798c771a2612243cf8d2095e735c40e2851b18ea3b746138edb1d1221ec4c28af31545326e55485f30b4a3b6c76e851b038a35c45208c771a4214f45cb8d5e9e57289c51f8a3b14ea1f3411e868f18fe30cc70786d91ad53c4e6278ee3144e32ac5c58ed114b231e46258aaf108e2a4455f836714b63b9c5438f2f147a28fc51d8b5719ee002463f8dd3181234445108b951e262aa465a85f30b4a3b6c76e851b038a35c466e8c770a7a35846af8771172e0a746c28d211bde160c40d8d129e272e2c53a833118293b8e6558b8b1da231e455f836714b2312c55788ad14b63b9c5438bfb147a28fc7718cab1da231e452c8c4b155e22b47738cef14b62a1c78b88f71e2631e46558b8b1dce33bc52d8a5918962a1c5158a751e56309c75189731e32326c19c80ed161a2c5c5dc8baf185608ac12481b314922fac6b54f2b99562e2c4ed8dfb1d1235bc4a789511db63d2c2dd8f2a9e272aa465a85f31db635bc6fa8edd1bf633647938da10b763c4a771caa71a2e32cc75181c5184e35c46fd8d6f1db617cc43d8aa918ee28ac53a85651ad607445e9853d1ac124ee7688a5918f2312c55788ad14b63b9c5438bfb13b6146c6598c7519aa309c49d8ee31d1124ee52c8c7918962abc5fd89db0a3632cc63a8edd184e3b6c49d8e889e9728f451d8a2b14ea3d2a77bccc71aad32ae63c8a5919562aa44bb8ee71da2296c6258a87196a2abc3c18a55149e3bdc7978f5f18f229646558aa91e3633645138f4f02ae2a4428d81c51ae23b9c7688a5b18962a1c65a8aaf108e2d5c6678d851e7a2d8453c8b931c5a2e545da4ef79dee2a9a520cd71155e296c5208b930f3e344c6188b950b062ecc4cf8bdc999f25dc52c8c4b155e1e0c55f83671582333c5ce863d18ee222429e8cf49e7b001c52c8c7918962abc3c18a5b1dce2a1c5488baf1b0a0d8c5b08bff173634aa78dc9771da2296463c8c4b155e1e0c52d8ee7150e3c640768163175e333c5604ef79556306c4ce87c11a3532ae6278f2f1a0e32aa558c8e9103e2ac2566cee718f2146c63a8c271bf63b4452c8c4b155e22b452d8a871e5e2b3460e8bfb13b632cc4b98cd51e323c9c64d8339161a2c0c58b8e891806310c6cf8ee30b4608ac3998985128a3312683ca2b14ea172c6838bd90d1e09dc77b4cab92a631e46278f5f0a3607147978be914563d3c11e83c11da229646258aaf108e3b9c52d8a871e2e23dc51e8a3b1bea3b6c5b58cab154e3c6c5ca89c51726049469b4f1b92ea2afc1b38a751ae229646258aaf0c8a28fc51d81cf1e3625141718f3c9ea33d446d04cab94ea04946554f5f93b631d44a98c271d1127164e28bb5175e23a45604be992a628ac7688a5918f2312c55788ad1dce33bc52d8a871e2e23dc4ed8e891bea309c76d8ea312ea3c0466a8f191e4e326c5538b7d067203b46fb8b0d162e2ee45d78c2b01ea1cb41158b6b036638245f48b7a9ebb2d646de4f5b94e63d665b08e329eaf3b4440f8c7913b63a246138c750a3607146b88cdd14b2312c5578847157e3cbc78b88f7138a281c04085fb172e37dc6f78cfd058605442d18f5592b60c1a4dfcd471a253d466798d129e933c4463b4d479da231e452c8c4b155e296c7738a41147633cc5538f2d17662da43ed8d4699373b4452c8c7918962abc456897319aa386a7a0cd711e2e23dc4ed80810f3e37dc6328d12995728d45ab8cf7001230241988c149dff1c0456d4f199da2296463c8c4b155e22b466a8e189e5b16e44d388e917b93ce679c8a8697bb2c9c6004e9d9452168c20b8d5b1a862f3421a4ed192a63b42563ca3f14762b1c5104d1792e63c0279cc27b042a3bc278acf15150d3cae7658d9e98bb31746a1494392863caa768ced11dce31e452d8a5918962a1c4ed8f391d12309c68b8f531d4627bc15d8e9d1e2a2aa268bc2bb13de31e452c8d171552276c7448c2715223cbc52d8a3f147628a474e8ea31e9e08f45ee8d8508ce383c0048cc70b46356a78ac80510ce3bc274ec9db1d12309c52c8c7918962abc4568ee719de296c5438f2f1e2e23dc74e8f151302386c6fb8b0d16222c5c5dc8c2b0e6608ac65c4d179e5e27bc3588a3718f22a4452d8a590b46345c6ad862303422a4c7a3cc3319753d162d181511ab63d0e5e08e0e9e771f047694eef94b231e46258aaf024e29545278f3b1ddd282e38a8b2f859232da788ca371e22024c0ab8bcd1ab53ce67688a5918f2312c55788ad14b63b9c5438f1711ee276c79c8b2f1da23ce452c8c7918962abc4568a5b1dce2a1c78b88f713b6282c7448df51db63d0c7a28aa91e2a3d1c7514f439db631e47738a5918962abc3c188ad19de296c5438f2f1e863b6c67787231e5a3c6476d4f2d9e5a3a8a7a1caa913423c544c181591d462dac34b8f42941731e47738ed11e722a4452c8c4b155e1e0c78b88f713b6296c51e8a551476293c6fa8df71db6282c5d28f45155226844c181591a362e6c5b58aab0e2a34ec60d82b30f822a9c13d82151b35282e79787e70e2a2dac51e8a3b1a6e) (q (ReplayFast.packedGroup 6 0x2ed45038d131b3e2e4c5cb828b1a8e37bc1a082c3188a2b8265accab174a3b4463c8a5918962abc4568ee719de296c5438f1711ee32d455a8be91dba2fa465a8ab5127607146558a5918f2312c55788ad14b63b9c5438c71184e3a8c4b98d171e322a9c07686db175d31c65c58abf06ce35c46558ed11732276c51e8a3f147637ec7448d6f129e254476d887b18ee159429e8d6118e22dac765867304522a646cf8d9318a2290c3ed8d369dbb2aa42f98edb1ade37d476e8dfb19b23c9c68b8ae31b422a9c2dd8f2297d332d455a8c7914b22fa47af8aa91e36336265ac93b038a3b4452c8c7918962abc78b88f7196a205439c8edb1ade37d477a8edc996b32ac5d28ed114b231e46258aaf115a296c7738a871e2e23dc65a8c271d463b8c6fa8edb12fe3c0473d8aa7176619947594cb593b6254c7444eb39d662aa27a2cb8b0b4a3c4c63b4cab9da231e455f83671e5e29646558ab51e8a2e2c40a85430e7213445548cb51e9231e452c8cab156a3b447a28543155232d451a8739157e0d9c6258aaf1e5e3c5c47b8df51dba3bb44a18efd0a362bdc6d081c51e9e35c420389be9e933b6c4f78f21146a29646258aaf1e5e276c6fd8e891dfa367c67e8009198e0b246844cb598f229646558ab51da23d142a18aa909a22e2c55f83671e5e32d44f78f211da23cbc6558f4517162ad42688c7914b2150c5548cb513de3d2466a8a370e72312c557884714b63b9c54389db1bf63a2477e89651b3e34845c98b2e996b32ac55a8ed11e8a1ce440a8a5918f2312c5578f1711ee3b6c49d8d6f1bea3b740e28ef59bf63bf466c8ef51b413c866138c751e22146c63b8f209e932afc1b38bfb196607147a48d709e8b32ac55a8ed114b231e46258aaf108e2afc1b38ee714b62a1c7978a3f14763d144f78cb5146631945538f2d15622b045d98baf14f23d046138c751e9e146c11e8407038a35c45208f2f196a3d145198ee718f232ac7a78407047a296c52c8c4b150e2abc7688ab518ca2a9c7968ac1175e2ecc55889ef0b962f2c7888b951a963d5a520caa91482271461f8b950e113d0652d8ee714b231e46258a87155e3b446558ab518ca2a9c7968ac1175e2ecc5588f45196a28cc4f78f2f13b637ec74488971dfa367c67e80090c3e331c5e385a31a9617c46ad4c659e8a32d451989ef1e5e2d5c67b8009198e168c5b58d56996b32ac55a8ed114b231e46258aaf108e22b455f836714b63b9c5438cb5154e3cb45588ac117662ebc6328c2718ea3a8c28d8b1b1dc6071470e8f4113a234a2632cc791dce296c52c8c4b150e3b4465a8aa7156232ac55a8aaf17f6276c7448c651dc63cd265accab156a3b4463c8abf06ce296c7738a5918962a1c5578bfb13b632d47a289ef1da2296463c8c4b155e211c55f83671dce296c5438f2f14ea28dc2e58b65184e31d47518f110a3633540e28d7118ee168c6ad890903422f5c6198bcb1ad62e541248aa3140d2d964ed8dfb14b231e46258aaf19562ad47688e89112e3bf46cf89431e8a172c51b8a7513de2e6455f836714b63b9c5438f2f17f63c442d18d5b121206845eb8bc71b2630cc5e58cf31ad6290c68982491ae22ebc0e28d4b19aa32ca65acaa9196a3acc6598ea3038a309c6b88dfb1d123bb444b89431dfa2c246898d9f1e662d946798bb301f629e42c189bc95471b2c5d74f4599562ad47688a5918f2312c5578847157e0d9c7738a5b150e3cbc7a28aa9196a3acc5518b51184e31d45138f4f0a36101c0e28d71193631e452c8c4b155e32ac55a8f4515522d446138c750a3607146b88f2f1d662a8c5138f4f080e3b4455f83671e2e23dc5ab8cf70012317c7a889a118f23b9c7688a5b14b2312c5438cb5155e1e0c6778a55149e260c68d8b6b173638245558c2b081a306a7a8cedb1bea225c4a18efd1ea1326e5538f2d14822ecc4e28a79172a109464d4b5193b6254c7444aa393b63a8c61389531d113ace4d08c791dce3b4452d8a5918962a1c65a8aaf0f0622b44c08f191c36347458289cf1d65326e7168b691a253d166558a75156a3b4452c8c7918962abc4238abf06ce296c7738a871e5e276c5158f451e9e101c1528c9b1e5e3d145158f4f054a29d409283311829326e5538f2d15622b045d98baf1936296c7738a5918f2312c5438aaf1da232ac55a8f2d15822ebc5d98ab114ea211c55f836713b60b8c2948e2d16d22a8c5a84c9b9ad615945a88d4b956a3b4463c8abf06ce29646258aaf1dda2a8c57b85831a952d467448c2718ea146c0e28d711e822d42551c847112e250c50386cb15453d165158cab156a3b4452c8c7918962abc4568a5b1dce2a1c78b88f7024a24ec0e28f4519562ad47688c7914b2312c55788ad1dce33bc52d8a871e2e23dc64d8c271d4633547718df51db625fc70d8b0d162e2dac61581b31dbd326e4ed89531d113d165538ab118ca309c7518f011dc625fc6fa8eda98cb296463c8c4b14b63b9c5578ed119562ad47968bb31ae22afc1b389db1bf63a24776894315d6344c6328d9e9dc7211c44b8965140d32ae7688a5918f22afc1b38f2f189e32ac5c58ee3145227bc6838f131552169463b8d71038a3d145664f1393de28a463c8a9114b628f452c8a3f01262f646ad8a790c462f346c28bd30ee23582771ccab1716313c7688a5918f2312c5578847157e) (ReplayFast.packedGroup 6 0x3d2a73acc291e222ad44b98ec71d8a315c73a8e1902c620745e74f4d962e386a683c22b0e66331272dcab5174a341c72d4dbd9b7a30aa5e7cd1d12d22b6a56bc9db1d12309c78288ad1e2e23dc6fa8f2f1d8e3b1452d8a59147e28ec56b8b8b179e33bc4ed8e891e0a22b46148f11156a25cc78b88f71e9a2e9456b8b8b1dce30a47978ec71d8a28f451f8c5d13b625644ab8b8b1e2e23dc6fa8f11158e1c547658df698bb315c04b80e3171a3954084853d1abe109c62e4f4d9e4e386c6fb8b0d16362c5c6158a251caa0abc45e8f4c979f3b6c51485a31e8e27bc5e74ac7937226d47978ac707ca2eac5d78cbb082e30244e14ad793b63a246138f05115a3c5c47b8df51e5e3b1c7628a5b14b228fc51d8ad713b63a2478b88f719de309c78288ad18523c4455a89731e5e338c5d28ee71e223c1435a8ab518523cbc7638ec5147a28fc4c4898d16a23b9c4ed8e89184e26344ac89891e22255c78286b5115a191478b88f71bea30a455a89731e5e28fc51d872314ea3c9471e8e1517722df40b1881d15b62b7c4a28ecb171a1f346fb81090a7a2f2c2db4b5198ae038c72a8f5d171a042429e874d1abe344428484271a85338e7938e1b1bee2c3458d8b11162e39545dc8c2b055e1cb4512822b16d62b546308e0c95af3b6c51485a31e8e27bc15d8bcf979e315c6ad8ad71d42188a7aec7010c7a2b7a5e5c72d12b53c965158cef184e2c3458d8b11162e39545dc8c2b03663b0c5f58c149e23358c7888f251852211c5e586df0a863b825e5c95317953c467638e691d892f2e7928ee71e5e3c5c47b8ec71d8a296c6fa8bb118ae2f2c5c5881509a23b6c7888b8c979728ac67789571e2e23dc6fa88470c8a3c9452d8ec71d8a31a46148f2f17963c5c47b8df513b63a24614893d12fe2b6c635893516d624ac6fb8f5d03d52f2e76d89ef0b96168c6ad890917ae2f2c5ca89891cca281c5c9873d174a3d2c72a4f1193de3c425fdcd0919ce3052792cf051e4a2e2c52d8ec71d8a31a45fd81590cea33445d68ec912a6309c4568f1711ee37d476d89ef136a26e46718bab15ae2eba5fdcf2519a22eb476489531d8e3b1452d8bb118ae3c5c47b8df517f629d44568b8b1dce30a451e8a3f12fe03cc5c68cef02122d44515853d0aca386c6af8ba51e392fee5fd8eda96a33c5c47b89db161a2c5c58c8c2b1bee28c463d4f259e0a3c9452d8ec71d8a31a46148f2f14b228fc51d88ad16a22eb476489fd1dde3a741ea8645130224f456d89351256255c0f589271cc53a7676d82bb13de28a42d18d5b179e24246cd895315ad2d466138b5095af3cbc61489811e2e23dc4ed8ad7082e168c5148d5b0c46014c4ad89810e5a2ee45888e1b174a038c74e82af1ca92b5e6fb8b191c362e940718e9d084e3952739c40d1ce53c967638ec51cd23c945fd8bad1d913c967778cef115a07dc3228c291e2e23dc7638ec513b6296c76d8953127a25fc56d8e8916d624ac5d68bb11d92315c3918a7514563c945b58cef1eba2b5a792cdf716323c9434b8e1b172630ac5d28cad09863cfa5fdcf2f1d8e3b1452d8bb118ae3d1e51b82bb13de296c52c8a3f1476168c5e78d5b0c4606847a38ea09ebb0aa47ae8c2a952f1d1456a4f3390ce20147754ed1947a28ec7684f1397863832655ccab1bed3bbe78b88f712a637d279dc9db12a63a22560c4371dbd32d62eb8cb6995728f451d87e71da31c5469b4abf98c22af263dc8bd18f5392e54382eb097e392a773cf2f13b6296c52c8c791dce312c55f8aaf06ce3b446558ba5196a2b345538ac1156a27345548f3b171617cc2d28eef1db63c4c63b8d71038a146c63a8c271d123ccc2d18bb3152e2f62777cba514b231e46258a5b1dce2b345538ab5139a2aa479d8b8b144e33bc5578f1711ee28fc51d8d6f1bea37ec4a7895102a23ccc5d98a99144208f463f8ad3199a36845a98eef18553cce5938f32939b2a1c0a380831de12ed610e8ccc9e7729545278f3b133a2aac60d4f3b92ee296463c8c4b155e1e0c52a8a4f1e76346a560ca5918f2312c52d8ee7195632d45668aa7174a3b445578783108e2a1c7638ec518d229545278ac1155e051c5da8f3095832aa44d085431e5a2b045d78aab18361f045948e7d17fe1b544e68a06959b2a1c2c985331de12ed67968bb2996b3b4463c8abf06ce3cbc52c8cb5176a2ad45148acd038a35c45fd8aa91e8a2ed455a8c7914b23cbc65a8abf06ce28a456681c517f62aa44bb8d7119562e946258aaf0f06168c21b8f1317b231dc4b78f0697f7172c53a85a317b12ed665a8ed118f22afc1b38f2f13b629645da8b8b0a861ce42688aa917f627bc25d8f2113de32ac5d28ed114b231e46258aaf0622211c4568a5b1dce2a1c51e8a3b1dda25945848b031a42300470e8b9315822ecc5d78a990cca272c5e58aa71a5e02b45cd8c511a613c867908e8897f73b445da8739171632d463c8abf06ce29646258aaf17f6276c6598ea3038a309c6b88dfb1d123bb44a18efd15ee344c6cf87db1a8e0b243dd8c5319592ed663c8a59176a3acc63c8ee714b2312c5578a5b1da232ac65a89ef15223cbc51b85cb0b46356c311890917ae2f2c54c8bb315263cb47544bb599562e947688a5918f2312c5578847157e0d9c5fd89db19663a8c0e28c271ae237ec7448cdd1dda225c4a18af715d6))) (q (ReplayFast.packedGroup 6 0x2d647068c5f0e8a0c3c611862b1b22303c4ea8e61183a26e44c389551316262466e8cdf156a272c55f8b751a8e2ad4456825d1a0e3bf46018b050ba635b457b8d409a8f3cfc63e8d471a2629f46fe83d9109a369c6d48dab1b86341c77e8c451c3e2c6c6f7881b135631026f9c9d9145227bc37681d31e1e355c62186231212003c4b88bd71b262b945ed8b4517261c543ed8df31a2632cc56c896904ba213479f8dc318fa396c4a2c339128a38f269ec5d3179d311662288b70df6281469e4d47966a27fc6a04dfd9ada2c3c5988c1f14ee15e400d8dfc95ef2cd46894efd956a38f470a8c0316fa174c5c78b3d1a81396e60187151b5e274c2e982e5179e396c6e74df38cae28a437689ef086e2edc0d08bd115a531b64dd8e6918da32b46f949cb8fa22afa70ec5451c1932562228ad3192a2b525fcc5c106ce30ec6004e7f9cfe24745fc4c019c82309c63a8c3d0a352f2e4d48d7119ba36f466f8ab50b820d9c61d8915187a146c38788951be22764514851b136a26e47308c75183a310c79085450dda3c4c5868b53179632ca6f8c953161131b623989b9136a31b45408df0961331d44b2cc271c852f2e21b8a290dda27bc2918bb7001e2f6c4b98bcb17ca0ce45a68c029e4327ec4fc8e7f159d3d162a28f1c992711346498c6f1cb93d7604b8f5c9e7f39a46568d749eab1c347aa8ca2995b295c6464f1393de10dc2eb8f13176d3c765a98f1c9ceb238473a4ddb978a34da48cca6b14da32246ed89189e3b3c747234e9d9c1a3c7614f8a489d330d7474c4bcb8a8a2ce44f78a29086e148c5db8909001e06845ed8bed17ca301c5a08ee11e4b059c261801b14ba2a0c5448c8d175e35dc5d58df1135a183c4568c5716a3038c70b4c8d94a632346b94ac784822b1c6ab4ce393de0aec2ac8ad0938727bc1208c5d158f331c5aa80091999317621b8ad09def3bdc0044b8f8ba62e3a718cc9519d92bf657e8e309d9729d47654bcf81fe08946dc4e6d977639b46fc4abd944a1fec2a28abc9e971fec55e4ee194de29a46cb4f4d91b63242683cb111c792e3e1728d0a951b1fec5464a7f9ae6361c5298c8c9cb71f6c37180e71cb62e1c3e68a2114f2290a59fc8bd144a2af462f8745061e308c612862b16b20b846858c89167e2cf453f8d411b3221ac0738a771bfd2afe3fd8a25088a151455f8ad49a8b350c1518d449353319c6de4c5598fa14b46f58a4b18a92abe557825d0c1e26a46418b8f16562a945418aa69cb729b45348a85148613aa73ac2931b712b5e53a8c14958b37e45624f2b9c2a25163178e169e1f195c5148b5919e125a65148b0d162e2f946214e7f9cfe2fe2635c1d30cae2d145738d5693b339fc4ec4dbd97ee398277ccc6717e1393e72788f712a637da768cb6b1da13c5e2c48eda9d8f187c3158b551e0a1e0c5d68f3b16ea33f45d28d1b17363b1c61588bd1c113cbe45e85bb1e113c462618ee7917a3b7a495c9a51a1d3cee4dd8f3b125633bc7738f111e5e3c5c47b89db19a2255c4ac89531bee39cc77c8c2a9ce7168c5198b530bae2f545e08d589d8f3b1c52a8a4f1ce53cee4958f111dce28cc79785a315a600246638b6b1ab13bbe59e8d0a997b2d545698c95175125263998e08925710dc7734e79934a39e25efca3319fa0b245ef4bb596962ed2642c5d7190932ae3998cc3097a355a773cee7129a3c447638ec514b632ac4958b8b1db617cc43d8b8d13fa054429e89491762315a4a4cf11144e3cbc52d8a3d14b228fc2b28d6102ae19cc4098c7f1866383c65e8948929b254c4a6492b9d8e3b1449586451cd124ae788892b144e3b9c7778edb156a25d46778cab14b63b1c7628c691e2e23dc4ed89531e763c145d8895712b21e0c6de8c5718d6255c782878312b23c44513897519de3c5c47b89db12d224e40f58b6b0c6e075c6fb8c2b16aa3c3c5694c6b95b631ac271870108ea2dac6fb81eb171a2d54154846d18563b7c5cd87a71e1a2ffa6deceef1db62ad479d895712b225d46778f1114b6296451f8a3b14ea36f409289451e561f340a380831d4216da495c92b0c8a3c12495cf051dde3b6c49e8a5b1d8e3b141ea8bb119a2255c4ac892b1dde3b6c49e8cef1e223cbc52d8a59146a29d409281511b7a25ec56b8c2b028e020c5a98ea11ce924ae62b898315b624ac0f589271cc539d61838ccc9b7b3c4451a8edb1e2e23dc4ed895315b631ac5b5892b1bee07ac5aa82a91b79326651a8b530986326467b4ecb824a130c60a4f0f8012317c7048b9b0f4e3c3a655cf1102a2289c4fe8eef1db63cbc52d8a5912a62eb44ab89591d9232ac1e082b318fe383c1c98eca99573c5c47b8cab13b53b2e22e8d9a99572dac7658caa95af28d4677897b185605442618e0f1933326460a4f2b9e223cbc7958ab496032c0457f8d889e23358c4a98a5b1d8e3b146348ee71e2230a455a89731e2e23dc4ed8a3d147e3a246fa8bad1e0a2ec44568ad71d9233bc73a8a5b1d8e3b1463489db1d12309c78288ad1e222ad45d68bb115ae3b246778c2912e63cbc78b88f71452168c4f78e5b1e4e386c6fb8b0d16222c5c5dc8d07185539d676d8e75171617cc43d8c57171a28ac53a853d0aca35844098c331d3e35ac2618ba51e9a30aa73acf050f06211c45686451cea3b8461482eb07de12fc7298ba51e0a04944238e651726) (q (ReplayFast.packedGroup 6 0x36bc4ad8bd71b26105c4448aa1170e01fc4328a1911c2297421b8ded0af2290c3844dc197f217041b38c3b1802254c61e851b1612256477c89d918ea398451489ef184e3c841fc8a891516074c7338dcf96d622546e78c429353313c4d44ded8cae0fe43ed8b450e8a331c6b9c9ef086e357277ccbf91df225642e08367187630044a98c3d0a362c2463a8c271e4236f46338d71135225045458cdf1ae637b45448bb11cc226344c48bad1b820e740298b6b124e0aa43878c431cce2d642a28a2512d23cfc65784451e9632cc3a28da7061e323c63b8c251b72341c6d1886517061ad45ce8d149b832fe477c89590b820d9c61d8c0112a630f428d8b0918ea309c7908dbd18ce35c44d489411cc2337c5d68b6b124e0aa43878c431cce11146e08cb3135635c45ac8e61183a2a2c6b98ded15123cfc6088645115a09746d58efe98232ec43e88d0716ea398460e89bb1cd2304463e8c81195a2a3c7318de51dfd26ae5ac8a8b1ae637b45448bb1137626344c38f3f1356341c6d183d504ba211c22a8e631b5626946408c5715aa313463e82dd183e11446ee801b1cad368e5d88d071376261c4c48e69182231f464084511b45251658889449b47398c36f8da307ea281a77cccdd1ae2254c5628ef9183936965f58cca9b8f10840648d589e7f29d409284c314622ff460782a51d962a746654dc195122a2c3a384ef1ce12b2e5f88aca97ef2fdc6ce4bf5976a2d2c5fa4dcf8a8a269a683c81502b2315c63e4969944a15142338f4516a60c3c5ed8c251206219454e8e1097f325a45fc4eff888a25d428d8b7509de28145008eff196631dc68380ff08da300c0ae8dcf1b8208a41e08d5f096e34da547cb931b562a3c73249ab9a7a1f9c38a89aa995b337466f8e69195a3cfc60889bb131a261c4c488d91b8e368c6d2808d1cc611546d58e65140e32044d2873d024a307c6068c6c92d317041b38c3b187a146c4b48d7119ba31d44dc8baf13f627e46f88e7f159e39844da89531b7a337c48a8efd13b2321c6358b6b13de28a41ce8c27086e35b45db8c43034225e444a8bd119662b4c7474d6d873a28a429189ef086e2edc0078bdb0c4630940d085451c8a301c4d68cb30986059c00d89811ada2972635c925124e2dac2e08367187630f428d89691ae233746f889151dfa276464389ef145227ec4fc8e7f159e0e7463a8c2713722ebc73089531b7a337c4d4894115f22eb421b8bb7001e2b94635839d145227bc21b8bb7001e2f6c3118c25034226e44da85451c8a2f9460389ad19662c34261816700363c945918a5d16fa2a0c6468213175639a44b0860f1b5131ae62188951d1e11140e98c6b1cb634f45c985bb0fb636ac6598d1307b221346d28b2319a638dc6e283f518aa12ec7324c87989e26a272dca29088a074c72d8151190e327c64a8009060e233c6638db3148a0dc46a34e3182a2321c5aa8e30951b37fc30f4efd8b820d9c61d8c3d0a3631d461389fb13f237c473f8acf1cc2254c6de8efd12f625fc6218cb3151a1c3c7474efd93f627e42e08367187630f428d89691ae233746f88e7f159e0e744fe8c75184e398460e898d12a626246de8cdf175a26a477e8eb319660aa46218545144a2dac3878e8f088a2d647a58da70c560c3c5ed8c5f18ee30946dc8e750e8a03cc4d68b83167e323c6018add162211446bb88ad0d6a385468a8b7d173a21926bbc9b91cd235dc53f8ca914ee15e400d8a9196ce37fa759c9fb13f239fc56785c106ce30ec61e851b18ea309c73089530e1e3a3c54682a9188538f63918c149dfb313c4d44c559dfa315272dc0c91a7a2b9c6a34e4582a2044c7224c7d9dfa313463e4d6d950635b2787c1d31e1d35b65d58c8d0c1e315a4b4c95312d1315662a8d6c92d3319c5628bf118392fde5fb8df893571d140a68c53192537be4d28d889c3f25cc68349c39466270a738ca2d1ce1269e21b89a6988b23b44118d989b57261c4c58b930fb62b646894f07934225dc7834da99b12268462b4da7827228945e7830f1e953bfe4ba80f31dfd3a3673f8cfe9dd32de458b8ee89c8b28a4104854516a639124b5ce7f159d269e5db89cb801e2f345ed8c0702ce272a6feca6f14d601fa4d6ca6f14d60e426bbcb2312822be448a8a83191a35dc4d68dfd134e25ac70d4d6d98fa35b47464dfd85d612fc4d64a7d9342150c68e4e7196a639c257bc6ed176d35b65298adc9dfb294456e4d478dda3562792c7a71e492afe0ae8b4d1d393bde51986ed1dee2ed269ec1390e2a2b526f2cde5056d2a3e54786e89b870f0469a8c6f1397006c6c04caf98be32bc5fe801b1bad39c666680091206317c6578bfd003637424b5c11f056e38dc4b54ced969e33b24d9c9b31ce133b62e98cec97972d4c5fe4b1396262f2a6f9c2c9145230144e14f33937226d47994bcb9052336a4c7ca750786332a4d4c9a917f131564c78c54935326a46b88cdd0b820d9c61d8c3d0a3637c45e589151b7a337c55a898b130e398463a8c1d184e399c7908b6b124e37cc492892716d60d9c61d8c3d0a3631d46138e671cc230744c3898b122635c466e8cdf156a25d41548c4316b228942a28e0d151a0c3c65989cb17261c543ed8d1315b209744268da51e7e370c1fa8c7d1cca114443d8d0718ee34f460149cb8a8a28941b38c3b187a146c63a8c271cce) (ReplayFast.packedGroup 6 0x39cc764894d14b631a479d89db0c7a25bc76d8f0512a61e0c7978bad1ce63b2455a87e715a200246e98c531da23722797cc290a4e3cbc6fb80e316b21c5445e8bff17363c225c6cb8d0e9a39dc76d81090a7a357c4a98157045231fc6288ad11852149c7688df692df2ad44bb8a3b175a39cc76482bb17b225bc5b94ad19b9a289479d8b7516a605446664b73975a39cc76482bb13de296c6348f050f06305c68e82ef1caa109c65a4bd99e762dd42d18bd8990b37345cd8c84947737345128bad1ce63b2463c894d14b631a479d8b75147a277451f8a3b17c2275c5c58b7315a22dcc55a8b8b175a39cc764894d1e76276c51e8a3f1cee3b6c084853d1abe19cc1148bd718a23b446e4895319a12b465c68097171227bc2eb8cb515a22e4c1ae84271212003c0d08ecd17ae31445e88a21155a21dc5cd8f371eaa30a273bcdcd144a3cec5ba8a3d147e024c4f78e770c462f4c0848d5e96e72e2c6e68a25175a39cc7648c79129a3cec5ba8a3d13ba28fc5f089d702b21ebc5c48b8d0126175c5b9862317a604246af4f2f9b9a276c4a98e551bee2d6c7974e739b9a39cc56e8c29145a2c2465b8e13175a2954677899d1bd6307a677cbad18f239cc56e8c29161232dc6778ad30012344455a8f050f063cec4a68edb05be260c51e8a3f182e2e7431e8b8d0a7a11b46b04f2f9b9a1e9c7974cef9b9a39cc56e8c29145a2c2465b8e13175a39cc56e8c29161232dc65f8f3b129a3b6c16f89831b9a28b44d08cef178e296c6348f050f06295468d8f0d19e63b3473c8deb183d384e45e8e129ce7373479d8b75145e39cc76f8ab515822b1c2a189a113021b7c68d87831e092b1e5638c289ce725945a98bd50012331c2eb8eae9dbf373479d8b751dbe259421b8e72958f2b1c6e64edf958237343998b5913de296c6348f05062228bc79d8b75086e3b7c65a8cb90f4e2e4c3ed8f0d1caa3b345958d4d163630a419589c2958337343998b59145e2e6c5604e139b9a2e6c6de8c5f00122b4a7aace551e0a2c6c59580e306223532563ca250e662b1a76ccb09196d3abe4f78eae958f05444f785a3158d372679d8b751b9a28945a98151199a240c6e4800918be28fc51d89d71d3a1f9c76c822b097a288422f80271c263d52623cdcd1e762dd40648e7292cb276c79d89651b3e37dc6fd820d188d3b1e58d8e16992322f46de4def95f637ba788cdcd16b23c4265acdcd145e3cec5ba8cb499a330a42938df69b9b37344a68edb19a227744eb81d7055225644ab8c9096133cec4ee8be113ae2c226a2c1591a3534fe79d8b7514b629643f38d3f1db20f942848d4513f92c2603b87ff16112b7679d89dd17c2275c228820d161337d45c44f179e76276c6fd8e891ade3c5c6cf4be79e76276c6fd8e891ade0e2c76d4a4f886a2d5479d8b7514b629643f3871517ce293a5e6c12515ad32fe79d89db1bf63a246b78cbe996f3cec4ed8df7194e32fe32d8eda949f35146c24dcd886e276c5b58dcd19a2293c65f8a4f1b9a33445b58a3712f22c5c79d8b7514b628f451d8d6312ae25646348f05024e27bc6848cb7001e2e4c2dd87db18a23b345568b9b125a07ac4928cd2997f393c782812712f228dc79d8b75147a28ec4ab8959197e2e6c55683c1179a2c22527ca29149d24de49b89331b112fee51b8a7517f537366e68c2916d62b72778ca870db61994778491d934a247256eca3715ba2f4479d8b751aaa342256ecf3b16ea06842d18d589aab28dc79d8b750c4635540a88e0e9aab296c52c814701063a826e6ca29149f2dac79d8b75147a295451d8a4f13de317465b800f18a23734556842b1aa9337e56e8cde99df33bc7634eb98b823ae46f44c5798ae3132734ce691899329e6538da0985733bc61549fd93fa360a6c3c9fd1b0d36164fe8d84952727f45494d9b93fa366a6facca71be937de6538df698d331a462649b3989a31a47988c57159a2a9a4e6c9cd028e020c4d94947928e252c585496593b63cec09e80771d462592668ccef1856334273cc9051cf1256e2bc8dfe9c072ae47014e3d94ea38f26e7c21d1c21247659482950636343a589c971162533fe5c48cfe9c0f0c6c57a84251662320a5e2c5230dda34d45e28bb69b7b2d647044f0b95ea002c595879f1e15397e2eb8e0899bb26744bb8783024e103461a8231051e336c4918b00942f285c29849df9ab6277c56849f7827a3c9a616ca29041215146034e7d933a2ca473e4f078f5e3c1a631c971052a2c4a756ca271d59372e6e58c6313ee30b24eccd0113b13b165dd8dc1183a37e260fccdf19162fe45278c1e989b0d5c6268a5119be3b145fc8deb1915313666f8ec517f231346454ca791ee33bc6534cdf99be33746b88e5f1b79246e48d891711b624747034daf9bba02ea726c9511c9a390a6e0cbf1187a32ca69dcd3b0fe234d25a8cab31bd2292c5554e6192e6398460e8b4d16b6300c72a833916a1351620b8d44935336240dd8cda9df327bc21082bb1ab5280621b89ef18ba28045db4b098b463562752cb111d492fe62e0836718762fe45458a811512254c4ac8c3d0a362c2463a8c271e42274c77c89d907f226a44f78053145237046d78bf90b820d9c61d8c0112a630f428d8b0912b23be44ec8c751cc228a44f78f2107f22a245458dce9b5f399c22286571aae188c48481a1184a))))) (q (q (q (ReplayFast.packedGroup 6 0x33845674f179c22280c67b4dcf944e373a614ce7f03ae0aa467d4bdf886e2f7a4e0c4d304f633025b3ca770c4624240d08c3319762a4c4028b6694d329a462549859cd222b44b98b1910c226144e08e1a97cf27ec4fc8b329c6727ac4f38d9693bb27746254cd399a62bd45778eba966b2cd45644b6796ce0f947194cff91b627ec4fc8cfe9dab152c30089b51daa31a46258a85151637aa539cc751cd2049c60e8c431626300a70fce69115a387a56ac44515a92efe5a98ead177e3aaa64cca7319312eb670087ce978b0a4c5e24d69915230246298a5514c634d250ecd2b153635226b3cd67143a35a26e6ca31115211346e68c14967b2b9459e4f1196b63aaa76dcb571d59329e1798a311829326660782a5046628c41e18d6497f338cc31549cb9db2272a4d3ced9134d393676c8e4c96a32d445fc4ec59db23b126e0ced91b81311676c8c449ce33b647384c019db230026e1ced91b853afe76c8ebe9d6b3b6475a4ab395662fe26f4cde917f130f676c8c3c9b033b646c04ca99db232a26ccced91b31375e76c8dd69ba33b646e84a5d9db229726bcced91af1306e60d8bf896673b645994d959db23652633ced918cd276e6cf8e7e93af29e47194e0f82a21c347074be18dda148c6744c7b95fa2d22724c65713b13a2e51287fb1d152d3e5a78e489e1f27bc7874bc3841208cc5f18bc318593a4e2268c069403148c5004b8f90a637fa548ca790af22a42665c12514ea09246654e4985ca0b842228a2913de074c32b8e491d5d2cf61708ced167a2e3a724ce490c462cf47494cbf8102207c5948d4c92b729b43e64b6394ee2d8c4ad49f593e227d45a44c73824a263a574ced91d7e187c5694a999db23afc4848a0194522802772c9271e993bae1c58a569763059c6254a1b8466312a5c4c9fb17122b3a6dfced913f627e46df4f43888a38c26accaf1041a3bb2529ca5317f13af65fc8a4d136a3af2507cdf515922fcc3e988951a023d326aec5590e2a0b240648d5c9d1b37ec6cf8e8c941b253c52b4d5d946635746a18a0d141e3d0c6ac4d5d8a12190c6638ed91d7e148c1fc8d5d1436351a737ce6f17f13b5676a8bf8936b183c4da89b917622a0c5448eea93bb183c5d88a83151237aa7a3cbb118ad337e62b89b714293be676c8c271bf635bc4fd89f91d7e2b3c4848ce10b463be252bce4312d727ec4fc896a93632ad436a8901140d26de4db89b1150a295c5d949659c863a326c5ce2f1b1529565158d649b9731446e5840b1a6129665ae8b5b1b3a310c6fc4a5b875a302a746c9fb13f23a32529ca4d1d7b355475e8c4a98d331a452b8a5318953cee341844d0e9e28c47658dcd97d6301a554c987131a11526f5c9b513723baa4bdcd01123625ec14a8b1f125a0aa47a64af78a462bda4f6cd8f17ae29b43844b879312261c6914ac3944e294452983c31b3629cc0a38d649cff276473f82a903ae2b0a71dc8e105263762724c1d30cae39225faca27043a2fd2718ca2709de38c2678c209145233c2674cb6f173e33a24a2c973128925265ac8a2f12913d3667d8f4c9e43256479049af935e38ea57ec9f515f929b653689ed170d2f665ec8aa91bd5312e5ec8c4b1bd52856554852c9aab312c2964bc594522f12655ca2f1955353e51a8d4e998b28bc6624c3980ba30e2757ca291d5d2fee2e58bfa931f28ac4c74f13945e3c4a64ac4ef19292e3e5a78b8e98bb27bc62e4cbd89de32f25efc24117bd3d165128f449d9728c47654eab944a3aaa5f2ca2f17c93a964b98ea4939b27343074f37945a3cda78eca2d1e392ed65138bb49eb719947ad4e5196fe3942723ca2d1c8d302e36d889d09a635a46058cc09da7196c4c24eef9dde3502685c9f313ea342a526cbf9149a29447694bd999162fe676c8bf89ce7130c6484d63963605946754ec3944a2d347614ed99db2358c7398a7517b235545af8a151ce63b646e68a2f1e762dd452d8a5914aa1ccc6848623184a3a8462785a30492014c03f4a5594aa39cc76c8f3b16ea25947a38cde9aab29547398ed91e762dd46aa8e7314ea358c76c89ef1b9a28bc5b78b391e762dd44ee8b590e66342465c890903422f5c6c98d97186608ac2d18f471dca08bc57e8d6b1532290c59a8ae906f231ca6aac9651e8e337a52acdcd1ac63b644f78a2f1e762dd452a8e731db206845e88d5494ab168c6ad4e7394b639cc5d88c569ac73b642e58d6299bf295466f4ed99b9a28946b18ed9197e2d6463d4cbf9db232fc6138d631e7627745f089d713b61c8c53a8dcd1e762dd44658c9893b73a8c4ed838b10c2329c5c449db9e76276c6fa8df70a4e3b6a76cca551db2358c6e68a25024a3c4276cced919bf2eb466f4d639ce6296c5d88c56997f295465f8d6317ce30a46e68f17144a2b4c1838c7f1d92293a6b1cbad19bd39ce6b18e729d93296c52c845d07263a82739cbad1ce63b244a682bb13de37345128a5b18d23cec5ba89db0bae282c65a8c5d06ba109c0078ecd18a232146238c291e0a254c72a80e3062233e46fb494d975a39cc76487e712a6253476d8dcd144a3cec4ed8c7917363b9c3088df698f32eb47398ec91e0a1e0c4a68edb130631e44d08a3b14aa346c5d28deb183e39e4766835d1a7d3b9e6e68b591dcd31e65d68c791ce63b244a68f3b13b628f451f8b8d156a28ec6e68a25175a) (q (ReplayFast.packedGroup 6 0x21847214a838e1e254c7474eeb9cce358438789d89ba73a8c7528bb8928f267455a897715f239f43e08929186a0a3c6c44ee595f625c414a8b1f125a24dc68789471dc9260e6e98982947b28f47754ec7947a3b1a5b3ca8316cd3bee77d8e68964f2c9c7344e3f9c7e39a2752ca3d1d493d1e5418f46928f251c7344d63947a358a5c3cad1170d32fe6e48cbe93632b444d84d599ab239a269fcd3f12f537be6f78e68926f24dc7344ef195063bc2703c96f1c0d3c2e4b78f0a925724ac734491d923a39a273cce791cd139f673e8e6894fb374c53e49cb9506272a631cd3f18c527de51e89f693672a0c4d94e61947a39824e6ca8313992c4e69f8b129dd328f47744c4595063112783cdd31e0d251651e89449ce32a0c7384dc39506370a725ca831c952c065808e689e732a0c79c4acd95062b327a9ca831ea53a9e51e8ea69e5b3cb47344eed9dda39a24a1c9431cd13a865418ea09e2b2a0c78a4d2595a23492793ca3d1e4d2ece5418bb29a1f343c7344d139a2635c2675ca3d19d5343651e8d0c93fb2a0c4fe4d8595063612549ca831525366e5418d9a9cbb2a0c72e4d8195063602654ca83195136665418d989baf2a0c6eb4dd19506374252eca8314b931de63b8d70950f2a0c5434a3f947e398a67ccdc919f139965688e6496172c2c7344d899b1239a2553ca83154d2aee51e8aba99b734fc66d4c419e5e3102496cd3f1259386e51e8e1a9c3328f470c4d4d9b92353270bca3d1c2d385651e8e149a4f28fc22a4d2f9b9234ba641c96f190527ce4f98d269a472b446914d2195a2348268fc96f1a3d2b664b78ad89a3b374c68e4d1b9ba6346a503cad1140d2ffe6e98bfe986b374c61a4c179ba6305a56dcd4115b534565c68d1493772a0c4dd8ed90e91270e4cb8ebc958f374c51e8e69156a25cc5918afb186a058c1478e171b122c144948d0e968728f466f89f69aa735847904de19ba625dc1b18759186924ce4998de11c4924ce49988b91aa5365e2068ebc9b0f2a0c53582491b0d306661d8d0506ce134475c4df795da2bc46fb49a9888a1fec6bd4cef97b631446774bc38dda2f0a673c12518e6339c57b4cef889a33ba4cbce69133a2ad44bb8af9081a249c687892313372c14583899a98cf18045b14c938e2a2a0c3f38c929ae335c46334cdf9506392c36f8c5698f328d453a8c1518f20a92743ce69164626047434be5969a2f9256eca8317562b746aa4a15942a2a2c66f499b9cd234fc4cd899713513cae51e8f2a9b6b36d473a8bcf1831356e4f785cb14ea356c48481a11b2e2f445a18ccc99bf2a0c62b8cdf175e2a1a633c95318ce2b145f88c1c9583286c60a4edf8192148c69a4cf396ba2d6c6158e8e9ebb2e346828989131a3d726b0c9531c8533be60389e51559269e5418e971a22309c6218e430a8a27644f786ed0412269a764ce971a223a8c7648c4313b228bc6774d11950a2a2c6454c618ff62d646308e1c9c27309c7218e1299df2a0c7518c271d2e390c62189d90a8a1bb410489ef134d384e78789d89aeb2a0c4d28c8b04f63d1c75c85431ae932de55a881511b624e465b8aa9134a3af265bcab511b60c6c75e4ed39cd224e444b8af11da5293e51e8451149d2c263e08ebc955f2bd45574a1190ca28442c84add996a2a1a77ccc27141a3be265accb5175d311e5f8851b16a62d346598c4718052f4e54180091a8a054450589fc9eab2ad44d28543155128865418a51078629d45108d64955328fc5544a218cca1b6c4fe4cd196c208546954b739c823aec5d387d31855357e5418b5b1672294469684d30de2366c5af8c7a9cef2d846964f099a062bd47844e6d9cda2fdc38789d89e1325bc6818b31130e320a768c9ef0dda0aec5db4dc9862239a26e9c7831cd12b464238e689e5f15cc734496f84ba39a25c6c6b51cd128fe1ea8e68947b22b47344d3f824e39a24f9c1f71cd135063228e6893e327c44f98d40983f1ebc4e78e26947710dc57b4f379e6e280c7084ee782fa23844324c7998fe13bc67e4af793de2bda498c39d02a22192749c5451d2524d656f8d15126a24c47a64d458b263ab269bcbe700122f526d7cdaf1a71278e4f18d36951319ec5db4a8395062a246f54983930626846a24c8f917a2d644fd89f90e5a323c3a28c5f157e2cca614cc2913b13bae7758a4e9aaf279c4f48d569e0b300c6e08c478716387a5ddcc75184e37ec4fc8bbb188622544ed4bbb9bf22eec6ce870f13b1383e0048e0e97572a145458baf1755321616689d69d9b30f428d4cb595022a245d94cd39a0630f2634ccd318d137ae6f58c68991737ac6344d759aea0f545544d75951217046ba8c8a9de326ec77849b3937626ca730cc69161a3982799cf3318d1392e4dd8e4a9de73bcc6344f3993763ce2786cf0d18d12b364dd8acc9ea726ec7a94f319e6231a278ac9bb1e292ece4dd8bb2954b2a946344bab975631a26c6c9bb1b1926464dd8990950f26ec5434e539ca631a2658ccb118d12a9e4dd8aa69cab39546344e3f80ee38fa715cb6114f20f947154a0b8a66289c708494d9696373a527cb1b12fe386a593c55d1df72c9c77d4a1d9db62d5c4818ca114393b267518c271c8539267218e491d1d2b5672a8c699376183c6344b3d98262cf24f5c9eb13d2084a630cc6115a9338660783c11a7137fe0338dfe959f) (ReplayFast.packedGroup 6 0x146c61e8f33131a261c6888ab514ea04941358ebd13ba349c6398dbf0549349e46d89411596269418d8d2716d63a7c60c4cb792a63ccc75c8c271c82354c65b8ac5184e35846a98e411372255c7998eb9174a34744ec892518862dac6268d530dda30b45ed800f17c532de55a8cb71456269c48e8ebc924b2be458f8ebd1652249c14a8c631a9a34bc68785fb124a259c7118b0b135e133a721cc1d17e2146c6598a4f13ee251455d8e431d1e300c52b8b4f13b12fbe1358bef0fb62f2469c4a0d9bf635bc58f89711d7a247414a88db12a224b45064dff957237fa538ca711572019c5d68e3c92bb26844c080e31a352bae60e8aeb10c225746e08d251a0538b66688e0899e737ec6cf896a92a325444b24d6592ee2c6c0718e1702c630d265cc9ef041232e24efca2913de0aec21089de99d71d64675499f8362267c61a4f5b945618ac6078bdb1eb60a946b24a0d941a3d3257acaf5033a34965988c829a8b14cc5ab8a2702a23844548861e960f317c5b58e1c982f35345948ebc9e073ab46fd4d0d9632218468649e7944e2d4c40b8e9c9d5b3ab461349e993d2279c7814c91917a324462d8d3a99c333847044c1d983a2b12756cecd18e9282e4658f5318ad247e22e83931b352a5e22287d1073a247c54b4af18a9616ec69a4e0798760d9c5c9842709ee381a776caf11dd9367668e89d8959f2ca45614d878dda2b9a6b2cd871ac92c765488d9894bb3b8452e4ae78a8a27bc7898b41041215145128a3b1672242477089ca955f2e4c2dd87db155d35ce2a18f0d1342346a5a2c52307f2074c5a28ae71ae52abe5578d12958b254c5624a81983629345258bd893c710dc32b8d330e8a331c62989e31ae53cb650a8c571bd22a9c7968bb29bb728a429184371bb628ea68ccd1915022c72703ceb91c0e340a4fdc9fb13f22b3a61ccba71c8224b46154deb88ba0e4c6f54a59988a2f2a56dc5930a6637aa605c72314ea1cfc4e08c0b1982322c24e83e51eb5270668883ad13b9334662f8629181e34446688d85138227724bace1f1771347646d8c371a3a3d1c74b897515b62d5c75182a90e1e296256dcd111a3a3d1c53a8a2b186e27741e183ad1cca35946048d111a3a3d1c61b88db12a63a5c4ba8ac517a63a8c56d4e658cca1b6c6454adb8552310a74bca2b1a2231345ad8bfd18be303c1528a2113b925d675c845111b60aa44a2870f1a2234747a38a75186e24e44ba8c2b1d2e31d45dc851b05ca30f44a98e8f0ba62b6c61e887b1a0a3b5407f85bb02722f3c50e4adb95b639945b587011726341461c89dc9d2f310c4a98e96943b1c6469d4d1d91b63ae461b8b9f1a3a337c50e8ed50be6254c49c870f1d46309c7478e971b3a344475e85bb13ba04e450589971d5a310a50eceb911b625d42f9893915f228745cd8ebd133a305c1478d89124e2c1c6874a1d9d72347446d870f173e337c6ce8c371a2228745b089dd1bd63514269817d1c76002250eca271d72347446d85f30e1e2e7c66f8d9d174a30dc6888a1d172634945ba8cf7120632846968cf31d7217cc50e8b931a4a2dd453c8a2719ee31fc7168903194234b4004861f1baa0c1c50e8a391a220e740a889dd11c2299453086f10b0614c457e8a1316922a4c59b4cf39bd6134c4ee4a0b93422aa418d8ebc952711141f88db8943b34446958a1d000e061c5498c7f02a2282a68ecebd11b624e475c85f312ea254c61b899d1a36365c3878b9b1a3a34444ee847515b62dac2288b87172633cc74b8ead1856310c7478c951d4528762c98a1c9d5b28947048c0f07820a4c69d4c3791b62b5461b88db15aa0aa475c870f12a63ab45d283ef0e7a3b6461e898b130e26d46fc8d831a053ab646d8eb912a63a5c56a82a9149e3ab47518c430e1e309c7478d3f1462368460782a518e530de7a38ebd124e39f274fc0ff1d3e30dc5564d839596344453a812504d6360c5188ac119de1f3a6c1ce971856310c7478c791d4537e657a8b2b1a3d34fe68889dc971f2ae45c74c4d9a223132756c8db0e1e293c6ce895305523ab46158e8f17ee2b2c0928c789597344434189dc97ef051c0418dea95870c6c4954ead946a34444ee874f046629243158c5f181e350400482a51d5a2b0a6cec95316de36745a98b551d1e0aa46154d9d9d2e3a8c6138e431d1e2d646148c429db3236c387851b18ea3b646ce8cb317ee2d641548aca9db3146c63a8c271bf635bc46d870f12a63a5c7478e43183a2fc46598a351db2368469f8c429b3b309c6fd8b6f16a62d546ce8d9f1bf230a46214d3f9a7e3af26d0cd110ff636f4626c23313b93b6651a8d110c56317c0048d411c22280c67e4d41828e020c6cd4c479b3a37e460e8c471d1d398e688816713b939b67368a83196535c62268e749d6324c46ca4f1d956a3af44d28d1113ba309c62f8c0918e63d1c78e8d1113ba30246398f471b2e33ea78ecc2b144a205c0b38f1d1d623a8c56a89811cfa1f0407189011a3533ee5b58cfb11b62f9a639c68318e533ee6138c750a3630f455a8ebd1cf2340c68889dd18a630244a0831b123a2b5476a84f704d631cc69c8f470fce3d5475c4c1594ea049476a8c149667236c02a8cfb166525be7158ed512f718a42138cc09c5734444ee8e2b09a6322a524c233149137260d8875915b92a0e5688a8313b12b466fd8d9f1e4e))) (q (ReplayFast.packedGroup 6 0x392c55a8eb91aa636747878e971686399a721cc1d0a3631d46138eb91c962ad45df8bf119660fbc7214e4b9cc62efc7258ea3184e2b0461e8a07160e303c1528ecb1e8e3ae45128ad718be18a475e8b87133231325c3ce791a062e1c5ad84f71d992e1e56a8acf1c81392e5038b07181e0a947658f471d72289456b8c5f0c52392c4c08b1516122b545ad8ecd17262e1a560cc1d140e2c1c60782a51d963d1c75c8a2515ae2efc5f8851b196631d47258ebd1302309c58a89991899392e5838c0f054a281c5128eb91a22337c1f78e4b14ea2b0456a85291eb52c1e5128d1116d6301c40b89dc989b28fc4a08e4095af281c5c5854315ae3d1a6cecd531ac2367278bcebf0c3e3c5a5dfcbbf189a2d4c6888b071a22317c5e94b079e222772626cd11104627725dfcb53145a2efc7a38c4d160e261c4c48ad515b600247078cf71d7230dc5ba87a51a4202047284c4d9a2227744f38ebf0c552efe68889dd189a2efa5decb571db6134c5de4dbb89261efc6dd4cd1884e3342716ce6316b6109c7164bb786e22eda766cd1113ba330469584d316c2322a64ccd1113ba3af43788c9915ea3b3264ccac518ea310c4938d97132e29cc4a08f549d57218452b4bbf97ee2efc5a98c8b19323aaa703c4f71726381c6818e8d1662261c4828aef1905373e5ab86f11b9e2ef65de8d2c9cd7261c57a4eed9c7e3bb47464a5b9a22277476a8a0714ea049452d8c8b16c239ac0928629093a30246298c851ace298c6984e6b998229945308d6709da1f3c6428e6a9d9b340c7664a079d7a2b1456d8bf71e8e2f9c75c8a071a222774595882316b63aac3158d7511b63afa503ceb717ee3d1c5d28a0716292f9e595821504f6322a56dcadb1655281e5fb8f47081a2e6c6ba88db1a222fdc7a3854313ba2cac5d28989130e30047208b87140e30ac5c9809f16ea2d6c75d88bd17ce22f45958b5b167234444ee8bf71e8e2e945af8a791e0e22f43df846d15e236fc1e04f079a0a3c1c78e8eab144a1d143158c5913e238cc6bc4be79916134c5f387450c5234cc55b8d489a032fc460e494f92ca30f428d496592ca31d46134965922e253c4b24df592a637d24a8c95118ea309a726ce4d1a01254648a89509aeb25045958bf71e8e0c6c51f8d750a86085475c49b99daa003c6288ebd1c0e34ea595cbf71e8e2b545848b2b180226e45678ebc93732b145958c3d0a3631d46138d611aa630044dc895715aa2e9455a8e611d72347449289d91b0e310a595cbf71e8e2b545958eb91a4637ac65c8c271d462c246b2899d1d7932e65628b2b1d722b546918deb17ee3d1c7208d531ac232e46e18ad51c8232e45fb8f47174a2c8c4a38ebc9b873a8c6c889d91b0e270c6214d91958a1f9c68882a91eba310c07f8e63089a28942a28c070c56303c6c88bc70782370c74c8c93172631a46814cb997ee3d1c5848acf1d79398660e8ac517ee3d1c4bb8deb15aa2e945f8851b196631d458d8ea51c36309c6018b751c82354c6b08a0d188639840ae8cb913b21c3c7488e6699730aec65c4a0d941a270a691cbf71e8e2c245d28ab5130637ac4a98d2316f22bfc4c08cd71d923c8257fcbf71e8e2c245d28ab51342346c4808e7d1d79348e5628bf71e8e2c245d28ab513423adc68d89011cfa3af26edcddb13b12cae4c3895313122fdc7a38ad516122e945958d031a462b5457f8ba517ee3d1c5848b2b1a062e644da8c3b18c2305c6888bf71e8e25dc57f8ba516122cac68189b518763af46258b29133a35346978d1b186a02042fd847f174216942f98b9d0462248470d8d050bea30b426f8ea31ca22ed475380091856398c6ec4c179772374c60b8b13172602042fd8921166a30ac13589b11cc634445fb8f4712ee2c245d28d1b18962e2c20589e718b634c259ac9531bf6354c6b08e67166a34744ec8657116e38c2630cac5173226e44ab8bf71e8e2b545848ba5184e39046a98d61124a34744ec8c43145e3af45948d4d172602046308e669a472ad44c18543162a25746918a0712c625f45c9808116ea28fc7098b811d46278c4c38ba513122fdc7a38ab50a86348c0408b09162a25b461d85fb12422e4c73189b51a223af46258acf0816324475d49e3985637ec6a98d611cce2cd44ec8b5513c526c65fb8f47133a3af258ac9a10a86346a630c1d318c12bfe61d8aff0bf6248475e8b1516422c6c5d28d1117ee3d1c5848b2b12a62e1473e899d13ba26c44bb8b01126526c64c48ab513622b3c5ba8e411d763b0461385f5006a0e8c5fa8ea295ff2c8458d8aff174a2fdc7a38b091656261c4aa895313122e145c38d210a8617cc6a8810d1bce3af473e89471c49384e5628953184e310c6a98e131ccd2c062f98d1a9267267473e8aff12ee346c61a8543051e251c4998b009657261c4c58b2b0f3e347c5818d4c97ef2e945fb8f331cca2b546fc8bf7196e3a8c7998eb9163630644b98f2b013a2e9470d8b7513ee374c5278acb12a6344475e89dd18e60a946178c0f1d8630b47244df99d7a307475c8acb130e262c68889dd145637e45948c751d46146c58d8c3d1a061e7c56c89991a9937e66138e411aa635846fc8d031b82293c67389d89bf31e7c6fc4ea784d6254c6fd8d531ac2399c59a89d91d4e1f6c4f14e49985637ec6a98e671c922cd46764c2d852a336a60cccb718ea) (q (ReplayFast.packedGroup 6 0xfbc4a68ea292733074562893915b63a8c6138dfb1ade3b5466c896512a2392c6218dc1160a3ae468889dd1d7a313455a897114b62e945fb8f471b2e26744cb8a731a363d345b586f10bea16943e98d051d1a1efc6dd85bb1439296e60e8ac51c9624e456d8ea318863af466c896512a2309c6e08a5b09ee340c4c38af494b72b146268ebd12722b6c7518c271c96310c52d8d1113ba3b5463987cf194233045328b6b1441296e7a389971c812bd66fd8d6f172616ec57a8e8d0fa63d32626cc1d1d7a24e456d8ea3184e37045828eb9189a3d1c52d85bb1c0d313661385431c82249c6264adb95b62d5c51a861f144e13b460a8f471db6127476684f70b762e4c76a8c8b16c234b44c38b051d72392c64c8b72946b3b3476a8adb1a22277451a8b6103ea322c76d817d001238ec75f4a359daa34444ee8bd71b1e28d476684f70b762e4c5ab8adb14722c1475c8e4b189e2ef46e78c8b14f23d645ca8e0518f6287c6a78d1113ba2d5c6398c0917a5353e7a38d4f1bb21b8c073895a9bb3376464c88db1d7d37665138b571a5a001c63f8e110db20cac6ec4d4f9d9a13dc2dd8b931daa2d5c56d8b051d72392c3148d2d19322dca4adc7bf12b528d67668b5715b628d47668ebd156a13dc7258d4f184e30ac63a8d970a3639e46694d4f960a3ae455a85bb1a9e236c4a0831b1ea9353e6798e3f14ad28d67a38a75024a28d46a782a518fe33dc5018e109d9b344476a8adb16ae3b3424e89dd0c52314c5b58d3b05263afa582cac51272392c5828c431d46289c56289391c962c146218ea316ae2b6c2138ed51d9a001c63f870d19ed2c165b587e71daa2c142138d1113ba3af45f3892718163d1c6cb899712562c3c64b8eb50176314c6ee8e2a9d6b34ec1498ebe960b3af45f38b6b084e3b543f38c0b1e8e2c1475a8b33000e38ae7158cc098173b545f38d1113ba109c53a8c0b1ad238aa582ced512fa365c4ce892d160a2c346878ecd170236ba49cc939084e24e46888eb71e8e270453a8bf713ba302c7158a6118122952507ca0f17e6246a49ccd111d6e3d1c4e08125127227744c78dbf054924e675b8f471272309c63a851b187a2dac46d8d1113ba3af41498a21172613dc7358d02944334444ee89c11a7602ec6298a2b18662882554c09d156924e675b8f4713822fdc6a989390dda2dac67449399d7235846a988db13b2367449c8ab5102a249c55489a51d793ade7258eb71b2e30ac6a98ac512b22ad44b78eb71d7a266468889dd1c96365c6218c750a3630f46158b9b11b636744f78437178a2e4c27b8f0892df3adc68889dd1c96365c6158b9b084e2f9c6a98e4112de0a4c6298edf1a7604e47754f279d563c9a75bcebd1c96256475b8c2b1c82354c76a8b9f1a2226744ee8ac705262e9466f8eb912de109c6638c531a76277c09c8eea99d737246758e1715ba058c4cf4eb7958a2dfc7258eb7162e270c61c49599daa2b144d08b7f1c963adc5918c4f12b2307c61a8d1b0f3624043d78ebd15f637bc49589371c6a2c1405e8e17139e389a60fce4b1b2e30ac60f851b187a362c7258c2b1c8225046b08d531a22277475e8293063628fc0ac8b6b13b226e45148ed09b173ae42a18c4d13323af24acce4b12b2365c1938c2b189a266475e49599c9625645828b1718563af45618e4092b32b1460f851b173e337c75c842712b21d6461e8c4f13422dfc7258eb71646344461c8af912823a1c6c58e371892377c6f181cd02a6376c7258c391226291c7258c3912aa254c4c589891d721f9c61d8a0717462e1468882a9112a2dac6728e1513ba3af47108e791586216c0388d0318422c3c62084b517de24847338cfb07fe25ea6edccdb1856354c6b089dd1d7a0a4c73c831b1a0628fc13581591bb5307e5628c4f140e2dfc7258eb7173e25444b28c75184e310c6fd895f1b2e2c5c6b78b6b125a3d3444a89411d0e38d405e8c1f19be3ae46a98d611cce30a45ae82af14523b447668ca1001d307e4d08c351a36307c70b4e638716295a725ce4b1cc63a5c55a8a0717d62efc6688ad51d2e2ad45848ebd12ba240473e4beb9e8e28c471e8beb16d6398c6888c07102e27725dfcc1d1d2e2efc5128dc116d6334456a8ab51c961f9c7318d1113ba3af440b8c07181e0f041528f0f1e8e2c2473e8e791702340c1ae8d3899a33a5c55a8a071c961f9c7318d1116b6109c6688ecd13ba18a46298b6b1c16299c69a4dcb8fce0d7425a8dca9d2f28946888e971cc6277440b8b6b180d3a5e74b8c0f078218ac7258d1119263a5c60782a51e1e3d1c5128e4b177e38b43158bbf19ae35942268ebe9c5b2764716862b089a3afa716ce2d1b2235947514d91984e354c6c88e40992730f4600851b18ea309c6a98d61192627da668ce631c962d6c66849f793b21c3c7334d65981e0a947878f47144a392c7168ad5161235944ce8ebc9d2f18ac6c38ebe9c972efc7258ea3184e3a5a721c70f0c6e3d32725ce631c962ad475c89451d2e309c5dc8ec30c563afc7218e631c962ad475c89451d2e309c5dc8ec3181e0a947878f4717e227dc62c830f045630f468e844d1b0e27644c4898d1c9e174c5e78d050b4a18f456f8d1516da2e0c6bd4adf971a2b7a74bce4b156a354c6c38d9c9e1f2fdc7654bf1974a3b2c66f4e43983a390c56a851b18ea309c5df8bf11966) (ReplayFast.packedGroup 6 0xa9460d8ecb142a25a46c08ceb19122c44557c2e1180525a6512854516b63a7460783c10f4e18ac5b1830f089a0e741498d711a760d1c2138c03128a2aca721cc3d0a3631d46138e4312d22ba46fd8a0e97bf27bc5ef4a0f92a6283a61dc7d3112a3d32781cc3b1e053ab661d8ead1d1124e649c8aae93f7253c4fd4c1d983a30ec7824ac594e62b12762cc3b1d89370661d8dc118393ba67748ac49be737cc60e4e399c9a38e2689c9391a2530f661d8c3c9887310c5624c77927231da7a6ce4d129e3d32601cc03183930166028c1c9517253c726870f15152a5661d8ac5187a146c63a8c4293eb2a544fa4a8b8c6e3d325eccc57136e2f62721cac5187625a46fa8c3d0a3631d46138c4316a625aa737ce6f1bd229446aa496b9c9a253c6fd896b15d234dc6cf8e4313f52a165428a8b1de533ce61d8c3d0a3633cc63a8c2692d325a45668bd2936f2a1c54589b7175d3b4e5648d9f1da62762566cacd129a3372566cacd1365337666e8acd1365337661d8cdd11b62e6c61e851b16ae2a9c63a8ad5184e10346fd8dfc959b10345664dfd912a315c0928c7912a62b225abcb571bf9337662788db156a337461d8b7911b630f428d8e1116aa2eea708cc3b02a2289c61e851b1c22002430f830718a637546048b9b11b6375c4c98997179a0e745bc88db13ca30ec7818e7e93cb366464489e513c22eec2dd8d3a979b2a9c5e68c569baf30ec5268ad51e06319c73f8dd699bb2e944d98acd19ba39a2566cad5159a294a73fc39d11b627545b588951cfe39d42228d9e97a72b1461d8a2712d22e6c61e851b073a054463a8c4316a615145fe830f18be30940048c89199a2f4c4ff8aa71ae2312a63fc6f100be2dea4b4c96911b6289c63f894d174a26cc4be8ef7134230d468d8b9d1716266c57b8623034230945e8893117aa2ddc5868cda9def30ec61e851b16f22b1408989ef156a148c77b8a7298ff30ec4b48c3d0a3631fc65e8ba5136631d44be8c27162a37ec4ed8f5293372e944be8b1513363d4a4a6c113199200246638b6b1d5d32f661d8c3d0a3632f463a8c26997b31fc6fd8cbd158a30ec6fd88db18fe2de461e851b1e62266c5398ad5129a240c1838c131a8932f64ed8ad516ae37f24edc93911b6275473c889516d6344c65e89da9bfb0e740a88a271c2200246ea8dfd12063284183861f18ce375c470854b1dce24c47508a611ced266e4b8894115f2266c5614d4598762b140a88c3d0a36293453982e5068e2dec37880f513763a843008d4494b33a244ec4c7f91b62ad463f8ba51366265c52c897698ff30ec61e851b18fe31d46134c7f9bf63cc463f4a59959a294a63fcab518fe30ec5628151156a2de446d8c3d0a36265c53982e5129a2d2c1a3861f1206304c5bd8ad5149a1bc463389ba9e632d545064c7f98762b140a88a2716f230f428d8e1100120c1c63f899316d629cc6ea839d05ca0d1c6448e751bad31fe61d8ac51206304c0a88c3d0a3629cc172834716f62b545268c7f0de203d44dd8bd91b0a11e46a24ad5954e294a4b4cac51876289c4ea89d3187a146c4b48c4f1e622b524b4cc3b158a236c61e851b156a25a45d289b318ea310c52c897692d325a42a28b53144e0544708800918be2dac7064f5394a63d4c5a84f3780122d4c5168f3695ab2b5461d8ac5187a146c63a8c4292ef25dc57c8aa714a6267461a828f06c6394c5928b2d1b1224a46874a59927205441ce854516a625dc5d28a270b262b342998a59199a294c502899d186a346c31e8b8b18ee24646cd8c4b0c56208c788496998762b1461e851b18ea310a798cf31073a054463a8c4316a6151474e8969089a18ac1878c5f184a00247588ccd13fe36d256ac54516a6289c0a88e110012317c5b58e0c94b3151451380090c3e317c6ea8a59073a0544644494f9876253a726ce4d187730ec49cc36712722b5472589dd1e8e2c2459589c31aa630ac58f897d18722b3c75e49c3965624e456a89dd1e8e2c247258ab512ee354c6158b1f138630e2733cb1f02ea336a595c8db12722b544ee8f4716122cac5678ebc941b254c5074b2b91b627747a3893916562b547258ab5141a254c4e18c2b1cce280429186231212003c0d08db1178e31445e88cc91d46038c6e98b43169e3a3a733c9dd1e8e236c72589c31856358455a8a0d18ea146c61e89391656399c6ce84450fa227643f387151a7a3d746178109086a350a733c8db1ac2399c38789d8968727747a3893915aa038c46d8a0d18ea146c61e8b0916863ae467c8e991a0533260a88cc8941b2b1449c8ad51c96309c5068c4293bb34444ee8c730f9e3144276898915963afc1498b6b1a7526265628b931272392c4c48c4318ea146c61e8c69158a392c4c48c4318ea146c61e8c2b17c22ad449c8ad51c822b145f08ab51c9626246218c750a3630f46158ebd04d62e640928a75130e26346938d529c83340c7858e4098d33ae438a835d18d2340a4c4cbe1156a24e456a8ebd17260a5448e8e791312262c6008ba71876340c49787db0a6e3aec490861d1e5e2e425f0cac517262b2c49c8b2b1c962f8475e8d1113ba2e4c5cc8c73054a31fc6318a2b1596354c6738d9c97c33ae438a835d18d2340c61e851b18ea309c6218d531ac227545f08e7e98c724e456a8b291656392c6138c2b163e0a546318d4d1772)))) (q (q (ReplayFast.packedGroup 6 0x309c5a9896a9493205c5244f298af2006c21b85d71e512f5e0a3808313f93a765a98e9c9c8f391c61e851b18ea37046218d8f8a8a2d4c513844d1e8a18ac1878c5f181e363c5eb8d93184a00240a8839d1946322473889ff1ae22f3c6548a6d14ee15e400d8dff1522290c6c281cf153a285a664ca2714762f046644e47987a146c63a8dc118863cdc2a28c5f16d6391a6a9cc3d0a3631d46138d531caa37ec2dd8b45127a30f428d8c75184e35846144dfb987a24f446d851b18ea22546138dfb12a62b2258bc979162e257c55a8aa901f2336c49189951b1130760eb82a91e992a5e1498715152d24f649e8c3d0a3631d46138c1c98b31ccc62c89489c330c3c6128c230c5630f428d8c75184e28bc58c8cf30e6631645ba8e1b1c322c445be8c030456342a58ccb191d56386a685cd0b13d636526abccc30e66316662f8bdb18b21d140078d56927b24f47218d191b0e2fb2721c93d174a390c61e851b156a2d6c74182090dda27bc7408dc11d4a300c5a68be519e2317c5ed82ad001e10845f14e83956a236c5d28e83154e2a146588b9b143625dc62b4cb19d0630f428d8ba5156a390c6e08ea518062d344b98c75184e2a146588545144a2ff4315830f18460b841a38b7b15363bcc5d780ed1c322dd47488ad11bee2a4472e4b5b987a146c63a8c4297db390c5f68dc1154e2a145ad85451c862fb46e088db174a30f428d8ea51b02300c5ac87fb157a174c1878c5f184636dc3a2839d05c23a2c7778b7b1536299474a4b5b96b618ac1878c0f054a15145128a85154e11345d88b9f18ae332c6398b1d1de52d6e5128bb11d252fb65f68dc111b62d6c4a08af9174a30f428d8a250a8a3a741878c5f184630943a2839d14123ce47788c450ff611146bc8c0316223a944b08a151bd2356475689d912fe114470d4c4596b6236c7818e9d0c5628244db8c451de23ce41ce8c0f07820c3c2a28a25174a3c142268b9f16c628546cc8de9052635c47698d3b16e22c64576813d172627ca736cc3d1cd928265ad88db1d3a18ac1ce8c5f0e8a0c3c6128c230a8a28944a08af9174a30f428d8a090ff611146bc8c0316223a944d68d9b12c2315a504cb5b1d3a18ac1ce830f184a15145128ba5089a3c145cf89ad141125864c08e871c2e25845be82129af30b845bd87e91ddd28266cd8c56973f0e7461288db12822be45cf8e8712c20e441098a9d141236d2782cc3d0a3631d46138f031e0a35e26cdc6650db6366a74ec545144a3a7268ccc3d0a3631d46214be397c63462741c7a7174a2ad47218c3d1b823a9428d839d144a3a0c1878c25184618ac5ad854518060b841a38c8918fe319c6cc4d7995a22762674ca2f180e19ec6744e599286295a6abcd571cb235e2655cb751d5632ac679493d987a146c49e8c75184d24f656a893c93f337d44fc8b88927b254c52b4cff9bea250449e8cfe983b254c52b49fb987a146c4fd8c1d14ad2fb61fc8bec95ab30f428d8ad51e762b546e48e43140226a43768ae69e7731d46218d870a8a289446d8e431b822a9c5428c4b17362be479d8abd061e0e742228d709e7737dc55a894116d6301c1498f3b061e315c6128e87073a25846dc8a09042537de7218dc1187a146c63a8c2711b637dc62389d89403264c5cd8a011d0a2e6c4cc8b5c9d0b0e747428c5f0c520c3c612862b0a8a2d6c51289ad1b323b9c5048d709dcf26b45088ee714c239dc6cd4b5d9d0a303c1528c5f0c521d147658b5d187a146c63a8c2711b63c0c6e0844d1d0a18ac1ce8bdb001e303c15283c1061e264c5418bf118de26dc6cc8e750526311c1a389ff1a7627646018917172613dc7448aeb1c3d245e46d89171b3e3a6c75789d898df264c62b8e6f0eb206c421387e7175631bc6cc4a01987a146c63a8c429d033a045ed800f140137266e48e4314e626447218ad512d229ca6e4caa714a536067818e431b8237dc78289d892d32e6c742862b061e30946078c3d0a360e741528545144a319c7658c1b142a37044b48d811b9232247528aae95ab2b543768c3d0a3631d45738c4295ab30f428d8ad51c8634ac7218f1f1c8630f428d8c751b8233ac6214ad598ea2b546214b5d8ff611145ae49a9987a146c63a8c4295ab151456a8abd18b20e744d48a85154e0a4c6254ad5944a2a1455388db15aa30f428d8c75184e37ec46d8e431b8237dc78289d895ab2ad456a8e791586312c6898b0f165a059c5528e9314f2160c5fc4c478a8a28946fd88db187a146c3878c4715923a7460e839d061e0d1c6b84df792e630f428d8c75184e37ec6fb8d9f1d12343449f89851ca534ae46d8ab514e628945ad85451322264c73c8ac31a262c3c5b58e1d0c560c3c62f8c250c520e744d68c451b3234ac6968d5f09a619244eb8d9a9323151446d8ab512822be46e08b5b144a2ad474e862b181e319c1528c1b1d96285474389911c9a38ba539cc3d0a3631d46214f1f9e3e370461e851b189e15145ad8a25073a264c46d844d0f4e3a74315830f181e0f041528ecb14e6251446d8a73132626745638de10362337c5d58de91b321f9c2138c6e928b315c4db8d99052635c469d8347084e300c4a28de894e728546e4899d158d3c7e61e851b18ea310a5aecb5d0b761e9c78f4f059bea254c5458ac899d715145ad8a2512e60e743d38e9d0c560c3c6078b63184a) (q (ReplayFast.packedGroup 6 0x3b147818c95141926de6e08a53136e29dc7818e7f17b2236c7818c431aa602844be8a0d13422dac4938c951a3606ac49c4ad393f2310c6fa81d705523d32540ca15150129de61e851b1e06310c5bc8d53156a39fc5ec8a77014228345628b6b15a632547a182e5073a0c1c4358a9294ef310c78189bb141a29dc2bc8b6b088a2b4c64e8a8c9cff310c5068ad31cfe0c1a621cc431b0e25ac2eb8a989b0f25ac6c38c4292d7310c6a9896b1ce628f45d283ef003205945128e6f1756312c50d88171462329c5b58c06947b25ac51e8e73164e354c46d8b7d159e2e6c4d689b7188628c459389931d2618ac6078d99054a31ca4d6ce73188625ac4d688db16fa310c7398a3112d62dfc61e851b1d4a300c63a8c271cda35646478e6e9ce725ac6a98d5512d628f446d8e73164e25ac5918d531586251a739c9b518ad35560718a2518ad28f651e89f896fb310c4b58b7d1569310e61e851b18ea310a593c96b164e35547398ebf0c552c9e61e851b18ea310a6aacd531aaa289459389b71ce6398c5178b591aa635545128b271cc6331478a8e08998b33147398e63156a30f428d8c75184e2ce471f8ab296b333cc5ac87331b7a292417989ba964f33147398e63164e2c644c08a151836292c5ec4b19987a146c63a8c27163238645ac8cf2964f35546628e731cc62ad45938981142a306c5258bd8964f30f428d8c75184e354c7638b1914ae33cc5938cc3196a08ac2658c02967329dc4f78a2f1672175c21b801b1cbe15e46038b41168e2cec7008d7f03422a226aace63145e354c6aa8ba501c60fbc00c816518ae39bc5d58ca71c1135567398d551d7e18aa6aaccc5156a35547378e631ce62dbc62b8a4d187a146c63a8c27145e38fc6798733143636f271fce3f14ad35567318e7316de315c5178d55181e0a9465d8a4d181e329c4028d849aab29346628e631ce62dbc62b8c3d0a3631d46138ab51aaa28bc179894919e63aac72c8d1314e2380c433880513f935566aa8c1a96df30f428d8c75184e28bc5b78d531636260470d8a57041a3be47374e739b0e398a512c01902ca32d2731ccc5156a354c7318d53144a2e9407183ef003205945d58cb518ae39bc5188ca71ce5289646d8cc5156a30f428d8a53136e31d46138d59144a33fc7398e3916a133fe6628ab519fe236c57c8e87142a306c5258bd89cc727e45128a3d174a038c1f7801902ca2eac65a8c571cde30f428d8c75184e295c73189431a26130c7658a7104d613b43e78dcb1b3138e678a8ca69d0f2ad47438e391b1926b651888db156a30f428d8c75184e1514739830f181e3094152839d135a35647378ca7197620147504d599aa635645278a589ce728c42618e9294e30bcc5384cc5998a39cc5178d531ac625cc5d280e307de006465a8bab18ae39bc6538ec3187a146c63a8c03184e387c4f78a2f1d5632ac679890916ce2d645248d989d87286c7614e0994ea27bc5178b390bae130c7658e0919d20a945a08a2292e728bc4b98d53163630f428d8ea51c36300c5ba8c75169a08ac6138f271aae33ca662ce730412354c6b185450dda27bc66280e3003232d45d58c571786312a662c9731aa62c6c61e851b1d4a386c6018b75169a3312653c72314ea18ac60782a5194e38f46b58a5f1b3139ce6a98d631bea2df44fc8a3d174a038c00c8cb518ae130c5bf8a251d960a946078e731d8633cc4fd852712ea309a51ecd53187a146c51e8c75184d2df66a98d630a8a2df407183ef003232d462b8e6f14ea130c5d28dcc96fb1514512844d12e6354c58d8ba3187a146c7638ea51c362df45ba8c03169a2afc1878bdb184636dc1ce834716f635c46dc8d7d153e1bec53d4e9f9d3e24245b389ed1b262a445c78a4292d725ac6278a951b822ce46a98ab513262e8c51c8a2d16a63cdc72285d71e2631dc70e8ba514d2354c2eb843716a628b459487c11cfa1ebc5ff8b810daa013c77d8cb517562ec462c8ce119e62e4c5908d4c94d329a45058a51102e279c4e5862b13d235046ca89f51e5938767228e1c9e6f2ad479b8ba5158634447a28c5f1999344668889e71d7e18aa688cbd9139a34446254f37956a2d4c5168f371e2d2b0e6a98b290f822b0c4c188db13f138765a98a2d1e2d313e54a8dc1189e38746c78ae916a634da574ce1d1b1e2ba46fa89f919e6328c3878f4c94d3175c5a98a2d17b2273426183cf14d2312c7048a6b1b493cde5168d5311b63cdc5678c5f17362f2a789c09313de2d4c5168a391672175c7898bb7102e242452e81a0950f282c6f48e6f139a285270ecb53145a387478b4cb5996a2a1a70ecb53145a3cdc62f8b6b1c3925ae4b58c8912d62a2c6e08ccd18be3a72545cc3d0a3631d46214c89952a30f46808cb3156a32245138b53187a146c63a8c271516397c60d85d7167236b44f78a39144e18ac5ed8ee1001e247c62e8ab316ea09047768a569b5b279c5554c89987a34046448cb298b32d4c1208c589e5327345294e5f8bae10dc4f78a4b003615e472f8f2919c20c3c5ed875d1b5a003c7678e28951727e46fa8a8b15d233ca644ca2716a63c5a666cf3700122d4c51689d513a63a74315830f0a8a05441ce8c251d6233346448a9d13fe2f5c2268db492d725ac6278e4692d725ac54a4e5f8036397a651c9f90c6e33ca4b5cdf5187a3404659851b18ea) (ReplayFast.packedGroup 5 0x310c6a98df5156a28ec6b1800f034230cc6398aab13262ca46e88ee513462eaa555c9ef13f228dc51d81a1186631cc5558a4d14ea306a4f7c8db1aab310c6e089791aa62c7c6aa89ef1d8e336c554891d1d7932a653a8ca893f3310c6fa89f911b6310c6a98c1d11b6310c6a98d73123a3af26b9cd531b82358c6218979163e2dac6b98c2d188637044bc8d53163e2ddc5548e171e5600645128bab18962a5c7374c2d985a3af260ecab5123a3af24fccc1d13f135566e08d551aa537066e08c3d1a0232cc6a68ba51886146c5ef8ed7141d37066e08b931a9a2e8c4e68c4311b6354c48e8ba51376049463c8f03141927366a68ba3174a354c62189cd052a3cc25d1cba51aa62e8c5138b6b073a35cc2778c9519fa111438a83071cea2f645558f0d1bd135ce6218f031419353661e8d4d1ae6353457b8a289ae734046598d731626310c6a9897116aa09041648bdf1a123ca400782951cf22b945d48d1292e330f428d8ed7141e310a589cc3d0a363b5c6218d5316260a547948bdf141d35ce6fa8d731e9a25c474f8d5318862c7c61e851b13de24b44be8c5715022f64594892b1cf234bc35286d51202344c77d8cb51766271c4e4888f16d2160c601894f171a24d2601cc031be6301463b85f519e6024c2498cbf14222a1c4eb845a9ae73a7c6a98c43174624744f78a8112fa35cc44a8b511aba33ca4b8ce9f1aa6310c5d18df512e227bc7338c3b1e9a33cc48e8a811ae62d446aecf531ab93a7e58989ef9886354c050829515012c4e55a8c431bea30f428d8c3b162637cc6794a758b9629d44f78a370a4628ec3b085791d3d2bde6e08a370b962bdc48486ed1472332408981511a8229bc6ad4a299a9a28a44ea88db1886354c6a68a29123a370454080a1146630f428d8c4316f22b145a58bd5188625c46a98b1f19b608c45bc8c3d0a36236c56286ed0a4624740048307198e371c1a38b511cea29f45ec49d59b8228cc46d8c431aa624744ea89d3163e2a04050897d1342336c61a8b7714762e743118909184a3ac2514cc4316f2354c61e851b156a1bb451485231476188c0d08bd1142a310c55a8d5316f230f428d80a1158a37040898bb4942b28545ec8a4b1cea306c1a38295158935366a689b51886236c5698d53123a294a6a6cd4d13f12e4e4fc8d4d988637d40eb82a91e9926ee52686830ec226ea569cad31aa6310c58f89cd16520a546a68b9316d630a47628c951e0628324e6cc43024a37047818a53139a3cc45cd8c7914193cc661e851b1e06310c55a812514ea2de45628f3116d6283465284ef16792b4e5698d5318862c7c4db8b29052a35345c98b6b1852))) (q (ReplayFast.packedGroup 2 0x37044bc8b231aa630f428d8ee91d8e2dd458b8c751376309c5b58a5717f62aec5298f1516a12ad655a891d1d7928de51b82c919c615645fd800f16ce1a0c6e849ef93f2148c4f783cf146e370461e851b1886354c46d8a3b123a294c5128ee916ea351c31189bb149a339c6544a3b93f227bc51b8dc11646) (q (ReplayFast.packedGroup 1 0x310c6a98ab51886354c6b1891d1d79358e6a98dc11ac635544f789f9188637d45918ba507de00645128bab1cde28dc61d8cf2964735544f789f91886) (ReplayFast.packedGroup 0 0x310c6e089791aa62c7c6fa8ab51e9a24b414a8ebc956b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2200040080049000000000000440080000040400000400000200 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2200040080049000000000000440080000040400000400000200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have b45 : plus l z d 45 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 45 = true ↔ _s 44 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 44 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j13.mpr trivial)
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
  have b78 : plus l z d 78 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 78 = true ↔ _s 13 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j11.mp) (eq.mp a))
  have b79 : plus l z d 79 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 79 = true ↔ _s 14 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 14 1) = true ↔ _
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
  exact peel_all [9,34,58,66,91,102,106,156,159,162,175,186,201,205] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b29,b33,b45,b51,b53,b78,b79,b81,b87,b93,b100,b102]) rfl
