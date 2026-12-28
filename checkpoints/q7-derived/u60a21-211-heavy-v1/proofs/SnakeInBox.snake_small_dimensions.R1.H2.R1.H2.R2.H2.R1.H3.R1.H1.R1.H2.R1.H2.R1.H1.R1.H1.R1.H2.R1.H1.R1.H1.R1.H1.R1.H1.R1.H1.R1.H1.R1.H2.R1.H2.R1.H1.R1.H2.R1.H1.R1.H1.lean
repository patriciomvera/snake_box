import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 1247920940039705221737177874552)) (leaf 123705863954577)) (.fork (leaf 100617059377319) (leaf 89619526868995))) (.fork (.fork (leaf 107213323526147) (leaf 4506063)) (.fork (leaf 101716973494325) (leaf 123709085573325)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 56515293)) (leaf 599)) (.fork (leaf 4588017) (leaf 1247918824308831417896466317432))) (.fork (.fork (leaf 112706183635021) (leaf 18144022454295)) (.fork (leaf 62129453998121) (leaf 1084509830141125496230477217846))))) (.fork (.fork (.fork (.fork (.fork (leaf 15944730714125) (leaf 123705863938201)) (leaf 58383297)) (.fork (leaf 95115071037453) (leaf 62127843418185))) (.fork (.fork (leaf 70927023808577) (leaf 452771472107)) (.fork (leaf 80814775779332) (leaf 95110776004621)))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 4473257)) (leaf 89620063739907)) (.fork (leaf 931005867408065628105368862776) (leaf 66524816023605))) (.fork (.fork (leaf 120407060602907) (leaf 66526963769431)) (.fork (leaf 134705812644067) (leaf 16084304263614980227))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 6] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 86322064891931)) (leaf 454248047345)) (.fork (leaf 99509896388629) (leaf 41743278143))) (.fork (.fork (leaf 67627952005219) (leaf 68725718491165)) (.fork (leaf 455456154355) (leaf 30239321546759)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 657)) (leaf 53331750412365)) (.fork (leaf 137997098901619) (leaf 136905775325399))) (.fork (.fork (leaf 55614063) (leaf 130305886822477)) (.fork (leaf 99509627953173) (leaf 4358445))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 137997098901595)) (leaf 56892171)) (.fork (leaf 56187573) (leaf 29140078338053))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 4210983)) (.fork (leaf 122606352326811) (leaf 136904835670185)))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 4506085)) (.fork (leaf 30238247673863) (leaf 72019286777859))) (.fork (.fork (leaf 53205321) (leaf 39192829977)) (.fork (leaf 1143928535060736335292688089166) (leaf 44535522664463))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 5021876)) (leaf 114912724066449)) (.fork (leaf 4571529) (leaf 732911281978507899821858521096))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 43488321625)) (.fork (leaf 101716973658265) (leaf 119311441666247)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 7129)) (leaf 85218258313243)) (.fork (leaf 4456905) (leaf 452637237995))) (.fork (.fork (leaf 35738356211743) (leaf 58384695)) (.fork (leaf 4505993) (leaf 107212249784323))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 464584073995)) (leaf 53942691)) (.fork (leaf 53330676293663) (leaf 1124119076801887445271303995462))) (.fork (.fork (leaf 139104664330421) (leaf 88521357615255)) (.fork (leaf 940910596906454227163330347068) (leaf 52642485)))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 54680061)) (.fork (leaf 136901614297269) (leaf 56695539))) (.fork (.fork (leaf 4292909) (leaf 871577492225609515379708264480)) (.fork (leaf 57088803) (leaf 1242968575382764907675556167798))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(monoC true 11 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 58039191)) (leaf 66527500640329)) (.fork (leaf 127008828317795) (leaf 26941055115281))) (.fork (.fork (leaf 56367819) (leaf 55024167)) (.fork (leaf 106114751783085) (leaf 451026428647)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 112705378295877)) (leaf 970605442699177659059233914888)) (.fork (leaf 121509793800269) (leaf 4571565))) (.fork (.fork (leaf 132503030849709) (leaf 133)) (.fork (leaf 54876693) (leaf 53328528744465))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 112713163448397)) (leaf 1049843277800734667185996464168)) (.fork (leaf 4489725) (leaf 99513654517813))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 43085619283)) (.fork (leaf 5014110) (leaf 76424849481731)))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 39033669476355)) (.fork (leaf 4424105) (leaf 53332555735117))) (.fork (.fork (leaf 461496689413) (leaf 4522489)) (.fork (leaf 127008023060679) (leaf 4563499))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 8 (by decide)),(monoC true 13 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 97318389293101)) (leaf 955748349207967563039883952259)) (.fork (leaf 132506789404841) (leaf 4342033))) (.fork (.fork (leaf 54696447) (leaf 4325657)) (.fork (leaf 4432411) (leaf 131403384971407)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 54499815)) (leaf 112707257376845)) (.fork (leaf 4522497) (leaf 4473299))) (.fork (.fork (leaf 136905372803241) (leaf 4276579)) (.fork (leaf 457066963705) (leaf 4489713))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 4465183)) (leaf 55958169)) (.fork (leaf 50601672770) (leaf 96218744414351))) (.fork (.fork (leaf 70925010280529) (leaf 5021748)) (.fork (leaf 732911281978543928618877485064) (leaf 50064736314)))) (.fork (.fork (.fork (leaf 52828443) (leaf 14844816416771)) (.fork (leaf 70927023611969) (leaf 132504104607917))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 136904835899593)) (.fork (leaf 139103322218701) (leaf 2163392811492445440261135065858036871672676356))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 119] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 46173003905)) (leaf 67627683438675)) (.fork (leaf 4440475) (leaf 57252663))) (.fork (.fork (leaf 141304224686273) (leaf 132507191861423)) (.fork (leaf 121509793341517) (leaf 762606125262424593148619816980)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 473711993635)) (leaf 4473301)) (.fork (leaf 1158785629363652716749034520660) (leaf 54155709))) (.fork (.fork (leaf 53565813) (leaf 4571545)) (.fork (leaf 1015176725534081272640691126410) (leaf 454113813233))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 70927023824991)) (leaf 129207851311203)) (.fork (leaf 44535523123217) (leaf 472235418401))) (.fork (.fork (leaf 122) (leaf 4235779)) (.fork (leaf 68726792233005) (leaf 443375084243)))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 435857973953)) (.fork (leaf 123709085196433) (leaf 42280214599))) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 4456897)) (.fork (leaf 4440573) (leaf 139104664461493))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 88521357615247)) (leaf 1158785629363639204299945443412)) (.fork (leaf 136905641205941) (leaf 4440549))) (.fork (.fork (leaf 42334217805837) (leaf 136905641074869)) (.fork (leaf 1059748007188411278803332268172) (leaf 55974555)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 85218258296859)) (leaf 671)) (.fork (leaf 4325697) (leaf 112706183602245))) (.fork (.fork (leaf 846815668756404478286534066198) (leaf 128108608643239)) (.fork (leaf 123705863938193) (leaf 123709085556937))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 125909316690019)) (leaf 4596271)) (.fork (leaf 66526426865689) (leaf 55810695))) (.fork (.fork (leaf 4538779) (leaf 141304358969537)) (.fork (leaf 4522421) (leaf 57072417)))) (.fork (.fork (.fork (leaf 26940249612303) (leaf 72018749874179)) (.fork (leaf 583) (leaf 127008962797667))) (.fork (.fork (leaf 42334217707533) (leaf 442032743119)) (.fork (leaf 56171187) (leaf 53332287348821))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 24] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩,⟨(monoC true 19 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 66524279119897)) (leaf 985462536780692576485103419406)) (.fork (leaf 1049843277800734667185862017064) (leaf 56335047))) (.fork (.fork (leaf 4587983) (leaf 742796666782183246296282071052)) (.fork (leaf 132507057627309) (leaf 58384753)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 95115071037483)) (leaf 470758843163)) (.fork (leaf 141303956250817) (leaf 53689057392))) (.fork (.fork (leaf 107211712913411) (leaf 931005867666333557036501631032)) (.fork (leaf 98) (leaf 21442020302851))))) (.fork (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 99517815234611)) (leaf 95115071070253)) (.fork (leaf 641) (leaf 4407707))) (.fork (.fork (leaf 4538769) (leaf 106113677893785)) (.fork (leaf 99517413531813) (leaf 53286355050)))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 114912455598217)) (.fork (leaf 841863304062539150880236142612) (leaf 138004750229731))) (.fork (.fork (leaf 444985893593) (leaf 470624609051)) (.fork (leaf 35737953542169) (leaf 46734412161093))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 68] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 58384737)) (leaf 53332555767885)) (.fork (leaf 141304358985951) (leaf 139104127590573))) (.fork (.fork (leaf 4227393) (leaf 476799378221)) (.fork (leaf 138003407855771) (leaf 4456951)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 140200551833759)) (leaf 18144022437905)) (.fork (leaf 132503030833297) (leaf 226))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 56711925)) (.fork (leaf 136905372803303) (leaf 970595771292620742025836265480))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 53332555702301)) (leaf 85214231765019)) (.fork (leaf 70926889607261) (leaf 125906229502117))) (.fork (.fork (leaf 4571543) (leaf 4424117)) (.fork (leaf 4424161) (leaf 4358523)))) (.fork (.fork (.fork (leaf 452503003883) (leaf 139104127393965)) (.fork (leaf 58399683) (leaf 4555249))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4407751)) (.fork (leaf 55253571) (leaf 461630923525))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 6 (by decide)),(incC true 20 41 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 106115557138605)) (leaf 436126442177)) (.fork (leaf 34636696870935) (leaf 53328528777233))) (.fork (.fork (leaf 39034206347267) (leaf 4538755)) (.fork (leaf 123710025162959) (leaf 57809787)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 53975463)) (leaf 473980461859)) (.fork (leaf 130303739076653) (leaf 460154348287))) (.fork (.fork (leaf 31339772813353) (leaf 136903762043081)) (.fork (leaf 4587977) (leaf 43435608825863))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 141304224768237)) (leaf 1109271653573455062324326301760)) (.fork (leaf 443643552467) (leaf 139104933028021))) (.fork (.fork (leaf 4424185) (leaf 475322802985)) (.fork (leaf 141304358772929) (leaf 56154801)))) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 41877512257)) (.fork (leaf 48856629288) (leaf 48930482233367))) (.fork (.fork (leaf 469013799703) (leaf 121506840682651)) (.fork (leaf 58006419) (leaf 649))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 9 (by decide)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 53025075)) (leaf 130304007577645)) (.fork (leaf 4587981) (leaf 58384657))) (.fork (.fork (leaf 4588005) (leaf 440690401997)) (.fork (leaf 141302345244833) (leaf 16084238292916330507)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 53332287348761)) (leaf 56138415)) (.fork (leaf 464449839883) (leaf 432904823479))) (.fork (.fork (leaf 4588021) (leaf 1158778375661147563935220793428)) (.fork (leaf 29140078370853) (leaf 87421577420827))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 4309347)) (leaf 1030033819615609697566438064160)) (.fork (leaf 112707257344069) (leaf 54628696190))) (.fork (.fork (leaf 4571523) (leaf 1064700371882245078263190896686)) (.fork (leaf 55401045) (leaf 911196409186092210183895384112)))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 4301323)) (.fork (leaf 53959077) (leaf 4211043))) (.fork (.fork (leaf 4473317) (leaf 35738221977645)) (.fork (leaf 66526426865737) (leaf 58219437))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 66528037642313)) (leaf 673482905652376172523805573128)) (.fork (leaf 137997233119323) (leaf 120406925860891))) (.fork (.fork (leaf 106115691307167) (leaf 58384727)) (.fork (leaf 80823433846787) (leaf 4473337)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 4489665)) (leaf 4456945)) (.fork (leaf 1228113899115946189564484649072) (leaf 945862961526514563876414799934))) (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 54483429)) (.fork (leaf 137997233119347) (leaf 67627817787491))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 4571567)) (leaf 841863303177095435342177665044)) (.fork (leaf 53823291506) (leaf 17044242358287))) (.fork (.fork (leaf 49796268086) (leaf 53746059)) (.fork (leaf 4407759) (leaf 1257824460501553204927940493436)))) (.fork (.fork (.fork (leaf 53598585) (leaf 141304224751809)) (.fork (leaf 130) (leaf 141303956250849))) (.fork (.fork (leaf 106115691372719) (leaf 58384765)) (.fork (leaf 1084509830362490931464203714614) (leaf 4522395))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(endC h 42 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 117110136348821)) (leaf 120407194820635)) (.fork (leaf 4522423) (leaf 792339658304644129070137147424))) (.fork (.fork (leaf 58384681) (leaf 136904835915977)) (.fork (leaf 85214231748619) (leaf 70927023743041)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 931005867666333557036501762104)) (leaf 53332287332425)) (.fork (leaf 136904298930329) (leaf 50467438656))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 4358465)) (.fork (leaf 70925010313305) (leaf 97318390276241))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 4506057)) (leaf 101717107974313)) (.fork (leaf 53332689936415) (leaf 122609976631495))) (.fork (.fork (leaf 94018647187587) (leaf 18143888220177)) (.fork (leaf 103915460059181) (leaf 85222151577731)))) (.fork (.fork (.fork (leaf 467537224469) (leaf 792339655980340863884071403552)) (.fork (leaf 16079734143533146123) (leaf 4407683))) (.fork (.fork (leaf 58384665) (leaf 55990941)) (.fork (leaf 35736342749201) (leaf 4538831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 11 true (by decide)),(monoC true 18 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 53331750412305)) (leaf 39035280089091)) (.fork (leaf 99515801968661) (leaf 1064700371882249584611865968686))) (.fork (.fork (leaf 119310502109321) (leaf 48185458718)) (.fork (leaf 1228113899115955198964373258352) (leaf 466060649233)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 585)) (leaf 1084509830362490931463398277174)) (.fork (leaf 631) (leaf 136905775440055))) (.fork (.fork (leaf 88521357598865) (leaf 4227345)) (.fork (leaf 46732801122309) (leaf 625))))) (.fork (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 110512261243017)) (leaf 95111044505643)) (.fork (leaf 124805644050563) (leaf 51132995575837))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 55777923)) (.fork (leaf 4424169) (leaf 4489633)))) (.fork (.fork (.fork (leaf 455724622579) (leaf 121510062301261)) (.fork (leaf 935920755438411884356153589818) (leaf 53385567))) (.fork (.fork (leaf 62125695672361) (leaf 4424081)) (.fork (leaf 69827243532351) (leaf 577))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 141304358904033)) (leaf 51944013910)) (.fork (leaf 57662313) (leaf 24740957921293))) (.fork (.fork (leaf 767577832769376733023948816406) (leaf 472369652513)) (.fork (leaf 69827243729007) (leaf 95118293082253)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 106115288703129)) (leaf 54122937)) (.fork (leaf 4358441) (leaf 48933972287513))) (.fork (.fork (leaf 53017886822) (leaf 110512261177481)) (.fork (leaf 4407731) (leaf 72019286745091))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 737863646672391243276268879882)) (leaf 112705109843981)) (.fork (leaf 4407767) (leaf 43354087511))) (.fork (.fork (leaf 48453926946) (leaf 62129722466349)) (.fork (leaf 434515632827) (leaf 66526963769429)))) (.fork (.fork (.fork (leaf 54139323) (leaf 4309293)) (.fork (leaf 88521223397517) (leaf 132506252353741))) (.fork (.fork (leaf 623) (leaf 57826173)) (.fork (leaf 69823350956063) (leaf 15971647750865510403))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(monoC true 8 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 53762445)) (leaf 114912858317001)) (.fork (leaf 44) (leaf 54319569))) (.fork (.fork (leaf 476933612333) (leaf 125907840344261)) (.fork (leaf 56531679) (leaf 841863304062557166928214507588)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 841863304062557166928214392852)) (leaf 67626341195803)) (.fork (leaf 105015642808479) (leaf 1084492905179650891422031331382))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 127005875364007)) (.fork (leaf 124808194449539) (leaf 62126769446957))))) (.fork (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 132507057823917)) (leaf 4596271)) (.fork (leaf 128106594902153) (leaf 47782756376))) (.fork (.fork (leaf 40132468775) (leaf 136903761928345)) (.fork (leaf 105015105904807) (leaf 55630449)))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 673482905652448238364382052360)) (.fork (leaf 95111849844781) (leaf 673482904471784551806394269704))) (.fork (.fork (leaf 70926621024345) (leaf 1267728283084220669928156954752)) (.fork (leaf 439079592649) (leaf 4358443))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [64, 52, 44] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 1049843277800703140339202981928)) (leaf 106114751766673)) (.fork (leaf 58203051) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 4292893) (leaf 62128917192781)) (.fork (leaf 593) (leaf 931005867666333557035696324664)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 4260113)) (leaf 123709890928845)) (.fork (leaf 88521223381137) (leaf 58384719))) (.fork (.fork (leaf 57056031) (leaf 4473289)) (.fork (leaf 54494462076) (leaf 66524279136309))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 57629541)) (leaf 70927023743073)) (.fork (leaf 4522451) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 128108608430249) (leaf 14844413698051)) (.fork (leaf 792339658304644129070137081888) (leaf 119311441764563)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 58384767)) (leaf 1129071441495734758279361364040)) (.fork (leaf 62127843385361) (leaf 1138976170883411369896697168012))) (.fork (.fork (leaf 56548065) (leaf 70926889590897)) (.fork (leaf 98416693764227) (leaf 53332287299657))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 1208304440598833875863278780520)) (leaf 629)) (.fork (leaf 4530727) (leaf 53188935))) (.fork (.fork (leaf 57285435) (leaf 38655893521)) (.fork (leaf 35737953558581) (leaf 1238016210762704572061983604852)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 33538661785629)) (leaf 140204444672231)) (.fork (leaf 58384693) (leaf 70926084087873))) (.fork (.fork (leaf 17043571204103) (leaf 1228113899115955196763739390064)) (.fork (leaf 52229017165851) (leaf 114912724066501))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 58384705)) (leaf 30238650343447)) (.fork (leaf 45636067449) (leaf 4538829))) (.fork (.fork (leaf 450892194535) (leaf 124805778268291)) (.fork (leaf 66526426767385) (leaf 88520954912905)))) (.fork (.fork (.fork (leaf 4522401) (leaf 55433817)) (.fork (leaf 4424129) (leaf 1158785629216065251710269030484))) (.fork (.fork (leaf 53330676293661) (leaf 134702322065461)) (.fork (leaf 4538785) (leaf 4571575))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(monoC true 25 9 (by decide)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(monoC true 15 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 121510330736797)) (leaf 58384685)) (.fork (leaf 53795217) (leaf 136905775554793))) (.fork (.fork (leaf 51809779796) (leaf 85221614641283)) (.fork (leaf 665) (leaf 891386950410734484999266664520)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 11545744547843)) (leaf 132506789159081)) (.fork (leaf 120406926319643) (leaf 134702322327605))) (.fork (.fork (leaf 44535523156041) (leaf 141304224768245)) (.fork (leaf 53778831) (leaf 4243741))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 29139004465157)) (leaf 134705544077493)) (.fork (leaf 911196409186092210184164016208) (leaf 66527500509225))) (.fork (.fork (leaf 123708011454609) (leaf 467805692693)) (.fork (leaf 4424165) (leaf 35736342749209)))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 732911280207620468745741565960)) (.fork (leaf 112711552868493) (leaf 29139004497941))) (.fork (.fork (leaf 51407077454) (leaf 44025258081)) (.fork (leaf 4309253) (leaf 127005338443943))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(monoC true 6 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 10] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 693292363247137775041065943048)) (leaf 138004616012003)) (.fork (leaf 4292907) (leaf 4587991))) (.fork (.fork (leaf 673482905652448230117843501064) (leaf 1247920940039705221737177612408)) (.fork (leaf 123709622493385) (leaf 95110776053797)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 56924943)) (leaf 53582199)) (.fork (leaf 68727597867061) (leaf 4465183))) (.fork (.fork (leaf 67626206978075) (leaf 131405532487823)) (.fork (leaf 4210987) (leaf 130306155323469))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 1228113899115955198962762645616)) (leaf 250)) (.fork (leaf 693292364427837485998026178580) (leaf 4505987))) (.fork (.fork (leaf 4571585) (leaf 66524279119913)) (.fork (leaf 54303183) (leaf 4489645)))) (.fork (.fork (.fork (leaf 88520954880137) (leaf 1064700371882249584611865968782)) (.fork (leaf 58384761) (leaf 70926620958809))) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 4456873)) (.fork (leaf 43432789811215) (leaf 34636696870927))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(monoC true 23 9 (by decide))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30238650327047) (leaf 4587987)) (leaf 4325661)) (.fork (leaf 457201197817) (leaf 734096635537178628))) (.fork (.fork (leaf 132505178579145) (leaf 15976151900248694787)) (.fork (leaf 70926889525345) (leaf 48934106603545)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 732911281978543932467369508872)) (leaf 4227333)) (.fork (leaf 99509359501333) (leaf 124808731320451))) (.fork (.fork (leaf 136901614280873) (leaf 47245819920)) (.fork (leaf 668530540958600925356459376646) (leaf 123705863954585))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 18144022454287)) (leaf 4210959)) (.fork (leaf 1079557465668652625655670014100) (leaf 141304358985967))) (.fork (.fork (leaf 43756789853) (leaf 139103053717709)) (.fork (leaf 72019286728707) (leaf 4588003)))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 46440415236)) (.fork (leaf 85214097530891) (leaf 123709622395033))) (.fork (.fork (leaf 54663675) (leaf 88520954929289)) (.fork (leaf 52822711) (leaf 445120127705))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 27] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68] (by decide)) (by decide +kernel))⟩,⟨(incC true 1 2 1 (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 443777786579)) (leaf 469282267927)) (.fork (leaf 464852542219) (leaf 12645390409731))) (.fork (.fork (leaf 62125695672337) (leaf 4489627)) (.fork (leaf 68727329169461) (leaf 88521223397525)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 103916265447477)) (leaf 455590388467)) (.fork (leaf 52212482138) (leaf 1143923699357457876775989264462))) (.fork (.fork (leaf 4424177) (leaf 56498907)) (.fork (leaf 464718308107) (leaf 42334217674757))))) (.fork (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 633)) (leaf 55056939)) (.fork (leaf 136905775308983) (leaf 4440499))) (.fork (.fork (leaf 4571561) (leaf 693292364427729395758477246472)) (.fork (leaf 812149115899509316028228730888) (leaf 140204444672215)))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 35736342700049)) (.fork (leaf 55073325) (leaf 92919001391241))) (.fork (.fork (leaf 141304224751841) (leaf 1193447346517305449837751713954)) (.fork (leaf 4587989) (leaf 123708011454617))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(incC true 8 16 6 (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 53332287234073)) (leaf 121510330736837)) (.fork (leaf 106113677861009) (leaf 55417431))) (.fork (.fork (leaf 42145980485) (leaf 123705863905425)) (.fork (leaf 4424149) (leaf 101717107974297)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 136904835899561)) (leaf 69823350956087)) (.fork (leaf 129207986053219) (leaf 467671458581))) (.fork (.fork (leaf 4440533) (leaf 42414448713)) (.fork (leaf 57645927) (leaf 141303956299993))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 54843921)) (leaf 52231030431771)) (.fork (leaf 141304358969569) (leaf 4473271))) (.fork (.fork (leaf 17044108140551) (leaf 4456919)) (.fork (leaf 615) (leaf 4243717)))) (.fork (.fork (.fork (leaf 673) (leaf 4407803)) (.fork (leaf 101716972740661) (leaf 54712833))) (.fork (.fork (leaf 4571573) (leaf 1030033819615609698666218192928)) (.fork (leaf 45501833335) (leaf 70927023808609))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 4456841)) (leaf 445254361817)) (.fork (leaf 58384725) (leaf 5014111))) (.fork (.fork (leaf 62127843418129) (leaf 18144022437911)) (.fork (leaf 86322065793051) (leaf 26)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 140204577906811)) (leaf 106114751766697)) (.fork (leaf 18143888236565) (leaf 455858856691))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 62128917192721)) (.fork (leaf 4440531) (leaf 141304224686305))))) (.fork (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 1129071441495734758279226654792)) (leaf 4325755)) (.fork (leaf 31339638497305) (leaf 141300197744801))) (.fork (.fork (leaf 134702591025205) (leaf 68725987057741)) (.fork (leaf 58186665) (leaf 127008828350631)))) (.fork (.fork (.fork (leaf 470893077275) (leaf 56351433)) (.fork (leaf 140204713140347) (leaf 4522393))) (.fork (.fork (leaf 4489679) (leaf 97318524526737)) (.fork (leaf 114912455172233) (leaf 55040553))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(monoC true 20 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 72018481422339)) (leaf 136904298930377)) (.fork (leaf 4276505) (leaf 463107498759))) (.fork (.fork (leaf 4563499) (leaf 141304358985919)) (.fork (leaf 48934106505241) (leaf 478275953455)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 4407695)) (leaf 911196409186092209084383756336)) (.fork (leaf 53332555767837) (leaf 140204578791547))) (.fork (.fork (leaf 70926889525313) (leaf 46732801155093)) (.fork (leaf 4407703) (leaf 438945358537))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 99509896421429)) (leaf 136905372803301)) (.fork (leaf 117111747322053) (leaf 476665144109))) (.fork (.fork (leaf 106115288719541) (leaf 69825498701855)) (.fork (leaf 54532587) (leaf 124807791796355)))) (.fork (.fork (.fork (leaf 601) (leaf 87421577486363)) (.fork (leaf 53332287348809) (leaf 123708011454623))) (.fork (.fork (leaf 7194383321030331514884) (leaf 4227433)) (.fork (leaf 53332690001951) (leaf 673482905652448238364382052364))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 4366867)) (leaf 53330676293649)) (.fork (leaf 140203907735727) (leaf 4334095))) (.fork (.fork (leaf 4407727) (leaf 52228882915351)) (.fork (leaf 437603017411) (leaf 39058595863)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 1030033818471898054197563752480)) (leaf 4440493)) (.fork (leaf 4588027) (leaf 679))) (.fork (.fork (leaf 140202833862871) (leaf 138004481728683)) (.fork (leaf 132507192058031) (leaf 4555237))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 1158785629363652716749034913876)) (leaf 42336097181701)) (.fork (leaf 1143928535577249675705230868558) (leaf 123708011454621))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 4522493)) (.fork (leaf 35737416605737) (leaf 45099130993)))) (.fork (.fork (.fork (leaf 4538837) (leaf 767577834835439091427274276886)) (.fork (leaf 46734143692805) (leaf 135805324288227))) (.fork (.fork (leaf 21441483431939) (leaf 466194883345)) (.fork (leaf 4555181) (leaf 85221748859011))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 35736342732825)) (leaf 4522491)) (.fork (leaf 827006209980988204657079271438) (leaf 95119232573485))) (.fork (.fork (leaf 55450203) (leaf 827006209390692394298373619726)) (.fork (leaf 473846227747) (leaf 132506789388489)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 70926889590881)) (leaf 136901614280857)) (.fork (leaf 29138736029701) (leaf 53328528793617))) (.fork (.fork (leaf 4424109) (leaf 70927023825007)) (.fork (leaf 4506061) (leaf 46574649350))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 47380054034)) (leaf 99513654485013)) (.fork (leaf 57105189) (leaf 132506789404873))) (.fork (.fork (leaf 140203773452463) (leaf 66526963769417)) (.fork (leaf 24740152582149) (leaf 112705378295821)))) (.fork (.fork (.fork (leaf 460020114175) (leaf 58384669)) (.fork (leaf 1030033819615609698666218127392) (leaf 4292929))) (.fork (.fork (leaf 453979579121) (leaf 112711552966797)) (.fork (leaf 70926620958785) (leaf 105015105904783))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 15 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(endC h 13 true (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 643)) (leaf 140200686117039)) (.fork (leaf 1247920940039705221736103870584) (leaf 812149115899473287231209766920))) (.fork (.fork (leaf 54352341) (leaf 172)) (.fork (leaf 1129071441495703231432567619656) (leaf 1049828770395719859609753681960)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 4456849)) (leaf 106113677910169)) (.fork (leaf 4506031) (leaf 693292364427837482149534138376))) (.fork (.fork (leaf 123709622493337) (leaf 114912858316945)) (.fork (leaf 1247920940039705215139034103928) (leaf 469148033815))))) (.fork (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 141303419248833)) (leaf 139105067163771)) (.fork (leaf 1005271995260933923337441165334) (leaf 112705109844037))) (.fork (.fork (leaf 4506083) (leaf 4424141)) (.fork (leaf 53331750395977) (leaf 4522453)))) (.fork (.fork (.fork (leaf 4506097) (leaf 35737416605713)) (.fork (leaf 4555177) (leaf 136904298930391))) (.fork (.fork (leaf 70927023349823) (leaf 1228113899115955198964373520496)) (.fork (leaf 639) (leaf 56875785))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 6 (by decide)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 4440501)) (leaf 46843117578)) (.fork (leaf 647) (leaf 4456929))) (.fork (.fork (leaf 4489723) (leaf 55827081)) (.fork (leaf 136905372803273) (leaf 85214097530899)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 4555255)) (leaf 70926889394241)) (.fork (leaf 4432411) (leaf 116008879808643))) (.fork (.fork (leaf 44964896879) (leaf 132505178579089)) (.fork (leaf 645) (leaf 119311307448473))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 120406926254107)) (leaf 653)) (.fork (leaf 53008689) (leaf 4260121))) (.fork (.fork (leaf 53926305) (leaf 112705109794829)) (.fork (leaf 138004481663099) (leaf 40266702889)))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 4522465)) (.fork (leaf 132506789388457) (leaf 4424137))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 106115288703145)) (.fork (leaf 911196408632676376074215096368) (leaf 53331750395921))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 124806046703747)) (leaf 141304224555201)) (.fork (leaf 48051224604) (leaf 141304224751857))) (.fork (.fork (leaf 16079800114231795843) (leaf 127008828055651)) (.fork (leaf 57449295) (leaf 47830836387863)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 138003542139035)) (leaf 31339772813337)) (.fork (leaf 437334549187) (leaf 4571553))) (.fork (.fork (leaf 57465681) (leaf 140200551833775)) (.fork (leaf 129208120270947) (leaf 53221707))))) (.fork (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 437468783299)) (leaf 4456953)) (.fork (leaf 58022805) (leaf 38521659407))) (.fork (.fork (leaf 95111044505613) (leaf 43432789794823)) (.fork (leaf 139100905971885) (leaf 57990033)))) (.fork (.fork (.fork (leaf 42817151055) (leaf 57269049)) (.fork (leaf 4497955) (leaf 67627683438643))) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 139105066262651)) (.fork (leaf 693292364427837485998026178568) (leaf 99509359386645))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 4473303)) (leaf 131407277777123)) (.fork (leaf 575) (leaf 4555189))) (.fork (.fork (leaf 435992208065) (leaf 4522419)) (.fork (leaf 52883652708) (leaf 441898509007)))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 871577492225609516479219892256)) (leaf 727958917284696619459446849542)) (.fork (leaf 123709085556881) (leaf 141304358969585))) (.fork (.fork (leaf 135805190037703) (leaf 53401953)) (.fork (leaf 68725718556749) (leaf 4440571))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 132506252353737)) (leaf 4571547)) (.fork (leaf 68727060930605) (leaf 440556167885))) (.fork (.fork (leaf 129207851573347) (leaf 681)) (.fork (leaf 35736342732817) (leaf 1163730740281207899548793618518)))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 4268551)) (.fork (leaf 56908557) (leaf 137997233135739))) (.fork (.fork (leaf 767577834835412069279418597398) (leaf 134702322573365)) (.fork (leaf 443509318355) (leaf 136904835915945))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 4440525)) (leaf 931005867666333555936184696888)) (.fork (leaf 140204578660475) (leaf 4456911))) (.fork (.fork (leaf 118211661586583) (leaf 117110136316053)) (.fork (leaf 4309265) (leaf 139105067032699)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 4555257)) (leaf 136903762026697)) (.fork (leaf 132505178595533) (leaf 42951385169))) (.fork (.fork (leaf 130307497500845) (leaf 478410187567)) (.fork (leaf 44535388905541) (leaf 136903762043093))))) (.fork (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 87421711769627)) (leaf 452368769771)) (.fork (leaf 439213826761) (leaf 54893079))) (.fork (.fork (leaf 138003407790235) (leaf 4440451)) (.fork (leaf 141304358985975) (leaf 43431850270727)))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 54335955)) (.fork (leaf 47830836371463) (leaf 2698708711537573147103288501221146424141955106))) (.fork (.fork (leaf 44535388905489) (leaf 136904298930389)) (.fork (leaf 4530727) (leaf 137996964618331))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 43] (by decide)) (by decide +kernel)),(carry (leavePort h 48 (sub (by decide)) [50, 51, 53, 57, 33, 17, 114, 115, 117, 121, 97, 81] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x29de35d8248948f291c5218891005612941378275040604f42df8a4c94af1a8c52a8943127e295a53ac2d512fa25e453a865f10ae12cc4678a6b0b3e29dc2074a8794de29a4228871f107a026c259886f14a12a264fe87790b0a11844fc89f31512290c4488a4713f2080c09e8a7d0b7e0aac52683ab04ea0b7c25283d1043a03ec5434a8984de00ac10e80fb14c70c7c531819c950f10ac0ce4a818eb227e45404a85841e19744f089e50ebd2a0e0f2819c95031edc0ce4a7d948622444b0895d040604f42df8a4a94ff29a447e88fb11ea29fc47d88f514ea08bc4ca899914fa14b253fc857132e2674117852d0bb2026a53ec8cb0bb2078453dc83d14f312cc4374a778f5e0d7253aca6905aa026c32f85d9096614b4437899f14b30784465c815119623144638797081e01a41e548cb94821d44064869500d21e5c465840e94e729bc5348a7308a220f4259871f0136294443781e100d2296420788ef133208ba52cc57508a220f4259809b0e3e2962539ca6914de1c7c228809b11e623e4538c22f132a14b2537c57514d306a4536c6ed03c220545358a6d118e232c5344a6d94da093c31186ed055e078442b806912ea103a536c0c907961d4452088c50f2d29ae46488cd14d329043cb8a678d2a1d42532c26f062e0e6a531c42b0d3529861c982d501ba18f444484d101661fec062874894bf0e4c4d0899b14bd296e3ac84ef0f6e1a6c52d4a5f914a00a428a852d11de08ba52ec35d081d296e18f89ef033929662968a51133e21bc20781e100d1295e0f1805094a720445294a558a92294e31d837094a3294447788f7045e265c42b4a518a5a26544ce822f11e2215a527c38312b21952526c95b12be292e1c18a250ca9292613a895b0ef2289c1c14a47906229163ea8a4391220b12520c5b1099528fe2838472947b08142394a3b8c9611ca51cc37f08e528de0168472946b21942394a338b2611ca518c1cf08e528be239834f02d128b6239823f02d128ae239868702d128a6239873f02d1289e239847702d1289623982fb02d1288e2628536944306fc29b4a1f8c0a14da50ec3390a6d286e0238536943321f429b4a178d0a169c2394a158d0a1be42394a138d0a10cc2394a118ef61a12507c19f0d0928360188684941716643424a098dce1a12503c41f0d0928161e08684940703043424a018bd61a124ffc68508d20ee24fec68502be0ee24fdc6850a5e0ee24fcc68504620ee24fbc685075e0ee24fac68501620ee24f9c68510b20ee24f8c68505360ee24f7c6850db20ee24f6c47302fe02ea4f5c473060a02ea4f4c473002e02ea4f3c473115e02ea4f2c6850d160bd24f1c685077a0bd24f0c685017e0bd24efc6850e8e0bd24eec8250a6d276e142853693b31b2429b49d7880614da4eac0fd0a6d274e3c6853693a312ec29b49cf836214da4e6c5fb0a6d272e1988536939300f429b49c7863214da4e2c537054a08f24e1c537082a08f24e0c5370c2e08f24dfc537069a08f24dec2f5010e1a124ddc2f5105e1a124dcc2f50ac61a124dbc2f504da1a124dac361017526ce03680ba9363206405d49af8aa202ea4d6c5e5017526ae16e80ba93531cac05d49a7875202ea4d2c0bb109e1cea4d1c0bb05261cea4d0c0bb081a1cea4cfc0bb0f2a1cea4cec0bb098e1cea4cdc0bb03821cea4ccc0bb06761cea4cbc0bb00921cea4cac0bb10fe1cea4c9c0bb0d1e0bd24c8c0bb07860bd24c7c0bb01860bd24c6c0bb0e9a0bd24c5c5d70a6d26261698536930f1c7429b498585ea053405d498385ea1f9c05d498185ea144c05d497f85ea0404000497d85ea1e44000497b85ea1304000497985ea06e4000497785ea1804000497585ea0cd4000497387da05a24b8c31d02d125be434816892db165c0b4496b848a05a24b4c169117611ca4b3c1690bde11ca4b2c2ed02d1258e0b487ff08e525860b4823508e5257e0b483b508e525760b4886108e5256e0b482a108e525660b486df08e5255e0b486ef077125560b484290771254e0b48121077125460b487b50771253e1b4823c929b157411e494b84be08f24a4c1c50771251e0b484bd0e7525160b481b30e75250e451823c928304ac11e493f8f7a08f249ec4f7047924ee0f6823c927318c411e493786ce08f249ac23d00be14da499c23d101214da498c539047924be11e82410a6d24b611e87410a6d24ae11e84790a6d24a611e816f0a6d249e11e82fd0a6d249611e80090a6d248e11e88b90a6d248611e87330a6d247e11e846d0a6d247611e80b50a6d246e1ca823c9233116c39d49178fe61cea48ac5270e75244e112873a922319d439d490f87461cea486c0a90e75242e425873a9213160439d490780821cea482c2bb0e75240e39d86350175240639d8077017523fe39d8821017523f639d80d5017523ee39d8491017523e639d830d017523de39d801b017523d639d8899017523ce39d82cb017523c639d870f017523be39d8445017523b639d84c9000123ae08c823c91d31eac11e48e783b208f2472c61d0479238e1ab823c91c300042a1873a91bf10b400048dd824a000246dc7b900012366278800091af079c00048d58c560002469c89300012346000877105e9233e00086e105e92336000879d05e9232e00084d905e92326000834b05e9231e000805d05e92316000880705e9) (ReplayFast.packedGroup 6 0x307604783831486159260dc31500a530665b28576982f12a4177809c982b22a451583e50caa1c1c1bd4c138882080c137831704e92fee5968bfa974311fc5d04b9f82c62e7a523ca470a392a1e0fc8a8697a72f4c1154bd197a2154a524ca490855304613a86b9062e19a2607cb7904712ff65fe876e969b29245a64c0d908622a413a4c01980221ea605c00307fe17c2604c249180f12ac30d4c0585de12a2601c3ff000525be59a85d112de0632600c3a51732200a5e7c33d179d298e52489f513f6298a5ffc71907112ff632a87070c8d2fee4a8895500092fe60558bf7820e0bda5facb2b13d52fce177858297cf257c5148a2d145e0e0c32a8be70ef12936220837b0a0a1c1c5264a4b87ca0dec282870714952fc6177881e96972d2c13a4bef8cd21ae25f6c2650bb12ed65da827497d71acc3074bc58b9a2f125f4c22310992f9e5a384b90a0a0e6c1f285dc97cb17e43144be3873612e25becb7d0ff52f86580877494bb2b7452e4bdf861209725eec2650212015427f4bdb821201543e54bd9965e03925ebc85111012f56597819897a722cc12b8bd1824629265248a4704392f06049871917821d925e7c4fb01da0f645e6c5cd0cb12f2e1c982d504ca2eee5dd84fe9793173419e8bc789f60f625e2c20b00c5291618b8a45011d2f0e3f886c4978313ec3e283d90226173452a820b048e018a5dfc4590b5129564338a550b292ef633f86da977701543a481090d2211ac1d84bb98762042402a4bb78612049a5daca29145e0e0c532c7791486299425c4bb3960227740da49eb932627944f58170976303343fb4baf824e0c240d54bad8ff62eae31e80b309a222225d4c69b08c129260d780fb14920e6a5d3c197138d2e96066831e97472cec1e74ba18a622e7e42d81cb0b6a0dcc5434b9d968a0f7c31e888909a202cc3fd80c50c36068425584e3078a1a44175846b0cfe0ec436d8109068e015409b84ff1056099401485d9072620f407a84b314a21ebc535885710de07845b9824897371d9438c4b9988b205aa5cbc2ef0f112e561ff80f696eb26245ba4b9395ba059a5c8c61f020e039a5c7c1f5171b1d240ba86910e612e165c288c50f2e0f2c53983df0c7a222426880b30ff603143a44b8b92ce0d425c4c7551256094a5c3cadf13ea27cc17185e9051e212436684a715a626044c289c6921704cc48581f2970b29043a880c914e60f7c31e888909a202cc3fd80c50e912e0e5378856970318f43a48889018a13443fd80b296ff12cc32f822e96fb03143a44b7b965a091c3c78ad902212dc617b8b7102c12de65b4878896ef24f4587835f03e5297657c873694d7233c52e8a6a94a30b542cf8327096620f432f85d914a12dd62c7816096e725e44654b718fe205e25b7c98914460f2414f86c296db2a5449288eb128623fc26b805b01b206ec34c8a8c96d72ca406f88730a52074a5b4c2ef11812d9e359883e96cb0c241ba4b638b7607ca5b0c58f0d852d7e359819a96bb23045adc2ef116929d64be897910ae233c47b8a6b081e29d41ae8a510f5e17645ac859e94f723bc478852d10ae176453d4b59907a12ca537c86f03c12a1e24e8a870ed2053c5374a87950e05740f08b5792ee232a5aac9f313f20c7c0ce87b7019929263bc8a27145629245a3865512b2257c5a94a498bba0f94101850504de0c5c5244b53870609d45218b5184de0c5a5a7cb470ca92d364f989f914c52d2e101826f062e0e6c19784b910861de44548a2716930f942828382968f22442df4a43948604f2522ca4501112d1638f8a6e94d3026c5344a6d8f0e29b25a1c5b10f912d060418828967f157c1314b3d8d4e0f6a59dc0db0ecd2ce624c818e966f0c4c0124b359142174a599c44f02952cc63f28510965f083c32e4b2d871e0262595c8370ae12ca613c86be964f0fdc0774b2590d6166a591c2ad0dd12c86211811a963f1eb42724b1d83ba188258dc35b00cd2c66063874e962f12040be4b1586060052589c8ad0bc12c4616c8726961f1fb42914b0d843e19ba529c45314a52c2e0a88a5296131fa45294b078a32294a582c21914a52c0e3328a529603294c1b7853695ff294c040853693bb27745294afd892e294a57dc18b14a52be61888a5295ef00845294af5913a294a579c5cf14a52bc61688a5295df1c6c5294aed889a294a575c14714a52ba61258a5294ab294c3498a5495cf294c0bd8a5495cb294c1808a5495c7294c4558a5495c3294c2ef8a5495bf294c322853695bb294c1bc853695b720345294ad98a7e294a56bc5b10f092b562d884b095a716c420482f495a30cac52a4acf85662952566ca55004e08f24a1c94314a92b2e52a85d504792b2641c8a54958f15cc52a4ac584f62952561c6c114a92b061fc8a54957f03c452a4abd8f06295255dc4af14a92ae60d28a54956f0c8c52a4ab594a6178c52a4ab394a60b6c52a4ab18e522952557ca5508ae294a556ca550fde294a555ca550442294a554ca550ce2294a553ca5307422952552ca55014a294a551ca55108e294a550ca550516294a54fca5510f2294a54eca550cc208f248dc91b14a92a6e52a822d14a52a661d68a54952f02bc52a4a9590a62952549c58714a92a4614b8a54951f1b4c52a4a8d8b620612545c56d0892125431c81f10eca044c38c878f0712018a530ca6101e9)) (q (ReplayFast.packedGroup 6 0x15b4224849500fe16ac4cd8c7f05560a543fb8b5507ca30d4431861513fa1de4521826f169a118442888810c721d9438c809303421ea427180d713f22a0c2fc8a3109b60a3c0d5899516e607844be89790d1a2f2c5aa83e513fa1de45a385050706256c13a8317073612e44fc89f3174a06725e5c65512be09d43a483170d2219a423583b10212057402a8bcb173a13fc07a852d04ca31a453a886f07fa24544bf8a7b0f521a345a0870d16d61ae248ac9151582210433e491587ba2b2c58a860c95b73194539897f07be05724b7cb3710452dae59d8b1510820e6433e858b127a239c6268917139e1f1c50e8b6a929726b44a54c35986a0dea4a5c94b12fe29ec30d80350ada112424a807f0b56266c63f82ab052a27f45218b4d0e5a00bc2308851110218e43b28719012606843d484e303e21fdc5aa856507ca28c426d828f06362dcc0f0897d12f225bc4bf8a7b03421ea42718b5507ca0dec4ca8b7303c225f44bc8b470e0e14140e68805070615ec24788970e921a34047869115b611ac1d88b15013e15e4084815d00aa2f2c5ce84ff01ea14b41328c6914ea162c43787cf07fa19f40678a93031a24542b5496f8caa25643ed82c907061d24047868d0a0a1a4456d844108d6101440283b1162a027c2bc810902ba01545e584ff01ea09946348a750b1621bc3e783fd12de033c33e494b92fe29ec30d80350ada112424a807f0b56266c63f82ab052a27f45a6872d005e118442888810c721d9438c809303e21fdc5aa83e51462136c147831b0aee252c6408c8712fe06842718b5507ca26545b9897d12f225641c187490a0a1104402815d17962e7407a852d18d2151c641858b130e2d82643c655168e321c282894f0705252e4bf8a7b0c3600d42b68449092a01fc2d5899b18fe0aac14a89fd0ef2290c1378b4d0e5a00bc2308851110218e43b28719012607c43fb8b5507ca27e454185f91462136c147831b1902252c642865496c3278c4ef8b6092972d1c64385050706256c4a58c1095b727944ef811315b62c1c20c4c8786f627944ef8b470e0e14142fa8383159a2e2c55a8ad102262b6c20c4c8596aa0f944fe877913f22a0c2fc899512fe25f44bc895912be0e0c13a87490a0a0c5c2208669100a1ae4281815d173a14b42a38b150045320e34b87cf004532064bf8a7b0c3600d42b68449092a01fc2d5899b18fe0aac14a89fd169a1cb4017846110a2220431c87650e32024c0f887f716aa0f9451884db051e0c6c4ca89e513be25f44bc857b0de210141c181130a0a29542208b471662201432a874902ba2e742968547162a227a63fc99512fe25741c18a7b0c3600d42b68449092a01fc2d589610e92195463f8b470fee14141f28b5498ff266c4cc89970da20a5444082ab0c7223ec0ae87650a5a1c640498b9c98fb2cb44f289df01fe2c1c3714c7b8a820baa4f5c96312c225746314a6994d208ba633c983130a13ca52cc0dd05aa0e4c07a89a514a22962531c97f049203b432c8a6318ce17325cfc0c5173d2cae595874313d531e64c48a1d13b6163c0b082b5178605e263bc8ff037527b64f389ed0d8531d643784e898e72c6c2734c718da2220253fca7f0e922eb406e4c6f8c721d92522ca4504e92e6e0498639173531b61f78aa70ad5297658c8a5c96c328745b04c6b91e623e453880dd0c7a222426880b30ff603143a44c69806e109408f8a6b064e215a540c4ef07a20b7c05681c30262098400f850f0efa1aec32c82490b9a2a04633c3d908c213ec2c2833c98cb03241e587510f2e23145204c639696304e5328b4e949b29346094c618c4e0cfa62fc4ab03ad31762358bb9977213fa538c2d5107a197c2ec8a7096a3278c4ef8a230a961b0a53ec96314fa2d4413a4a798342138a53dcb8502b929464d289a31342266c16a8a5114f61ebc1178a6b0cbe29e442b4a4f80b22aa43814a438406290c5a38a4e975b03145d64c5b97421d225b1c9410d2e2d8a62cc9bb137226644ca862d03d216cc586843898af23942a686fc94bb1bac52e4c55876e2b9c4004919963e2b2c48789190999314e48d88df09a5313658f8acb1899314635b853b01d1313e59d8a1d044e20744394c4d8ea62b042664c4b962603a25f5cbeb033531263d4868c988f080c2b24c4593be27840de4c43826e20aa5e4cb1f13ba0c542324a7785de1cd25e9c2ab17a6070c0988261003e143c3be8a770cb22a245e44a65944a28ac1c18a6504e9310619f862705312e5e5cb8734987f2c7c4ee843700e6089c2328873187b2e540064b4587be2d142964b9197222ba25f3c78f15b20bc42f9800305ee0a3c42482230fe202f40cd86fb0156295403e81bd165604fc4f54c15982a25645a54a2f945e1de425c8be707352f6e1d88bdb05c930ee184809497cf28b45f3895912b6195413a8b47176b0c5c101826e97cf2f9c5da4c3995a222f2541ca83030530d62208c34986f0f941bd8c358a0a1c1c5274b5593fa1de42ee839b09722d525d2c7b7174930ce2fc81e4986318e406b4a5b94b61182617c75908c130b650a8a1709e5303e02b8c0e982b304c1cd832f0972210c3bc8c1504e930ae59682f8985311640b94c2788421a32607c9c915ba14a42498c0f007530965408460979f2f3c1244c23967a190a610c4fb0d4a074a5f1cbe30ef1307e3a4869108d5) (q (ReplayFast.packedGroup 6 0x1cda5c9cb191725367e58c8add04712dd658c8add08e1276e4ed8b0f16e93676027840f0f2e167c6814c11820e1e9c6084d9b87fe13846084d9985de07546084d978d6618646084d9586a6304263dc11518212e7e3a48b9f02e92a063a48a8118f52ef61728bbd068e10ea543c2e5150e02cc2684bed82ba2fb42964b45968a0572621cc4302b9364e0ae826505a936460ae83df08a1363e117867d0a2a0ff2536c22f0cfa197c5364d8d845e145407a4bb5976a09d25d2c31f005e1a6c3964bd1863e0aac5e88ba49b170c7c0178bd10bcd2ea65d4831e97632ec418f4bcb855610745e5885100952e8615583d117492f5e5eb82aa968f2d1c14a82aa98b7044c0e98c5b0f8a035a5e9cbd303e2044a618c1d31862316a62fc2490d1a317c5d04bcd84922f340764d898a5a03742ec4d87805214b25fecbfd0705311e623808e9b0b181c20e4bff80c62ffc6034c338ef230cc0ce4a478ef21ae452384b897cb2f943bc4d838f6e0672524ca490339360601783d10bcd309e01787590e592a0e5418c269293189c42a89489263189c26e8930951b189c1e98a8c9aff13542c489489afb135410349c7820e0f9c4e34d7b820e22fa6bcc107111d28061ff817714012b4e1ff867315a535de1ff82b69aeb0ffc1c84d7387fe0e5a6b8c2ef014e2b4a6b7c2ef0d112596413874512c935b641387a1126135ae413858c9ad3209c14e4ae988fa076c5744d6788fa1ac44e349a788fa117c4d34d6588fa05545694d6388fa1aba6b0c47d0289357e23e82109abb11f43f14d5b88fa21d2518c30909b628c26acc3090cf2269a6abc3090179355618485c49aa70c241c34d518612221a6a7c5690daa25226a6c5690895352e2b4856098ef137c3c98c769a93137c3ad8a8c9a8f19f4109827e9a8b19f41c983fc9a8719f441e8a6c98eb215c2c58327023d319642b858b18ea31926a0c6b30f3e28c269fc6b30022280269ec6b3101e2ba269dc6b3094e271a69cc6b30452269a69bc6b30afe2b4a69ac6b3077532364618c8c971717d45c54d3388f62592558c2a3156134c60e889309a5f104c4984d2d820631da695c40b18ed34a626b8c769a4f122c5464d2580b62a32691c10f146134861538a309a3f105c5184d1d8e96280268dc54515d134661ac8ae89a2f1dcc4e34d1582b2269a689c52b134d34463fa89a69a1f14945694d0d8e4a210a685c1830fed342638c80929a0f037416a4d05872603d2543c889150d29062128a409a071ebc520c35d14812e465968b910221303e58c8c0e98a32c4c6284c57961e315a485cb0f1215340658d8ac10322118c2734c1b966a306a61ccb2d187133fe596800499fb2cec4394cfb967617da67ccb3b0b4533de59d832c99eb2d040da4cf3966a014a593cb2704cd33c659383e099df2c9c3554ced962620ca675cb150bb533a658786fc99cf2c5422a4ce596361e02671cb1b0959338658986b699bf2cfc21f4cdd965a106266dcb3f0d01336659686e299af2cb40884cd5965a0aa2669cb1300f92cbe59780d099a32c9419b4ccf964a21ea666cb250379332e592804299932c942614cc7967e2232662c9bd0141330e58d81de99832c6c08e4cbf966e1c4a65ecb3f0a6532ee59f80b699732c544534cb7962a0b5a65acb35113d32ce58980e899632c4c1394caf965a05b2656cb3f058132ae59f85b899532c9403c4ca7964a0daa652cb2503dd328e55a872299432cec2434c9f968217f264ecb350ba1326e59a802299332c3c0f94c97964a18da64acb0f0f8d324e587843499232c3c27e4c8f961e04ca646c9690d69322e593851699132c9c10b4c1195be0192642cb250c05320e59d803a990f2c3c0b04a6f959629ba629cb1918a531de4a18c76988b2c946224bb396822eca52bcb1f14ad29565968a5498ab2cfc62a4a8d953a2a325c5cacd1715293e59f8a4e98db2c4c6364c5d965a1cf4557847497132cec5c44a5d93a6297261acc3506812f7659d82b494a3044c3e2876494bf0ffc2804a6f963e01440fb84cc98fb2b6463e4a7194d612cc4bf8a7104ca0572521cb1b0d792d5658d83f4973b2e74175867f0db60d1c09b897f02ba20ac53584b31342266c47988f9045e2d542964bad975a186c3a481a10956138c5218a6f14be1a440f080f508d629441d88bdd02b92d6e5ad873494bf1d2452f869118ba1aa2640c2ef0cb52dae0f5825b1295245620e87650c0e18e253ac0cb019e03a2634cad306121b32632c24f18c9310e33f86db068e310a5ceca810a821d225d0cba10e912e9616f83aa975b1d245d68a58968f16ac5e5c07f17a7125462dc4490ada301e603835518b52a0608b8a8395062a044f58bd2950728bc5404c07806a186c1908c06970b2e1430d84ab12fa0922539ca7315052e165c28a8392f60572603ca7b049129362ee8a4d07c929be5b9824891a323446038a6e91a325e41244a6794ce29ce63283df14e529be5c28a6792ee0572520ca67148131ae5a68c6b09652d365a68a6f11a2232a5a6c8cf186a215a521c97f049129ee4bf8a7a986b30d452180bb0f820bd2521ca430e761c5405d4a4380021f7417a4c35986a290c000850b05e9290e39d82cd017530d605d812f05e92d56014865e98ff2cfc11b4a6b96e607844be89790b3e21bc3d78a6b10ad252e4a58667129625fc53d861b006a) (ReplayFast.packedGroup 6 0x277c5eb8df318de2954684877703422fa42718c49183e24dc5ed84111ce539de4fc89f31ca939d64f189df143a1b0a739c59d199939c64f089df19a20fec6644e6f93c2277c2ce876119a139b6583830f1ba539ae473890a983327f45f18a4d0c2a34244f089e313be24a44a08a471926287458683f3184214a415f8cf118321b0a734cbf91b3d292e220848f0592292a733c9fd17c6293430a893d193139965a98a450c5e2c0c0c48be108de32ea72fc9f913e6397a731c9f913e629245d44e6193f227cc72fca49175139765eb8b9b9736068272dcbb91b253236473890a98b725f45b98a4198ea232446688cf14812cf65818dc4947b003c7044e5991ce23e447b86151926068c0e38e0595223312724c799188939466c98c1f1771395e4d489ad1c8e27e44f986670af2027c4e28e571ca235ee5248ba49ca327f45f18a4d0c2a17744f5899b151223fc598897f12fa27944ef8b731036033c44a80711c9629147288a55160e1ddc6bd8d8518de34245ff81a1188a138c60f8bb91b2629c468288f718ea10f408588e71c9139464fe8be300e2291457b8bb5112a033c40d8a4d13362a2419e88ff166229445e98d0917fe36140d084e3183e2ee453889cb1ca2272c57b89fd17c6293455a8b0312962d4c2ac857b129e38cc702800d1cb2291a728cb5b12962d3c27a8a230a8e371c6e28be117e229dc62285e91ca228f421e810b1b460e3459e8c5b148e2c740228c8c9c9339246184b5b93962bdc3b5855918fe2d6c7194e5982163112725c99b13f227944ef89f312b6257c5248deb175237cc5e58e4b14a9395e4f5899b14d625fc4fc89f31a8a364c5dc8c1f09c606846848c6f17ae39565248ba89ca727e46fe4e5195ee27f45f18a4d100a28f43b5894b169e13d42a38cbb19360c3c2218a469c9f34244738e4e988b2fa46ba89e113be311456bccc904fa2b5a727c9fd17c6293430a843d02163084724ce49148d39365dc8a799a1229e460f4df395120cf453d8bd314a237cc5eb4e4b960e35ea724c3f3128232524e2ce4713f227cc7004d7b86362f7c0738d7b180a0fac57f897d15ee28f4135876b129613d46e389c515d128f657b8b2f18fe28f427a894a984f391c4fc8d83184d391e53d8c71168e31bc6f94c33952233162338d2499632b0458b8201171a06442318cc1154232c2574cae9153e3312685cd0b13f227f46194e459afa1b5a721c20116e9390651080611b352cbe4f289e1165d38fe4cf899d1a6d38f64f78ba89c772a4c6704e179606152c3df8be11c2d38e60278c351ac938de2bd848f171538d657d8b749c6710dc6d14e319332265c5694be79a8a2f9c5364e2f8fa62dd2539ca83183d299e56d8a6714e634da6e9ccbb172e2f72716cd071c5a379c5ac8d451b12205c6e94e2d9b222d146a18995102e29a2715c52919f938a638681871825389e5ff8c6f0b0a2f5c19e8bad178e2f12712c8e31162242a603cbed14d12a2e5458c069c470af45214e21958232ca70fcabf1b59387669d8e1b937220ec2f98da116ea09f456a4e199b262dfa70bc46f18fd376e6838b59079a0d7c6ed4e139b26384a70acb451b2223bc5344e1394da38346a14e119a0a22946c388ef1b19383e46488cd1b3938364778bec968f31c45a38c6f1a122eb2705cb7d150d38264748a991a49381e4de89b901c22d52702c30b171530de2208c369c0727ec4fa8e019b062ec26ffcb4912be2d3a6feca491b0137ee6838df996fa2eaa6f3cb4d1bce23244668d9c9bef309c4fd8d829beb27fc5328be3003229126efcd0b13f627fc6194a7f98e22d1c6378a7f1be734246f84dd19ba2258c6064ddd94a601842418cd691fb23f447d8ddd1be623d44ca8a69133a23f46c88ddd1bbd37ce6f38b449be3068460484e31bdf2eec6eb4de99bd22d4a6f6c8f514d2379447e88fb1b0e2dfc5358de7179a2fb42718bba92bb379447d8d871a8635145f68a6b1bc32ee45e68de092c325844ae8deb988e30746f4ca25169d379e4bd8dde92eb2a0c60f8bb911f623d45ac8ddd17562df46248a631bab37545f64c6598ca25d42c5859f023d25d64ba88ca9bcb2a043548c431772378e5318de189c6307a6efcb8316ad37765ac88fb11ea341c6edcdd31b1137665798da09baf23ec47a8a709bab364c6e9c99516fd2d0e0e38b429ba325844ae84411495373e6e788fd11f623d46c98bed133e26744ca88cb16fe2e0a6e7c8fd11ea2d645348be79332265c5c188ca965b2c945968be698032c9456e8c009687013c5a14c4189d62c3c49e8c4d18821bf2681c04f081e1e5c42b83271a052906027840f0f2e162c01b8a40987f2cec4e78c3e96ef23945bb491d923a209c3fe885c998b0c241ce8cc49b9b24742b483b310b92f864b386b307d22f826e5c6b30cd633126e4c91d046621726e3c96704e22f826e2c9670ace2f82651c1951945370e28f8cc4989f1b744e78c4e96e3274c58c8afb13122b74587859d08221d845b882389b83263c58882769b7f263c58880ea96472c8c4f086509b7b246c58c83489b77246c58c86109b73246c58c888a9b6f2384586838a9b6b2b2c58f860c9b672b2c58f80509b632b2c58f83429b5f246c58c888a9b5b246c58c84d29b572b2c58f81c89b532b2c58f84cc9b4f2cf43e84da5962e127a6d1cb1f13ba11926d0cadd1632)))) (q (q (ReplayFast.packedGroup 6 0x4e431f87cd1ab62d9c5e189ed19fa270433d806e99272ee460c861503463242734c9e113be39a46684c91992224a46494b2f94aa29426dfcb2f1b7d30667238d0b13fa29346e88be3183e309427181a11a1231bc5eb8a29145a30da6ebce471a16395c7318b6f181a2cc453d8a6b12fe27f46eb8d931c3237bc68289a1136626bc4da8c5b11ca306472b8def13422a2419e8e6312fe364c6828c5b136a26bc5358e191bae2dbc5988a7b15b627f44f289df0c2a2d4449589391282345472f8845155e2a6c54b8a8f1a8a12dc5398a8318922f6c0d08d0918de29447418c2517c63a6c63e8a55148a152c3798b8b16a530662208a4d17c630945eb8c6f1a12068462484b70d8e35146138a8f112a01c460c8bcb188e2ccc5428af718ee18cc4418c2916a224cc4a08da305722fba74dcd0918de2be419e8bc716620fac18d8bbf17be334c542886d1d3534564d08a89067a29ec53589fd13ca277c68a8c251ca62f8c52386c70f1628746248d4503423a4474e8d09166619b45a98a5116161eec6e34d15934229ec53589fd13ca277c5eb8c6f1a12068462484b70d8e35146138e911d3a2f8c5238b330cda2d4c50e8df3161604a46e3ca55180a371a5b7ce4714f629ac4bf89f913fa27cc4b189c51cee29245178be317ae293463786151a1206842718c1f1772364c70c8def1a0a316c5a8893d189212dc6a28a8f0d8e397c5d24b5191ca3262731ce571c8e27e44fe89f3138a27ac5178be3149a39dc5248bd718de34240d084e3183e2ee46f784011cc62e924d3c9891a1231bc544833d178e2cc44be89e512f2277c2a58a550eee0fac18d8d73134e2f7c5a889af136a10445428e9b978a0b1c6c24a6593d628bc4fe8be316a62ed45328b4f1d362ee460f84e3034234246378bd7150229344318a89067a2cc45608a6f127e24dc5238bbd14462dbc72980cf00e22944522854b15f639925b7c97d12f2278c4ef840116de35cc6884e9b93fa2f8c5268863145e2cc4535897f13ca277c70c8def1d2e2a3c20080f91d362b045378929127e34a45238b330cda2624422858f1cea394c04e8df3180a295274dca8f14f62a0c62481a11a1231bc7418e5f1ca53a7e4fe8be3176a25645a78a81149a28bc4f58b3114d625fc74f892b126624fc49b8a470b1e287474d8e9d1c322ef468a8ab51c6d3a6e4bf8a81188629345358e9717722ef460f84e3034234246378bd7156a38dc74d4e9f93fa2f8c52688631d3e2ccc7148db31552253c5c54e9f93fa2f8c5268863145e27ac535897f1d3e0ba46ac897f1502310c4528a4d10c62a2419e8a6b12fa25e46848c6f17ae394c2478db315522a9c55f8ac11d2e2ef47378d13035a24bc6c74d598342138c60f8bb91c323a5c5478ac11b6625ac4758d289d3f27f45f18bb512b22d3c4bf8a81188629344318a2f15120cf45988a6b12fa27944bc89df1d3e35644bf8a8118862294544833d149a218c535897d12f2123c6d98aa7157e2b0474b8bb9177a307c27181a11cde344c0d68e5f1b1d3566729851b080237bc6ac8e7b17720c6c1a28ac1183e29546d984e3168206846798d09034e31bc528870b1b093a7e4fe8be3149a218c51789eb14d625fc5eb8c6f1a1206842718c1f1772364c70c8def035a35145608a8f1b6625ac4758d289d3b14847484d1592fa25e45dc8c1f09c606846848c6f17ae394c2008c4f1786345255acbb512b22d3c55a8acf148a1a7c57d81891ba538a64fe8be3176a25645a7897f1502310c5268a2f13d629ac2478e29148e3a744be89791d3e2ee460f84e3034234246378bd71ca610046888b95189d3a7e535897f1c322a3c4758d289d3b3a5c5dc8c1f09c606846848c6f17ae3a6e7298e998a36100473d4e9794d625fc6c98def035a3512568c39f15a22e2a60ecac11662391c68589e513be2564537893f1d2a2fbc04e8b67180a183c52a8cf314a21bd412c8c1c9d2b391c685893f17de262473a4e93880237bc5dc8585067a2f1c6f689e717ae31bc68481a109c6307a748ca8f11d634a2747c94f17153a365538d289d1736cc49b8c1f17b53a265f4830f1ce13a1e5168a29176a3a1673e8b529bdf29ac5ac897f1d01398e4bf81ad183e396c7314e839d0626846f78bd69d0729ac5ac897f183e2ee4740cbed11de386273fcc1d188e39f64ac8b4e9cf722946c78d4511de361a731ca6b1a8a2dfc5478e5f91d62114694492f814634a44978b8a9cdb2d3c5a44c1994f637c45d68b3113ca277c06788951be62f2c52a8a8517be0c6a72bc99b11fe26b472b8c1907320a0c73689c51cbe2ee260cce5713362a2419e89ab135a23fc53d8a6b13fa30644bf8a81188626544cd8d931772361c47d8c1f09c606846848c6f1cc62f5a60ccd0518b630644e288e71ccd30666248a7312ea06845dc8d0914e231bc5eb8c2517c6293430a8c191cd539be6848bc7166227944ef8bf3180a2954528848d0eba2f147378a449cbf266c4f58c1f09c606846848c6f1cc62f5a736ca6b12fe364c5388d451cf2375c59880cf103601c47368e731cbe389a736c9c515b62eac53d89fd17c6177452688631cda34246378e6317ad39b60d084e318922b046268a6f1b66398c0c88b410d46123c6f98e27139a2e345238deb082228745788e6c9cf3391c4fc89f314922e92739ce771bae29ec56d89e113ca) (q (ReplayFast.packedGroup 6 0x2cc456d814900e2140c7458a45148e2bec50e8e65156a2e2a539cb6713520e64141809f189229cc0d08bb91a12364c6378d4517ae394c3e180cf00e22f145288a450a0629545238e890eed39d64f58a89067a34246378bd71ca627f459489e113c6140c2508a47184239d429480850aee2d946784e73963e2cc4535897f1b26351456080cf1ce636ca5b3c97f1a0a364c5dc899b132a2a046218d8711f6307c27181a11a1231bc73b8bd6935329ac4bf8e571cc6316c4d48e1917722d9c52b8c2513522cc46848c6f1d062a0c6f687cf184d29e64e28e77187e31bc53c4ded9a1231bc2c2833d178e2ca436387eb062a37b45eb89e713d233cc2678c4503fe389a52bca6b12fe26a470c8bb913d628bc60f8a7309c606846848c6f17ae295c3e78e5294af2a2419e8bc716522cc44be89790d8e1fac6888c4503fe2f124d4cb311c8e29ec535897f13f227f44f989ad1352295c4f58be31496177473b8a49187e31bc68481a109c6312460f86670af22ee45d28d931a8a033c44a80711c95292e4d6899b14f629ac4bf8a4b13fa2f8c4f5899b1a1231bc5eb8d0918de266c544833d178e26b45948b3114d625fc4f289df03fe1f3c06f8bc51ca630844208667188a29cc3bb84cf177229546c98a511a8a09643858a4516d63612525c1a109c6312460f86670af22ee46c98a4b1a89295e53d8a57184a266c5358d0918de2f5c4ba86670f9e309a52bc1a11892199c3e78c26949727f45f189eb16522cc44f089e513be04ec0ff87cf148e394c61f8e27188a1ddc2f88a5517a609643858a4517962bdc15c830f1992315465d82910ed62c0c6a04e639cae391c535897f13f227f44f989c51cee29245f18c3f149a31bc68481a109c6307c5dc8d931c32341462d8e6310821f3c5d24c0f90da303a56bc9b1136a34245e38b2913c2278c4ef81ff0f9e037c5e28e531842357e3c58cef027207ec6af8bf315ae33324b2cbdb13832afc6d74b6b96d60c946794d1390c6185449e88e719d2245c6898da91c4a2e765538d249cc7218c30a893d14d625fc6c98a711a8a313448b88e719d1395e72b8e63173a27046b5897f1a0a364c5dc8c1f09c606846848c6f11c227044778d051b0e268447a8e6117ad35ae7238d0b16de3034535897f13fa316c49e88e516a218543048883149a30646b58be31772364c6f789651a8a1e2c6138a4b1b662a9c4228c7692cb35ac47a8a8f158231dc6d98a6f12d62592734c9fd17c6391c6858c0d177230644318e6914ae36cc5238933126e2ef457c886d1a2939a65598ac3157e29145de8761139221b4734492b94aa2ccc74849c19cae2e747318b6f11c2391c6858c0d14d625fc70c8bb9183218544528d8d1382316a61fc9eb145e2f5a4e0c93d11ce3262470c97f1502310a6ebcd0917ae31ba5cecb9d1bae2ee45b3c1a109c6307a5cece471a16395c7318b6f181a375c5dc8c19100a2cc45358d0918de2e746eb8bb914e6398c7238d0b1cae2dbc6068bb9183234245b38c5b184a28bc544833d150218544f0897d13fa278c6488b0d11c227044788b51126624e44a08bbd148e2bcc50e8b6d1a061dfc61082bf0a5230fc678863f0f9a35045e1892a9383398c7238d0b1cae2dbc6068bb9183234245b38c5b12fe30945408c43114a28bc544833d178e27f45f1861514d62dfc4e08e5318fa2f145ad8e4e973b16147418b9d067a2a0c4a388f5128a27ac6f28bc7114a37b44d989af136a12dc3638d8f184e22540388c9b1b0a25845a08a8515ee18cc61489cb1b452e766848c6f1c8e342c72b8e6316de30346eb8bb9183218545988a6b12fe16147418bd7067a2a0c4d089e713d228b45178b9d1d0e2a0462188a5192625fc5408c4313ba0cf46848e471a16395c7318b6f181a2ee460c8615166229ac4f289df11de361c6828c5b16a224cc49c8941177a2fbc5798c1b12fe2a04621833d1a122cc453589f913ca277c72f8a9b152e2a3c5288e7b14aa1ddc1f580e706363a6c6018d611af22f7c2e58da11b7e2b744be89e513be2c1c57d8cdd1b420fac18d820115d136fe1008da71b7d306e61387eb0dba306c73d860f1d222d7c3368b2e99272dfc6c68d8718b623dc6498c5b0c2a391c6858a6b0fd60c5473d8c8d12822fbc72c86dd1c4e33cc72484ce9927309c64981c711c62d8a68ac4931cd124ae0948cfc96b712dc5ad8d8f15ee01c45224e4f99222c344bf8a81188628bc544833d1a1227844be89fd12f2278c6888d8714be39ac1f98e4f128230844f68a4696b725fc5408c43114a2a2419e8c6f166229ac4f289df136626bc4da84b71b1e033c44a807114a236145228a85160e18cc2ad8c2916be29545ad8a371396368a5adc9fd16b63502689c8e112fa23dc0d18d0298fb25fc5408c43114a2a2419e8a6b12fa25e440d848d0aae363c5288a45096e31f46028d1293833244586897f1502310c5178a89067a27844be89fd12f2278c3638d111b0e297c73583f312823084523870113db14a46784b6792fe395c7318b6f184a2a0462188a5145e2a2419e89fd17c631bc59889e513be34146c688ef1b0e26cc4d789b5096e1b1c6a38e53019e22540388a511b0a29145428af7160e272c5ad86330ab630a45af8d411b4628dc52a4b63939627a47238d0b13c2278c4ef8c9116c62c341f98bef1842287415f8cef0a52) (ReplayFast.packedGroup 6 0x27125b9cc6f1a1206842718b73138928a630a81cd14512dce5398a6b12fe27f45f18a4d0c2a073460f8bb91b263864538857916e5399e73b8a831cee238462d88e71cee23844e28e6718b52a0e53d8a6b150631244ba81a11a1231bc5eb899b1d05238647088a512fe34146c68d93133626545dc8d8711f625f25e5cac5196539ce5478e5e9d3f089c67b4e9393960ae40c48c259b462d747214c859b3e2fe46424b659522395e4748cc4974b056c6364b739a8a28a6648891118d92de667c8b791c8529ce53d8a7311ea28a45b98e77173629cc47f8def17722e9473b8d0918de30fc4e24ba58342138c60f4b9b934203e45cd4b73945229cc47f88f51c8e29ec4fc89f31cee29e45248bb91bde2dcc72b8ba492fb2f5c60f8c6f12fa138a5b9c9a10d8e2e6e5eb8b9b189125f668481a09caf395c53988f112fe25f45b98d931a0a1f3c63a4a2994e623fc4a18e571c8e27e44fe89f3145225444ab89c514f229245f18bb9149a37bc4318b651d2e10045478ac1174a2ac40a489251b652d964bf8a791772364c6828a7311fe37bc4fe89c517c6293473b8c3f13f2292447888f51cae391c4be8b7313e631d40ff8e2716ca2ca45988d5f18492d965b28ba4984b037c6184a29945206842718a7311ea30945d68bd71cae3a4c74f8c271ce623fc59484a118622f2c60f8bb897972cc44f089e31bde3a5c4d789b5136222546778bcb03f62fc45424a2994e623d46128e571d263a7c61381490b0a0cf47398e471a1630345948b311a1231bc5eb89e7145228b47438c3710c6397c4f289df154e2a5c6d98e9514a13a7e6128e7314e623fc74f8c3f14ca31bc7268e969d2730942c2833d1ce6391c6858c0d14e623fc47a8e57165210047498e991bde2ee460c8c1f10c6138c0d08d0918de2f5c4f48a29145a3a1c60e8b4f1d3a2d22612ce7314e623fc4fe8c25145e2f8c74f8a4d14ca2d4c74b8bb9183e138c0d08e991ca6397c6848a89067a23fc54b89a714a13a664708e9914d539ce7238d0b181a29cc47f88f111ea395c5948b3113c225f44f189df16e639cc4b58beb03422eb42718bd71cb631d44b28e271d1a29cc47a8e7312d6395c5f58bad17ae23fc0d084e31cb6259471388f116e625f463a8b291662037c6188d5f1bde307c5dc4e8d984e052404b882d0b763a346188441149a30645f78bb90a5237bc4d789b5164e07ec5f98bf119922a141878bcb0b82311a599cb33090634a454b8bd29abf27844f189df136a26c46af496594e623c472b897d16e607fc63a4e5b92fe341460f8e5a97d7161419e8e471a16303447788f111ea2cc4470897d16e634246378bd71342279c4f48a29145a361c61b8d0518ea07fc5f58c2716cb052404b8e8c97d7239459489e503023a346948b41152e33cc5f58bc092d739cc53988ff11e223d472b8b29166225fc4f0897d13fa278c5b98be3187e29346378615021a34240d084e3183e2ee46c98def1a0a25ac4da89b118ea24f447281ff1c4e33343678b6519de30c43f08ce8999b2b6c4f089df199a33244368b3712c939ce5398e5712fe27f46128a2f17c62a24526833d178e39cc72987c30292025c7468c5b1a0a364c5dc8c1f09c627044bf8a7313fa30945f18a4d1cae39cc7298149012e3a3462d8d051b262a0458f88ff16522cc47348ce7188a038a4e0cbc503413a36431893d11ca3a346d94e73984a29cc47f897f1ce630945178a89067a2f1c4fe8be3149a29cc4778e5716522cc447088a513ca277c6848c6f138234245178a89067a2f1c4fe8be3149a04345408a7311fe23bc4788e5716522cc447089e112fa25e44ef8b730f1637bc6c38d111a0a2fa452f8c75127a23944f68bc5199a33244368b37177927064b58d87135e26d44e089b1136a26bc6848c6f184a28bc544833d1cae2ca459888e1114a27844f18d47184a28bc544833d1cae2cc456b4d4798b6351c1838d85150a01d452f8cef032630824e0cbc5188a1ddc03a8a851b0a270462d8d470e1624ac5284e738342138c60f8bb91b2637bc3c5896a938330945178a89067a395c5988ad698272ccc2418d29152e29424b5c9fd17c629344318bb511e229ac4be8b731a0a351463a8a8f158224f44728d291b6629bc4b58c12977b27045de49ed93fa2f8c5268615145e2a2419e8b2913c2278c161826919d2291c6108b0d13d929ce5398a6b12fe386453c8bb8935302146434a739cae391c53d897f13f227f44f9899b135a29cc4b189c51cee29245eb8be318de293468488630342138c60f8bb91b2634144d483990506027c5d28c490f8605247398e2694e7266c53d8a6b14e630945b38a73184a391c6858c0d135a26544cd8e571652398c1cc8283184e1f0c0a48e7115120cf45e38b311c8e342c4bf89e513be29f46e8895d10c62b040678db31d2a37ca738cbd71c4e31bc68481a109c639c460f8bb896cf2d9c4d4809f189225d472e4e71829234240d084e31ce229344318c1f177239ca738cb311c8e342c535897f13ca277c6c98e731a8a218c0678071088237cc6238a550eee2fa47388503061e2fba74ace95182e2952539c99b15120cf45e389ad1cae2cc453d8a6b12fe27f44f289df13d62f8c53989ab135a266c72b8a6b12fe398c1cc82831cea06842718c1f1772364c6a289cd1cf206042448ac113fa2f8c52688631652))) (q (ReplayFast.packedGroup 6 0x24747074d2791d2349a6a6c89b0fbe34fa693c1ff193136de70788ca98ef2c6455f8e8a9a93383c465497f952a23ac4bf8c991106352434c8c7692ff2a544758181116225fa462c8e9118a33a464c80df116236dc6a68d2692631214565893d121633a424489171262313264ac7cf192936964e48da09263041414c8dcd126135f62f989a51a9535a61e68da8923b30246194e2591d22a7446382551c4a182448e8d6c9a9717cc5b48adb1a452a3649c8ac5152223a42428a8d090a24e45628a91118a16b4304804d1a9635a46be8da51b592a366748d1312222a342848cec9b4b25d46d24b2b981230ca66ec2551a91305667489171b5137fe4ad8dfe9cb7287472d8a6a96972d2c4ad8c149aaf22dc5af85ed1aae33745958cd69a2724e47124d5f976e0bc2666c5dd17c523ee67e8c3d1b4523d60f18251180d2e0e1e6835f180d370650e83a71905354e6a98c3b1b812a8e5518da299cf26dc4dd8b01134b288c69d4e3b8d3a38ea6ecc9b918062d446ec49a397ea33526e7c585067a2f1c6e78bd7134626944658e0f19ce2f342714e0f9c1e233c5c14dcf9b9e2ee460f8bcd09c5339e5ac8ce711ea23bc60f8bd7177226845f64ce799ce2f5c47d8c1f17723752673c99b177638625b6c999132e383c4654dd59baa2d62749c8fd17ae2e0452c48e18eda22d44704bfd93fe23d45a381cd149a2f8c7014d0d95760b846764dd99372300c6ba8ad51bb12d465798b5096972934220832f17c62d2c6868a271456257c5fe4c15888230525a8cb511bb1388e4de89b91c45311e6d08b5184fa2dd26e0cb55148602446e04d2d8b7632624bacabb08c633b259ec8ef167a2df46f38bab1b122d625e5c8f71ad533be510853d182126d660489b51bce37ec6a249b5936a350a59ec8ef18122cf2613c57918b52dbe6828c091bf5372e54f8dca94d728745354df99bf22dfa6b5cb7d1756362262dcb8116fd396e69d84b498672d644dacdf91b212cf65c08b4492970b9c6924adb942e284c69d49f3943a0afc5ee4d7b93fe29345f18e02956325444ab8ab09beb27fc5f18bb5148a37d40a08b4e96ff29a46838d9116fe379a707ce0f170529866048a6098cb383c63248fd970223f24fccc0916f9391e72389f913e635ea5e1cb1514f138260078e089ae7300c6cf4d29850e34a25b0c2e7185526b63758d9e955f2b1449d83811b5d337e56482f3039a20d41b18cdf155e32ca4d5cac51b5929c649d808d1b5d2a0e56386531b5d39de0388cb292ff2a346954a6b8216124c5ee4aa3987a2f72552caa5154634ba539cac11b512cce3dd8e6c93cf279c5eb8b329bd32ed4164848f1bd12e6e49b8abf14dd3a165da812900e63a124f0cbb50ab213d47424a7b897e332274bca1b16062f825c5c57b129e225c5c54def9bde2ed25c5cacf171537be12d81eb1d0939867308bb4988323ac6204e618f7620747424c398ff230e2658cbb506ca10bc74249c591ce07fc64c49fd8822321a53cca7913fa271465888f51cc223fc5dc8def1d2e29ec4f08b9b151e29cc0e68e20938b29345f189c49d2f32c447f89e11d2e29e45dc4cb1996229ac4bf8e1914f22ee2658c9c5196239dc4f0809f15060a0c535897f13fa27ac5f18c3f0bba293463788631a1206842718c1f1772364c5388d45158226ac523893f0d4636ca4d5c9e10506027c54189cd135626b4539858f143a2d8410a86631ae62e645e18adb16820b241eb848f19fa37ac1138b3d129532c64f083991c8e27e44f98d7a95b72b6c60f8a6b12fe2ee46c98d4510c62b042c881cd17563a2c6d98db5196224a40c889b511fe29ac4bf8d9314e2351447b88f918da056c61981c6936b2e347138aed09262dd2733c1291a8123865e48cb893c7287471549e19cee29cc56d8bab14d625fc4f089fd13c6238447a8e67134226d44d88bd718de34240d084e31cb6307c62d8bb91b2635ac36384b71a8a2a3c5b78b290f9e037c09d81ff184e30c45238e2717c633bc4ec8a4d027207345cc8bcb19662f6c5598abb0926390c5c64b6f91c223fc47a8e771cce26845eb8c6f1a1206842718e5b18b629ac4bf8c1f1772364c6b584b71a8a2a3c36389b311d629cc7238d0b15b62eac4fe8b6f181a25d42208a4d17c6309c4228d2d18ee35f44418bcb19662d445ed8ab315922aec4a08c47171a3a4c5f7497591e623c430a81cd16a232446368b6d12e935ae4bf8e6711c223d473b89a117ae31bc68481a109c6307c5dc8d9311fe396c62d89b1136a23ac5398a6b13c2278c5418d6b127a2ca43e780df03fe30c47138cef027207ec6b18bf319ce31bc68481a109c6307c47589fd0f16309c5f18a4d021a33346208a8a99cf339c6a28d5f151e2b041998cb317a6193c3368c7698832a5c3368d289ccf2384477897f14d62d647338bec92eb23540e34e6794f22ee2470ce7711c2316c535897f1cce25d473b88e118b6399c3e78a79127a239c4708a7314d625fc4fe8bb91b2638645388c411772344c5384c41949a2f8c61388411a8a31045608917122236a47228c6c988333a4620804d122635f46364975950625d43e788e714e629ac4bf89fd0cce15e46138be3187e293463781cd1a1206842718c1f1772364c5388d4511ee23e45b949759c3229e45dc4b7398da056c0e38a9111623492733ce7711c2316c7338b73187e) (q (ReplayFast.packedGroup 6 0x26244d88c8694c7298c5dc86a91b9e379c73d8dcf168e25fc6048d0918de30fc701497f9b9e25fc4bb8b7d175539ee73d89b51336375a4bfc97f1bbe37d46e78b4713362bfc4c38bd718de3424604809f18be380c5608de716b22f2c6358863039a274c4db89ff13762df45d58d890ea629647138b650c16056c71d8ced17a62a6c62689bd136e27ec4dc89bb13ea2c740c88b9f15da354c178836d1a362e9c5ba8b0712dd31366268db5127e2d045238a1d0b1e359c1408e2b17ba33f46188b371672064c2b787a519112de65768b7894b3379c5ac8b7d175636243a98ac1136e27fc4dd8a59189a36d449f8b411cb6291a52cc9bd13722c740c88b9f15da354c1788c469beb37d46e78a59132a26845eb8c6f1a123024705891b1bce341c5628901168e377c4fd89f501f2317c49b8c631b062ec2631cacb10c62df45d58b7f1c5a2a3c74e8a6f1562318a6facdcf168e2d2c4fd89f51b062ec252cca591b9e2d1c4fd89f51bea2eb47138b471bbe373c6f38b59136e27ec4ff89bb13ea266c57f898717ae31bc6848c09136a2b1404f8c5f126e27346bd810d10c62abc6d78b371762360c5be8a471756163c50e8d891ace1d4c1408b911b6537d659e8d0918de30fc70049779bce25dc5ac4a5994c62f6c7058a591bae302259ecc0916792e465a08bdc975b373c5a389fb13ea2eb46848c6f187e360c5d84bad9b9e2eb460489b517ae2cf45c88ddf1812027c59e4b9198be2d1c7058d7b13ea27ec5c88d8317612e4649b8ac5021a36bc43181cd15fe379c5ac89ff199a2df45d58d890ea631346d98b9b0322244c5cf8ced18da2a6c5498b3103fa2f4c1238813172237d44ad8dea972326f44db8b0715e22e426bdcd7b168d25de6c488ef16fd377e6e78ddf1b9e25dc465897b1c0a2dbc4d0899517ae31bc6848c0914c231ac5208d2b0c162ff44be8bfd096e2dba4becc5f12fa2d1c30a8b4b1c0525f65be88e7127a25f45898b471bce27fc4dc8bab16fe376c5bb8ce9165207fc09d88d71c4e31840868c411c3e2f4c705824715f22724545886d188e291c59689e71bed377e48189eb14fe27ec4fa8d83176131865a58e02991302e43418c970cee3222556cab915592ff67028dcf16de26845eb8c6f1a12302463589951a56182c4bb88cb12f6298452088e71bce341c5fe8dcf1bce2dbc4ca89a117ae31bc6848c091a0e38146358d2b0c1625dc465897b14c229045a38c611bbe07344e289331272382c6ec8af3041a27e42a68a8f1a1a2e7c4d78e2293f326545bf89f9175527166e789a117ae31bc6848c09132a27142a68b7f13f22eaa4e2c10d11ce26e44dd8ce9138a2c3446b8e271356382c4e88b51026a357a6efcde7132a341c4d08ddf13fe29345a58b7d17562dfc09a89cb18ae24e44a08e0b17de37645798e1b001a399c6d14c578a9a272c4738ddf137226ec64c8c5716521f3c06f813b161a37dc6188bef03d221dc5d789e297fb317c49e84eb17fa2d1c30a8b4b1c052ff667488d517fa2dfc4fc8baa97fb2b045478bfd19d9357e6af81e89ccf01cc7334d2b91e2316a630cde7132a341c473861518c22d2c5be8bab16fe15345478d2b108a1b1c6fb4b6f9b9e2dbc6048d0918de2d1c61f8e0296df2dbc7498c6f1a122cf25b7ce051b9e379c5ac8977119625ec4cd8bd718de34246048b6f18d62f2c520860b11ce387430a8dfb1b9a23fc6134dcd98be37345be8baa9bf7387443186151b9e25dc465897b13362f5c6378d0916de29044738c091bce2d644da8dfb18be2b0460a8d6a9b9b24f45ac8d891bb6373270ecdcf168e2d2c7014a639b9e298c2718c1e92ff373c5a38b4b1c052cf659e8c5a9bf7239c7028dcf168e379c5ac899b11fe2f5c6378d09181231ac5e58dfb0c162f9c4c589cb12fe185470189dd1bce2d644db89ff13762df45d58d89090a068c67489391282382c5238af3143a38724bfcb4b1c052ab63908dac954b073430a88e719d2326446a84891a5e2a945568cec9b9b068c6744e059b9e38146848c6f168e30fc7014e059c0a373c4bb88cb1bce25ec6048dcd132a29845208d07096e317c49e897f16fe2df45d54d079a8a2e046834dcd9b9e38144bb88cb12f637344da8dcf1812379c5ac8b3d184e317c6008e251b122df45d54c01968e2d2c7014a8b97a6389c545824710da124c0858c009c4b218c30a893d159623a47128b9d182b24f41e68c14981f2be46074e0591d2373c5a38e051b9e2d1c4988d0918de30fc7014931962a373c4bb88cb12f626e44dd8c09126226cc4d88a611482247454688c71266317c7058b5105e22edc0f449319b9e25dc465897b126227746e78c09175a2c545898977119625ec4db89b9167a2dbc62d8a4113162a347058af313a2311c70d8ce705e2352c6a88bb718b124c662f88c71b9938167138e051696380a6e6cb6f1481231e5658a9111d22a74463893d1b9a24c46c64c59886e3162546ca9112722a3446286151696380a542ca2b044e320c38b86571a7d25fe1af897e97e3118c4ba8cdd921a31ca6b6cb091b2d37364748a9d118e37326c6cacb11d22a744638a911b1a37362d686091106373466e8d6c92fb1f3c2138c989b1b2a4427588c49d071b745ee4b73963a36a24b7ca1d12dd39165fa8cd8923b26544bf8b7f13f22eaa6e7cdcf18de34244688b851196) (ReplayFast.packedGroup 6 0x38cc5ae8e2e96172c2c50d810b0a9623945ca8dc4938736643c44bff98122df26cdca211c82366c528853d17fd28e665d8a3919b533e667c89c319f526c64ea822719f12e7e28d88411c2131ae57d8e2e9c0f2bdc71949a39a6a2d7c4d14969859e27545ee4c05841227541d38cf69b9f30146e74de197863782638cbc318e1240e4818dce9a172f0c6854a7f978629fa6a6cbc31a992cae5e18b2a9c7f2f0c71f4e39978638e2718cbc31c61362e6c58dce9acb2f0c6b24d71978635c2634cbc318d136066c08dce979b2f0c5e64d1d9786347269fcbc31a7d28065e18a009a1f2f0c6874ba99752373a569cbc315a534de5e18d3698132f0c6044dcb95b23904030877719ad2f865118be09a7b372c69e4d6d944614f46b64e2d975626ee59e8976970f2b7c5c348cf94422c144674c3d9396089c7198c3d19ed2e1e2f48b87169726344c88d3c999b042c6e049b99442294c63d4c5f9786317a4ffcb5916d9341e1af8a689bcf08245f14e03933e34ae52088ca99cf021467580f313b5317e4cc89971ac929f65e1899f133a3592526ca4d187d2e8671e8ba09b87370c6e74e3d9b9e361c53e8e3c979f291c5588d7f1b91258e5e18963183e2e845e74e0d97b636445ac8b4516da2dfa5f3cd931a8a350c5f38db71c1937d65368d4516d92f5e47888f714d12f3e5e784e2934317746c14b57978629fa6fecdfd1b9d395672a8dce92f72f0c5e64e1198ca3a04708897b14822d5a531c99d132e2eee5dd8e809c4f2fbc6988e92968b2f6c5a28d91133e26745ac8d4894d337545b68a6917da2cf64cf899d1a9134c64af8959144e2d4a603cdd51b6e2db46034dc99b9234c2700cc1f050212d45cc8a6717562f6c7218b8c95032fcc6b783f119912bb66db8b6d12ed29360868a4d1b0536de4cf899d1b6d291e5268d839b9e370e6c38e3d97a238f45f14c51958e01c46284d0380d6397a472ca1b025227645ee4a7b848e29ea63cc9cb13ee0e9c6a08a1b025233da53acb13152629d259dcb0f167631e24f1c9cf057e278a694c8e51a5126b657c89d3135930d661a8d02953f2a7c6e14dcb9322372a617cc2f148e360a5f1cc2f17c6360a749ca4709dd2f465f184ee9c2b206c6364dd38c5e374a6f8c4471be12de64e48b7891f7276447d4e179446385a6e0c9cf1b8128a62428a289a532a5c6944d8f8702310a535c9d514d538be4e48e2e9d0b3a142ee4b5193a22d4274bc62f1d2d2f9e6c78be69c3f24dc70f497792ee38526c7cd8f119936765a68d9c96db2d345b64b97972e3152740ce8116b1290e4c7899114852e865d08e9317a1361e6e789f113ee39524cacb4516fe307c5ed4b4591de307c5ed8b44981f2cec6074c2f985e373e5e18dce9b1f351447888f71b1e26546c34e4393922bb47214c39873e30e25f2cac31b55378e4368b46945f04ec6504dd39606286c6e94d7d945e35f26a5ca2f1a9538466f18e1097a328bc5e84bef97de2f92688ca2f1a21361e6f18d869a3f28bc68f4d23945e348a690ca2f1a4128c65178a309a8328bc6a04d39945e34e25d0ca2f1741363e5408d8e981b30345f24c3f957e24dc6d74dff83c63752538cac714e13a16742812900e637fa6efc5dd149a04345388a45136f256c4af8dea94f3205c3a98dd4945f28bc58a8a78919f14f46cb4e4194a63902741ca1d1d0528be5178dce919307d46d149eb93d632ea6f8cb051432374a47ec6ad0a1a315252dca41119528be5178a5a9a5318946944b4795f2367a637cb65178928262ce8d9e9cef2a445648e7698ff31fc5048cba988724ec6d74c0593f627d472a4e33939638ca6b7cd6f180a2fd452a4c65969a3192685cb5914fe2eac6c84c7191a22e144658e0f181230ca723ce471206373a5f2c32f17ca27dc6388d0b1b9e360c6174be598e2342c6e78be5185d2a064528de38d522ee46f18a81188531c66388c6f1a122d1c6f888fc919b233446488cf1b392ec64688b851b6d27ae6cb846e9bc323cc47c8de11ba929fe5be8bcd1891332e66887a31995240e6c58d811d2727bc5244dcf9b9e3a4c4818a7f13d627ec4fa8d83176133164758a9519893a4e74989b7035a377a749cdcf1d2630246848c6f168e30fc4fd89f51c013a4e7498c6f1a12389c59e4ad1929e2b42713c9b70506377a4dbc9b71c4e373c531899513422f5c6378d09181224046ef8df5168e03e462f8ce715da34ac7014ce799ce298c4d08bd718de34246e78ddf1bea30244db80f918be389c4e98b471c06379c4ca8d07120226844ff89b9199a2d2c4dd8d2b16fa073459b8bab16ea2dfc71685f305e22a3c74e8d41187638844b488851c0e0d8c6f54ce794c626845eb8c6f1a12373c6ef8df5181226544db80f918be389c4808b4719ce2bb47018d2b9a56379c6838c6b16962df40e68b651756182c5bf8a8f173d339e4e9898919ce17cc4ca890113722dd459b89bb1c0523761bb881b18da237465449bb9bce341c5608d2b18d62d2c5be81cd01722d945d5860b16fe38b45478e9119da060434c88dd192d26de53189a117ae37d45a38ddf0b3a373c4ca8c6f1a1230246958de71a0e31ac48089d3136e26e44dd898901f2317c4d888b700262da46238ae315ca2b9c5768d3b1cf6168401c81cd1aae2f4c5498e09173e182a73dcb4b1c052e7e5be8b9f175638b468649b18822))))) (q (q (q (ReplayFast.packedGroup 6 0x23cc61a88e517562cd46e7896317722f5c6c98d0511e630d44728bab1a06391c63d8be71c1e34245d0833d178e2f342718a47047625544a88af71c322bdc6e78963177223945d58c7b17ce2e8419e8bc7179a138c598892d157626d45c6492d966239b457b8dcf12c62ee45eb8d931a0a23cc61a88e5175623fc4a18d031c8e31ec5f38ba1067a2f1c5e684e3148e16444ab89531562249448d892d168a25fc4e88b5d1b9e258c5dc8d931a0a291c30a86e511aa33a40a98db696bb26d45c68c7319862c7458b8da316ba38d270cce19148e073455d82e119c138665c689b50bfe29443368cae966b2c8453f8ac1102e2ac46258925166236cc5a08b3512fe2bec4bb8e42966b34345c64c2583ea309267fcdcf12c62ee46c98d051b6f296c7084d039b9e31ec4b18bb917ce291c6818ba1067a383c6848dcf18f6258c5dc8be71b6e033c5288bc710362f140458cff166a2f5c6c98d0511f230d40ad88e51c322bdc57d8b209c332eac4808b0717420cf45e38a47039a38645ab8dcf18f62e8419e8bc7179a138c52381cd1cda32ec2f88007180638c46b18c95132a2b146764e1994fe2b046764d039a06301a507c2e1198532564e88d9f0b3a32e26dbcdcf18f6258c5dc8be717ae364c6828a47039a36dc6e78c7b12c62ee45f38d03148d36de53488f9019630d40ad8c6c92ef300c5cc897699ff373c63d896317722f9c5eb8a471856340c6034c2b9662373c4b18bb91b26341452381cd11f2032c61a815b18d931ee7078d091b9e258c5dc8d931a0a2e8419e8bc7148e14d411d895312aa254463d8b31007e0a342be80ff122a240c5e28a51195e30ac14382e7180e2f5c5a1c8f9078e30d417f8bd898f731ec5b68c7b11fe265c4cc8dcf12c62ee46c98d0517420cf45e38a470c2a2d646f08dd51b2223dc5a18dcf16b236445d0833d18f615e459088411206383c6848cff14a2372c7174b439686232c69b85f30af2342c590897f135a29040d188e7079a24f467449778be2317263dc9631772373c63d897716b23a046c884b7164125de6db89769643258c5d0833d178e2eac5ed8b2114fd2d5e2e4850d1ca925de63d8ba1067a2f1c5e684e31b9e25dc4ca8bab16422d5c63d8dcf17420cf45e38bcd09c6265448d89771756258c5dc8a470c2a086c632893911ce32547368afd03ea283c0fa8e6d116a30a46408a7718ba38644e58bfa941f272c6d14c95971a2ae4558894314d2245c66e8ce89643246c5238acb157e2ac266eca470b22255c4a9890919b9245e523859112ae254c48b891118e52fee45a8a771cda277463f8e551407280c5c349b5939639b44ee81f51b4622d46148c8114ee317470c8c7f1caa28845c34e1995c22c143098e5514162d5262ecd871976315458180e11a41372e60185f10be625fc56e8afd1b0e2c1c56c8dca98f725fc56e8afd1c1e34245d0833d1b0e31ec62e8e1915da2eac6ce897f15fa383c4b18bb917420cf45e38a470c2a373c4da8a47162a31024dacc07136a25fc57e8e0f1a122e8419e8bc7148e08ec30a895512a210146578bfb091a1f645908bc5122a21b464a8b99141e0e945828cd107e2395264ac9ad1bc6319449981a3192926d672389b512fe257c4ad89a116062c145a48e55169e128c12d8c550be2300c63549b5936a26b463288e719f625fc4e48de299f72f140ff890b127a1fac5ab4c7b94a22c1c56c8e2f0be6300c2f88dcb9976336c51c8d41160228dc69e826b134538be583897f15fa361c7178e55144239040308dcb1b2a17c42a58a391461325647386971929283e6c385f318062e642f883a51976336c51c8cd1141e350472a8a3518f538664bf8afd1c1e34246e789631772364c6828ba1067a291c6c38b591d0238646c88cfb14fa2eac1788165135a296c5e58b0716062c145288d211caa34a425188fd1c8d2f2e5d0833d178e291c6c38cbb147239b46908a7f03d60d7c5e54c5d92c62ee45238dcf18ba3a0470c8b150f162f2a62ecc5d1756349c7078bd312fe2b7457e8d0917420cf46c38cff14a22c1c56c89c91b3e17cc60186fb0be2334c65d8a39131e26bc6a08d11160228d469d4d279c8e383c54e897f15fa2e8419e8bc7179a138c52386151b0e2c543f5851b14fe3194565893d1562349c55b8bc513362e325e5ce5f1205375e25188fd84b631524cdc99b0be6300c4da85f116062c146a08e5504b623f24cdc97f1c8526d66c385f3180617c465d8a3903d635024bfc7df113639525e9cba1067a2f1c523886d1cae2f1267fca47047625544a8800f080a33fa62eca4716fe25dc3c58903162a397a707c8d1170a373c6048c331c1e232a736c9a112be256c2ac84f51cd92fc65238591039a255c4a98bf09aaf257c4ad89a112c62ee45d0833d1b9e34246ab8b0716062c145288b491caa2a4c5a78be70946317462a4d579a12258c5dc8ba1067a291c29a8dcf12a6255465e8cbb0d422cc448a8c5d17ce2a4c5478a51180e17fc3978903078e2f6262ecb311a122e8419e8bc7148e08ec4aa828d0afa03fc4818bc514a21fe42028c5c9cf7111c1c28e549a5f361c6178e9313de2ea249ac935143a34bc49f8bee95cb2bc40708cbc99f7267c4ce8c6895a7267c4ce8ad29a7726144c08d3a91cb36445ac8aec94b7267c4ce8a5a9ad32adc0c88d68937301844dc4a1b95e6) (q (ReplayFast.packedGroup 6 0x2d0c5d0833d178e2f342718dcf18f623b46ce88e517562e3473d8aa712c62ee4523859112ae254c4bf8a690016330c58b89c916e925fe63d8dcf12c62ee45478bff17ce03fc7174e819b9e2e8419e8bc7179a138c5318963177238fc69b89991d0136766e789631772364c6828ba1067a2f1c6ce4e7b98f62a9c6e7896317420cf45e38bcd09c6291c0868b371cf625fc6978dab1c192d0e63d8aa71b9e258c5d0833d178e2f342718a47021a2d0c70689a3166e39ec6d58d2e9347268c5a28dcf12c62ee463d8bff14d22e8419e88e5178e2f342718b431c1a2a9c5238863168239b46fc8937121a3a2a4d1c9a318562bc465d8c55160a2cd26d5c93b1b5d367661a8de11b3924364868daa96872d0c6158af118f62a9c4b18bb9148e218c6c38dcf12fe33542f98c031b9625dc55d8bff168239b44818a691bf209446d9893f17ea34ba66ac97f1c852fd6317869f1a81336e63a88ca968b268c6158af118f62a6c6c38b07168a32ec51c8cdb04861ddc68f826b17ea28dc66a49a398f62a6c6158007177e2d0c57889a3162a335c6718bff0be22e8419e8bc7179a138c4b18bb9148e18546e78ad31c6229a46388e111a12294454c8e3903462c442f88b731806390a588ce0d1272239c67449a38be2300c5d0833d178e2f3427189631b9e2dcc4d18c7b19c62ffc5888937136a37e2588c0071b9e31ec5d0833d19c62d0c6388d0914a22a6471c8033122a2ffc4b18bb914d22c445538a470a6a218c086895312aa314c5ea83c71232391c3f58df89347390c7064b7398f62a9c5d0833d178e2f342718963148e04346e78b371cf625fc6978e0d127636e2671cc7b154e373c4b18ba1067a2f1c5e684e3148e04346718b371cf625fc6978e0d127636ba671cc7b153630ac0038b4315e211bc5838d3500662c544da85f11c8239543568d5d18062a9c5d0833d178e2f342718963148e218c6e78a67175638bc53f85bd1c1a24dc5b98ce29a6b2d7c69a89a317ea106c66c4cd781e6334a4dac00718522bc473688c896872d0c6e78c7b11ca2eac5be8d0318562bc45d0833d178e2f3462f8813136a312458a8cd69687373c5a18c7b11da258c5dc8d931a0a2f9c5478c0711f230d44728bab16fa056c4808caf1a12340c6158af1154e2e8419e8bc7179a138c523853510c604346c3895312aa26d46248753187e38542f8800708de300c6bb8e411aba390c72a8e0d1d161ab42de893718a62d04539891917aa2c7448a8a431c2e34e46a089851306055c2aa4e159b9e31ec5d0833d178e2f344728bab16fa2bc461589b5189230fc6818b451b9e258c5dc8b4317ce31ec5478c0717420cf45e38bcd11da364c68288f9186a23945d58b7d15e230ac4da8c490ea6056c6578d03160e2a6c52381cd04861ddc70a8777160e30ac5788c7b15362aec6ee8c7f1ca938564818e15178a2d5c1238e4519b530fe5d0833d178e2f342718963148e04346e78b3712fe30fc7064b45960e30ac5788cdb1c822cd63568e54968731ec5488b6099af2c1c6158af118f62a9c54d8ba1067a2f1c5e684e3148e218c40583eb000e335c66a806117ea39541358c7f19b62d044bf8e8a995f373c6048c331761340e5d0833d1b9e340a615cc7b17420cf46e78c2b17fe340c1468903007e30ac5988c7b11da373c4b18bb91b2634145d0833d148e14d44a98955195e24545288a991686301a657cdcf1a1230246198bb09a07340c5498a511a1231c2681c9631772373c5f34bff9b9e2e8419e8a9714a223946848bff175530ae2ff890301fe31ec47689631772373c5b08a91151e30ac53449b39366368a722c26b1c892aee6c3825b03d6347a63dcdcf137631ec5b08abb1a062a745d0833d178e2f342718963148e373c6578b35128623fc5588ac5168a24b453f8d0b1c592cd66818a9d195e2cd45788e0f17420cf45e38a4716ca2f145ab8df91cda31744644abb9a062a745d0833d178e2f3427189631772291c6e78bab171a2aec558894317e229a24ddcd9116b22db44dd4b619b9e258c5dc8d931a8a2db459e8e129193272c4644c5d95e222d46148a7718b932be5238acb15822ac26fccdcf17420cf45e38bcd1892342c5b68df8966b340c7078d0912c62ee45d0833d178e291c11d81cd1b9e25544a88b31166a240c70c8caf1a062cd44818e191662383c6848ba1067a2f1c5e684e312c62ee452381cd1b9e2d8452887bf122a31b4659872f158a29a45a2897f125a38847218a7f0be62eac5334caf978a12fc2d28a51122a32bc1438a690e5e31b2496c97f15e239b44e58c249c33258c5dc8dcf00d6032c5344b61948e08ec4aa895116c12cd65988e0f1a122e8419e8bc7148e08ec4aa89510bfe101c5288b611789340e4b18bb91b9e2f5c63d8e0f1a12364c6828ba1067a2f1c5e684e3148e14d44a9895517ce340c7238b3514d223e461a815b11ca2eac70c8b8d125a1d4c4878a7f16ba2cc437b8bd912292d7657889b4925b373c4b18bb917ae364c6828b3514d223e461a88e517562e8419e8bc7179a138c63d8be71c322e34578892d15822b1453f8e0d1cda27444bf8c24925b373c4b18bb917ae364c6828b3514d223e461a8c7b17ce056c52381cd19d9386652381cd157633746864b359b9e31ec4b18bb917ce2f5c6c98d0517420cf45e38bcd09c6291c43181cd1286) (ReplayFast.packedGroup 6 0x1b745528cf9189e2cca663cdcf16862d646c889a118f626dc5618963148e04346638b371b5636bc5ed4cc79686268463d89b715862a1c52382f312a625446638a87168637fc7238dcf186630244d08c7b136e2b0c5d0833d178e291c179895312a232ac5438b431bfe391c4d08c7b136e2b0c523886310be2c546d98b4119f23a0425a4cab978a10c46558b41154a1b7467c4cc7998e2d046ff8e47154a1b7467c4a799a5e034c49f8cc71b66243459b883514f237545e28d45120a2c8253cc9631772373c53c4aa59d0212d2590cdcf16862d646c88a871642378c74085f29bff373c6198c091a122d646c889a118f626dc56189631772364c5d0833d178e291c179886312a625441eb8cc719562cdc598855700e21d745e28d4514a237fc49b8bdb1bc621b40858247199d37fe6d9890d1bfd333e5cc83a5199d2d0e63d8a8717420cf45e38bcd09c6258c6e78b6d16862a9449b893f127a38346978cff15ba36ac37589ad143a163c4c48c0317322da4144828100262f74641851b13b628ec5d987091af92a964d08c7b136e2b0c5238863154a2c544d08c7b136e2b0c52388631b66268463d89b707ae391c5a08b4311a62ec45768ac3150e2e8419e8bc712c62ee45238863021a373c6d48907134231ec4db83d71c8e2d045768bab150e2e8419e8bc7179a138c6e7891303222e3450e86dd15de2c646d58dc095df2d0c57789a118f626dc5618a4710c624641eb8e471682234c5d88d0915da23346ce8a8712c62e8419e8bc70a6a043430a895312aa2f6c5908db918a62a6c59b865317aa2f745e2891505021b2c0198bbf19ae31944738c14920f301c48389a118f626dc1eb8e4716822db44668d9d1586291c30a8af91b5623b44758a1d0dba23545ee8ce9050233fc5cc89ac920f2f6c5908db9120e2a5c5ff8b370ca606dc5e2885f19f212d43c48b9516be133c5f98ba1067a2f1c5e28d09148e304c1238bc119e635bc3268cc8954b34bc0698b151b6533d64b18a47021a2cdc6d58db917b533e65ee8cf9143233d2476cdab16322e8419e8bc7179a138c52385911b9e255c4a98a1d0dba2f741408e011732330c58b8b749687234c57688cd1b3a268463d89b715862a1c4b18bb9148e218c08681cd1b9e2f9c5a189a118f626dc56189631772291c4318dcf01a624fc6d9890d11d92d0e6978b431b9e26844b18bb917ce2bb45d58bb1119a36745a68c7b136e2b0c5658a4710c62a945d58dab1632373c4d0896317722f9c6848c7b136e2b0c5658ba1067a2f1c5238863039a28742c78d03156224944918a1d134231ec4db8ac317420cf45e38bcd09c6291c43185911b9e255c4a9890d1a022d046e04923980e205c6208c4b1b662944598836316822f145ee859d048e1e245f98cce954b319449e84eb1b660f5c72388e7154a1b7449189211a062f3a5a1cbdb164224dc5478db91b5a301c46d890d0ea607f463648ed902e301a67ac3a71ca937067008bdc9a0736ac58c8dcf12c62ee45f38ba1067a2f1c5e684e3148e16444ab8953151e340c6038d01171a38047218dc1173226e472a48d3934231ec4db8ac31596291c54e8ab115222a644698937127e24f46978c6516c2163c50e8a8718f62e8419e8bc7179a138c4b18dcf1c1a31c46848a511b5626b42f98c0317320a241408dc119062f7428d8e55044e33d45848a3980c2365a6d5c209059e3952469cacb134231ec4db8ac3148e2a745588a951522234c4b18bb910c618546e78a6916c2243460a83d718ca146c7234a87950e27244d08c7b136e2b0c4998ba1067a2f1c5e684e312c6291c0868dcf1c1a36e404689cf1a5d2a1e5d0833d178e29fc54389a118f626dc5638d831bbe273c6974a8793922a1a4d1c943152a2ac2486c90d1b6539ee57e80ff197531ee63d89631772361c6e78e7b134634bc6d58a8f17fe2f9c07f8b0715fa28e463d88ed1b562a546ce8b4317420cf45e38bcd09c6373c4728bab171a2ffc4d18d2f1cf6258c523810d180625fc7068721168a387c7368a7e9b572d0c63d8aa711da2e8419e8bc7179a138c4b18bb9148e16446e7895712a629a45bf8bab171a36ac6e78c711a12268c6978e7b18f62e8419e8d8715222a645b08a5115fa03fc5838a3918f62a445b08ba1067a373c4b18bb914d231c46848a9914a203fc5538b43178e2f342718b7f17562e3466e89a31a5e39ec5238863180638bc5a28b411cda3a2c6fc4dab9b3a002c6398cc303221c846fc8e0d15ee36ac6058d56947317c465d8a390c5e347a5a2cb951c8228744e78e55074e33da4d1ce7b168631ec5538a9b17420cf45e38bcd09c6258c5dc8a47021a373c4d18a9115322a545b08a6915fa31c46848a5101fe2c1c5bf8bab171a33745a28c7b13462a445b08ba1067a2a646e78c711a12294407f8dcb1c5d2d165a28e0d1976363c2f8846f178a366c69a8be916be2dec72a84ed07e229ea5bfcdcf1b2227fc5bf4b4598f6268c54a8aa7148e218c5a08e6d1bf224fc6d949a3968631ec4768ba1067a2f1c5e684e312c62ee46e78d9d11ca2eac5c689a3148e043449d8aac9347383457d8dab180617c46ab8a8f17fe2f9c07f8dca9aaf373c63d88ed1b3a23945d58b7d18122d0c5d0833d178e2f342718b8d1cf62a9c4b18bb9148e16444ab895314d2002c63981911bf239b46ab4dab95f6))) (q (ReplayFast.packedGroup 6 0x387e4a88e1e9acb27ec6b24d7193f635c2634c9fb18d134966928a469c1338245234a5194a23422537cb4314dd34764fd8d1c9a7f27ec69f4a0193f62802687c9fb1a1d30866108d08978b2f145d84d3793f634da5f6c9fb17d9364e4fd8d9294eb367453a4c4b9b3a312a485cd2b1215314e4a88c5292332d0c48c4ced9b3a33b26ddc9511b7536e64a88db89b6b2d0c6da4db3968636ca6d8cb431b6136be4a88dae9b5b25446d64da9968636a2527c8e5149d384e7098cc0996b39dc65a4c6d9b3a31b2659cd9d196532a64d18ca8994f268c6534ca593463292650ce191941327673b8c9c993334ac64c4c979346325a5c4ce19171132466958c90991f34ac6474c8b96c2322a4d0c9fb13422f0c37f4d23942a089c691496d95ce365a5d1ce19194225b45d14c338b92233a684cd091761389e6f486a317dd254e5a4895317a13a4e7498a2b1c4d30266a785c7197d389e5f78e27169e2ed25d8cbb113f630246194a9d9a56291c4748a9d11f2319468989391a4a242c55584891afe3722468cd2b128204ec4854c6f98de291a662ccc5148d33be58285c919dd254e5da8a25944a2d3a62dc94318b52eee4fd8bba92af27ec4cc89971a6d2d563568b549b072c0c65e48e585e6291a70cc739148d39de4028a469c8f08ec5234b618d06291a4d1c0b9148d2d0e4318a469c2716445234951821a291a6cec1cd148d34ae30a8a4699a726344c78cd2937727ec4dd49638ab238ca4facc03001a17cc58189f503ea34f25b8c9fb13a62bec3b08b711b3e260c69b85f291c7273c56e84930b3a345c5c9894b8c92321a5a8cc0316a135a649e8d6895332a64471894a945f25044a68a2e9a0f27ec6034e8f93f62b0c49e8e8f121a341a5cfc78b173d2d265138a2b169e2d225f0c2b117c128965128b529b9f0e146fe4c0d943a163c5ee4de9934237a273fce7f181937be4d08dee93c326844f04cb1934232c2730c9a11cc12d4e4d08b5296932d246064d7f934235fa4a4c9a11291353e4d08d4e976b26845da4d33934234ca6f5cdeb181929164d08a449ce701ac73949b79606288c1e48dc493eb13d44e58da291932bac4644e8f958624f46d94acf8a422b3c74749fb93f627d45248ba898f72b744e88d16981b30344d0c9a118f626dc6e789631772291c0e68bd71a5636744a88903162a384c564807118962a3c534815b18d934ae6958b4313462d847238e191ced391e0a98e4692a325445a189631772199c0a986c71c2134ae695895112c62ee44cc899f1c2134ae6e78ba1067a2f1c5e684e312a2319453189631772364c6828d2a9c2725445a18dcf12c62ee46c989a31a8a319404f80f91c25268e4a88b4312c62ee425b821b0af238424a8c95116861fac4818b151b9e258c5dc8bd7134636744728bab16fa30246848ba1067a2f1c5e684e3148e164430a8d8312ae254c4688e0d14f22af43bf81a311aa235c4a08c21180e34bc29482bf1d0a36ac5bc8e5f171a2a9c6614abd91ce1f3c64c48d192a22d0c3f58903162a26844b18bb91b9e2f5c4d18d9d18f626dc523810d0c2a2b1c49c8dad11ae29e24c2c985130607a24d1c9a3154e291c4688e57157923466e788d1170a2cac6a44abd9686373c4d0896317420cf45e38bcd09c631ec4db89a3158e38344e88abd11c6254457a8a470c2a2f1472a8de30be6300c533800d17562e346388d2f12822d644818b151a5931c65a18d831d0a23224d1c95117420cf45e38bcd09c6258c6e789a318e234244998d2f16fe33a449c8e0d01be07fc50e8c21181e2f125bfcdcf12c62ee44d18a6916fe24444848a470c2a3242499c9a3128233a25bfc9a316fe2eac6e78963177229a45a1895115ea2e8419e8bc7179a138c52386151b0633a44998941127234bc7068e851b5623b46128903171a1a5c3e789171921268e54e89a3148d33a64718b151b9e258c5dc8a6918e23424523861512162ca45bf8bab1686254457a8ba1067a2f1c5e684e31b0633a41f9891702762e3c6108d2f0a523a1450e88fa92a3268463d89b712c62ee452381cd0c2a373c5b08ac912a22a744718a911562249c4a18a69090a2bb24a8c9a118f626dc5b08ac912c62ee46e78bd716862e8419e8bc7179a138c52382f30b22255c4a989511b3a23945d58b7d1812283c6ef8e0d13a223841708cc318e62c5c58e8e81188e32b45ba48e196c22d0c6e789a112c62e8419e8bc7179a138c5dc8bd71b3a377c70689d1141e23945d58b7d181231ec4db8ac9148e0bcc4a98951171a2e3c1008e811c86311c656cb37178a0d8c6564e819686373c4b18ba1067a2f1c5e684e316c2377c70689d1141e2c3c2f98b691d0238fc5b688e09bbf283c4d08dcf11ca2eac5be8c0918f626dc5648b4317420cf45e38bcd09c6291c0868d831bbe24e45418d2f19ea2ab45e289d91d0a28740858b8f1545283e6e788e51756268463d89b715922d0c5d0833d178e2f342718963148e16444ab895315d62bcc5c68bdb0e42283a5acc7eb168539de4d08c7b136e291c0e68e7695db33a44888cec9687373c5d0833d178e2d0c6858a7f17562bb253cc7cf192139560a1801d1ca92d0e4d08c7b136e373c4b18bb91b262e8419e8bc7148e0bcc431895312a22b0c5a18c33181229e46e78b4316b236444d08a8712be256c4b18dff1c8e331c49b8bdb1b56) (q (ReplayFast.packedGroup 6 0x2d346038c34971b2e345d54b8f971e2eaa4cacbc713762f342718c1f17b52fde6b28bf7132a27846e14995978e2bdc4e58bcd09c626cc46f899494372fbc6988c2e9b2f2f1c5d58bcd09c62e34686854d1b2d237e46f8b37197a2ea47498a1b149132f656e8af7139626cc4ee8b05144234e465e48df978e2cdc5e684e311be2d2c5b88a47178e361c5e28e071cfa2f1c56e8af7139626cc4ee8b03197a34e450f8d3f18d6086c6018da10be235145d84e7d9b862ed473e8b5296972f1c5d088df166e272c57b8c2515ba2f3427189b317762774632894111ce2d2c6d08e7b14a2307c6948bb911a2341a5d8cbb117ad32f62f98c6b1979381e57b8e07001a17a445a8c0314ee26b462a8da116622d945eb4b7195ee272c4ee8b71131234ac70348df91be054c48148df978e272c57b8bcd09c626cc4818c1f17721fac46f4bf797ee35944f08dc297ef35945e389cb179a138c57b89b317ee26524fbcdfd1b0227dc5e84a27944e28ac73f4bf797862fdc4d187df113629245d449a3978e301c5a6898915ba272c57b89b313ba34ac703821b02a62c545b88bc51b422d9461a89a31b1627bc5828a211a7232f25fbcbf70fbe226c5248ba897ef2f1c6038b4d17422fdc5e28bc3179a138c4e58af713662eec6328add1ca2277461281ff198a30d46488bc717422f140ff88e715ba300c5ca8d7518d6367c56a8e7b14a21fe464b88d90f4a323c6108d871282278c6174c918be22c5464888d91952325c59887f914d935165d08b31019e29b26d0cbc7179a138c6d08d4496e3262456e8af7139616746cf8b71131a27d2695cadd001a17a46958c0315b631ac5004a6d99762c1c5284cc597422a645b28cc514a239ec5364d2b944234aa73dcb0715b239ec69e846e97ef272c57b89b317ee32e45e38bcd09c62eec63288e713961d846018c6b162a2a8c570813b1282326265cc0e3001a381c65c89b71b0e347a551cc3315452fde3b08add15ee27746f1857d10da17cc6018bf717f21bec66587eb1a76284c5118a0314462884509886d02f226044cc83e31a7e35040a18a0d1422378c1788bb718ce10dc65b4a038be6378c0a187611bfa2f8c5a98b8b1489368660f8bb89a632ed45158d31169d271e5838e7a98ab32ec62a8b03160a35042518a009d2f35944f08dc295c32e545008ba9142a284c67b8e929acb29146e14cb19b8632c448148ef8b9223ba603cbc7180d2d365a68bc7978e2e865d0833c95472c1465ec5e915ee23247038cbc93b328744ec86dd1545356e6ad8d5d15e216f45218c671ac923e61e68b3c97db326459ec35f14d1365e2428a6895031e64199848315012d2e3d885bb1b3937865a08a6b1c4d364e0c88db4936738fc2f489b291ef23dc6c98d051bc134e64ab8d3b169634e26f0ce110276239c64c890b1bc13a7e6f18d4491e7205c5344be791e62f9a50cce7317cd37165848dc49ae735cc57d8b0513aa28647218d9f1d3e04b46cb4d7395f62c144ea8a19197627ac6f885f109f235ca477cb05144214f420389ea9bc3153453448f1803a2bec46785f31b3e16747084b7d96fa2eaa603cc07179a138a603c8f7183e2ee247bc8f711e2301a5a6cb4d13f637826a1ca93196523ce7398c069473294c51c49c39432294c03089c31d053a7e25a8e9f19792f5e6c98d0517ae23cc61a8e73180e032c5d24d459b2637d46a28d4311de2cf45f648f391e623e46034ca799520efc6534b558b7a2b9457885af15c22d524e7c9cf0be62e645b48e970502271a505cd9f141636826ebc4071bad28165028a0291bb2f342718c1f1772364a5e1cbc317420cf25e1cd051b262ee460f84e3178e2f326a5c9cb15e61f4c62349fd977631924c0c983130227f2665ccd31a1d2fe64368de317f2332a667cccf1b3d27d64ee89f51a952eae5d589ba9c8f21dc6588bee99b710bc1b28d40933b140c64e4d25952a34924e3cd2319ed2b7e56f8a21138d308e5d48d8713de30ba637ce271b0231bc7494c799d262fbc6c08a4517162d4a50dcc6b143617cc5cc828118f132f6382846f197632f43508c2297c32f846cb499f8b86254a708ce11133e267466d4e119c2226644cb8cda9b3b239c64c4c7f960e17fc63f4d2b960a2e1a70cc4e3148f307c5dc4b43825201cc6a04dbd96022b7457d8b031a79316e5658c4918b5333632b8ccc91bf2f9c708894111ce04ec4688c990a9a301a5bac20916e931be0c3870d12a52ec66378bb092a3254446f8dbc9ad32d0c6b44a999532291a517ce19145d3a3e5a18e8e921b2d0c4864be596862f92567cacf148d24d649a8a469ce739cc5234c4392a2310a55ecd2b157926564fd899494c727ec5314a7d93f629f262fc9fb18bd38064fd8e0097af27ec5eb4c519b3a3142534c9fb14d1301e4fd8c0697cf27ec5f34ad195a2291a538c95114e134a66948a469873391c61c4aad92a22ab2542c9fb17862a12728c9fb1ca130565a18d2b1829268e6ce89a311b931de5a18c769a9b27ec6a648f593f623d24d5c951135534366ce8d0c970727ec5c14a73968629ca4bacd9d12e92a0e4a88a829caf395c5234cdf99be291a5b2cb65148d38ee6ce8e3a9c7f27ec71f4b9b96862e6a735cd2b1cd52e2e5c58a46988331045234e3193f638c25d2cd9d174928a65148a46947b28f45234e9d9d3a291a748ce91148d) (ReplayFast.packedGroup 6 0x2ade4e98afb179a2df46248e350be62e641788c3b176e2d046fe893f130a36843758b1516d2004c28d8c0305121bec2718c1f17722b745c68ab71a1a36d45d08b1d160e03fc56c8d3d19a636f44df8d371306276c0378a3b193d36c65e68e9716fa31244ca89b11682319452d893d179a138c60f8bb911f2242c6d98db1178a2acc55b8b1d171a27241008c470be62c4c178498595f62f342718c1f17722d0456088f31b6a2c744c28ac1179a138c60f8bb911e636d410087d3171a34340c8849b174229a474e8b491a9a26e469f4985930a34dc4c68a431b7a2e340c8849b14d23a745a48b53138d37f61788bb7187617cc5e684e313a62c546d98db1156e2c745c6820115c9256656088f31b6538d65e684e3183e2ee471a807b0ec21f7c5e2895916822b044798bd71b6637f449f8def17dd25666d08a5d04022e3455b8959127e29ca4acc07b168225644868db317de3a4c53481e31bde3602589cc3b176e2b9652189851a6d29ce5f78d31185d25664a68b370ec232843208bc4938f2fbc317869f1a8126c64ca89b11aca2f3474b8b7d1892370c69889c7166e1d843ef8189178a30bc5da893f129a19046508ba312b1271e5e18bcd09c6370c60f8bb91a62274c74b8b7d1892271c5e684e31a622bec49f8a7315ca2e3455b8b1514dd271e71a85f318062e645728e3f0be20a045c68c0d156e3a4c4e38c030be22e642f98bc3179a138c60f8bb91a622bec4e98b0f162626dc5e684e3183e2ee457d8b051442301c4dc8cbb17c22f145d08b3116a62a4c61c49b79a7e26dc5b28bd7186a36041708c7f1c762e824dbcbc51806038c4db8cea938f36844e3851b174236046f48b151a192cee4e98b930c922cea686cab71882364e6c98a689c6b2f342718c1f17722bec4e989ad1c6a367c7218da1162e16745c68ac111e62f145b28c3505c234345508a8f1bae384a572cc030be20bc461d85f315f62b946c14a6f927e2ed453789591b6529ce5e684e3183e2ee44e989ad1b3e390c6d0859d171a2f145b28c3511e629cc68681911bd523ce3a988f29bd72a3c5344959830e28926ebc19114d126de60185f10be626dc6eb8d4093632f3474b8b7d18922654632893d136229145138959166e379c5f7894d027628bc5d18dea92b32f3427189b1183e2ee45228e9716fa3124632893d132a296c4858bc512b229f45e68e9716fa312463284e3183e2ee452d893d11a22fb253ecbef14d60a0453e8b83193126c66328bcd1d2e2df4624899509c6296c4d88c1f1772242c5e28761179a265474b8b7d18922f342718c1f1772374c594813b0f9e037c0c08c21119e2ea44ea8e93171a28746078e90936326546328bcd1d2e2df462489b1166e1f7c0c48be317de2bdc51749b19786296c5e68e9716fa312427189b1179a138c7088c1f177138465e1899514b62f3474b8b7d189238444ac8dd293632f144d88c1f177126c64ca8bcd09c6384449e81ff136207fc49e8d9d11a22cf24d8cbef136228744e48b1b1c8638044e784ed17b926c65c68d69136229a2485c93d03fe242c0ff893d1361242e4858a6895cb272457d8add1c8617cc60185f115c9233e57d89ef119e23bc2f98d811ae63a4a632cbc3179a138c6328bbb14c6380a4d8c35f193125664ca8bcd09c604ec06f818117de308450e8a6b181e3804748cda11ad213ac7488a689ba724f45e684e31ba624f472185f31c7e2e0c64c4dd3971a35a4534835f193127565da8afb1752362c749840713aa374c5a98959169e03845cb89b094b72f0c5e684e311ce296c4fe4d839a7e1ab45aa8d8295cb38fc5828a2115ca34e45808d4095ef1c3457b4d839b0635026f5c1871bd52bde0c38b4893d728845828afd0afa17244f54e979d2e35924f5c53d13d53a5e74b8af7153a2bdc5fb8c4317862cdc5e684e304363684562891b1546307c5dc8ccd127625344d58b17190212fc2038ba11b1629d45f34c8199022ab461a88e915222d344a18a69162a25d254ec21b179a138c60f8bb9178a36845eb81531205353e59884bf19662a4c5d04af797ee2f342718af7139626cc5dd8c651272353c5fb8bc3179a138c57b89cb13662eec6218bcd09c631945928cbf1b4215f459b8aa317522a7455c8aa717192a765e684e3183e2ee463288e71272246c6d68b1719022ab461a8a9d14d2250c6928a9504aa2d326a7cbc511ce07fc58a8c98997f24e45e684e3183e2ee447b8cbf1a9e171a553cc810b7a2922621cc43178a2f0c5538c3d158a2d9461a8951194e206c0a98902987b086c6d04c43954e086c6d08ac5188633366c38ccd0a1a17244d04ccd9b0e2bdc5518ba913423a4c6668a1d187a1e245ca81531a3e29dc6c58b0b1a8a2e8458a8d42954727bc5514aa797862f342718af7139626cc5dd8c65127236bc5538dbb1cae2f342718af7139626cc5dd8c65127236bc5628da1157236ec58b89dd0afa2e3c6408da3140a14345248ba89caf2f144738e5703fe30d446b8c8e9903272c57b8b8f171a368c00685e9116a35dc6408a771486315469b898318592f5e5b2881b17ad301e60388f091bb2f1c46e4e11980e38424bdcbc712f52d365a68bce9b932d346e44d0b978e27ec6854bab978e29fc5d549bb98ee26ea5d0cba114a131d66038c74979b2f1c5e64bdb97b626ea610cba118412f165e38bc4986b)))) (q (q (ReplayFast.packedGroup 6 0x252a6d9ce8f13a635946d98b4101a60f5c00c814117de27dc5a489691676367c5cf8bc49b673a3c58f8bcd09c6307c5dc8db317de2f444fb8de70be60bc46018b691c7e1bec071801311ea339c61084a119d62be437589db130631a46698b31196a3274126884514d1379e6b28bd113ee3a3c6d98bef1586361c5e684e3183e2ee44e98b3b171a364c6d086eb1bce2d1a5cfcbcd09c6307c5c68bb9173e35945e188f315920d8c61a82e118d9364e4798e731b252f467478db317de274c5e88b990502313c6c38b9912d21eec6904bd19b0e3a3c6d98bef179a138c60f8bb916762e345e889d3059e26b46d088f31a1a2e844e18e41103a1eec68f4bd197a22ea26d9cd65158624fc58a8db291f300640a08a249d1f359452d8c6513923a3c5a080d307ae00640a08b49144a2fbc4fb896916762f342718c1f171a2ee46b48a6911f2242c6208bc51742124c53589c3048e12d43c48a811a7d2c3e7308968973f2e7c6d049c3859e270a5cfcb0f173d2cee6f38e429b3f28744c489d315ba16742498a6b1b3e2cec1408ae31acd25a636e8a1d0be62e6414089691d0633f45038d3e9d1f35945e684e31d1e307c5dc4a25944a2ed25a8c995179a2df46248b51168228bc5e684e3183e2ee457989dd13962b7469189890b3a28245d48d5513962bcc5e684e3183e2ee46918a091752167456e8cdf082226245a089dd139635942f98b6915b6004c66d8c871b162c5410d80850a0628646d08c2114d201c41268cb499bf352c5244d559d263a142498d9f0be62b6c5e84a2f978a28bc6328d5519be086c6d04d55999e35525a8cbcd09c6307c5dc8b7d18922d445e289a9043636845eb8153120526a65e68b7d18922d445e28d6518ca26a45e68b7d18922d445e284e3183e2ee44f789f1136631940ff8d65129a250441a8ba31942170c4a449b393660b3c61749b395ba2bcc4d989cb1b3e30944f88c65178a2bcc4ee89cb15ba2f0c5498e3313e227bc0ff8d6517862e547208ba107aa1fe454c8ca5186a30bc3d289f3184138ce0068e330ec6347c5848d1913222a7a549ca211b422b545498a1f107526a65d489a903fe25344a088351746267c65049a99d2626a41048a4893532ea47498a1d139626a42f98b990502301467b8a151a7d26a65d48e9315e6272c5ba8a48945f2d046b28a2f1aaa35945a08a2f199d35565d48e931d0a370a667c9f113de30bc642ce851b8528be41a8a2e94131674208898913de007429e8a09190a333c1788b690e22355400989a91645348e4e58c651a4631944e58d65167e27c400e8e47003a31944e58d65128223dc74f8cb10be6370c5c58d6d16a5391e7238a051b02378c2f98b431ada31e2691cba91a4631945a08af313ba272c56e8d65167e250451788f7166e368474f8cb110da12dc2f98c031732370c5c586fb16a628d45194d239c8e3a4c6c58a1d0926042c0948de317322da41408d231905378e3e78d651bc63a7c0388a2917cd26ce4f889cb136627746a04b5195e62b745a884110b3a34e45d489a51a9629225a8cb5113962bcc4d98bc3179a138c60f8bb913ba2b746328d6318ca250409d8a5b162a32626b1cd6316a2272c57989b313ba2f0c4f88a21003a14f469c886d1b422a4c5d08a531c8228e45c38d9501c638cc5188dc50be60f2464a4d6397523a4c50e849314d60a0425a8b991ac62d7c69d8d4b1bc63a7c64a8d371a7e2a4c4c98adb17420ca4438833314a926964c489dd139617cc6018b9916d22b6c00680131b4638cc6438d210fae2692549ca93147a365c61a4d3993962bcc4d989dd15ba27c400e8d9f1a8335042f94a09803a282250fca3917413506601800d1c66350450f8b091a71337e6b28b1519bd28ce69d8d391a6e28cc669878f194528164f78a4896eb1f4c5ba4ac995222b22612c9dd15e627444648a0518492d46464820116a20032642c53d003a10442ce8c8495932b241b18cb29acb35945e684e31d2e29345a089b1157e24dc60f8bb9121a26ec53481e3120637bc6e14e979d2e2eaa526cd651786293465f8bcd13623a5c5be8c4918b62bf459b8e1f162a27ac5e684e3173626ec5d48953091e146c6c54e1f978a0e0458a8e1e95fb2f344d88e9716fa312449b8abf1b5d387e70f8d87139a2bf45e684e3183e2ee449b8abf12362e6c4dd8da91b922c7447488eb0a9e11743ab8c3514d2314c55688d7123232945c68c8b166230842db8b2517de30346f885290502356c4d04b259bd2146c4814cbf979a138c60f8bb913623a5c5be8c49126e246c62d8c6514b623e45cd8dc99afe25244a7c94f1b9129365e18bcd09c6307c5dc89b11d2e2df46248937157e316c6d088f31b52293470f8b1d197e27346b28b37164a2c5c5e684e316ca30d455688db171a38ec6368af117422cc45834b25978a2c5c59b8bcd09c6246c5928d4f181233b265fc9b1179a3a5c5be8c491b4229346328a5b121632fa676cc35155a236c5c68ced15e22a4c5d08b07960e32ec2f8800708de35dc6ae8ae4981323a46bf8c09129a37224a4c9491c7a34ca4d8cbc31d2e26c44ca8db11aca2f344e98add16fa31245a08afb131238d42f982f118062e645b48c3b176e1bec14480131bfa24fc4c28da10dd6146c55b820115ca28fc64f898f1322334c3cd8ce4993f34dc4c18c8713b61ecc64f8b011a75) (q (ReplayFast.packedGroup 5 0x31bc5b64acb95962db65638b6d013e2b1c5b68b150cce2bcc46e8d0495e726644cb88cb15e6290449c8abd12052bce4ca8b6d158e2bcc4ab85f3139238c46a58ad5141538c64cb8999158e255c2f98e31001a35c46878c5f1316285c68e8da5142e347452489c915e633bc623801d144e0df44dc8bc91b462e846c08b151682333c202875d133936965e28da5158e2bcc718800d12c6226c68f84f5197936965138da5199e2d043208835171232c45f14da5958e272457989570be638c40068da315aa0df46d24cb19962155c5c58a4f12e2289256acac712ae20ec04f857915a92db65638d0b16d9289e5138a4517c5262e5638aff1316274456f8c7b1426347247fc8ff158d265e4cb8ac695ff2bfc563499993322b1e5638bcd09c62d446b28dc311f22c544dd4ac79aca2d445638bc3179a27bc5be8c49152230d44a8821b18ca2a444eb8da092a32f143298951194e0d8c2ab8da10fd6240a4ebcbc3179a138c60f8bb9186a275c6b28c851b0e303414081531852240c4648be700e22e3400580cb18d92a465a88d65179a138c60f821b177236840a98a91120639cc6288a6898cb35945a88ac718ca36e449d8c2298cb2d446b2808d184527be6b28b51158e2f0c5e684e313de2df46328c491272296c6e18e85123630d46dc8b37155a36b45c68b8f11ae2bac4ec8c8f0f9e240a48dce8516a224e46b28ac712362a0c7048daf1afe2f145d08b3716162d4c566894e9b0f361c32b87171341308e7498c2293df27bc5a88d6514e2286a4f7cb511aca27bc5d48a711d252d466b28b5115862c7c59f8bdb1d1e274c6d988f917ca2d1c2f982f118062e645b48e3f0df6038c144801319ce34c45874ce799ce33ac6108af90dd6276c58a89831b6a31a46698b31196a1bac57c82811c7e28742c789d315ba29ac5108a85176628ca65acbc50326240c5c58cb512e62892675cb471806038c2f98e3f163e33aa5edcbcd09c6307c5ed4b479aca36cc47c8be51a623a3c4e98b471aca36cc47c8be517862f342718c1f17723a3c56188f316ea39846cf8bc515920d8c61a8ba51bd6312a5bacd651b6623e45f28bcd09c6307c5dc8e8f15862dd45e684e3183e2ee424989891c86362c6c98b8c96eb2f145eb8902968f368457c86eb168e2dd416789a097cb3a3c5f28dfd127e3a4c5d489ef143537f65e684e3183e2ee44ac8dfd15f236825f2cdb31d1e2f9449f8e93175227bc50d4be5979a138c60f8bb91aca2b0c5f2890d12b229a46d08acf14ba2894100849b1719288651089d3003a282429e896c931328844c489d315ba1674208801d141214f45c98ae315ce30446cc8d1702f2) (ReplayFast.packedGroup 3 0x2d0447c8c0d031229126dacdb507ba2d3c1138c83059e082468e4e9398de3a4c6da83dd144a259c5688c7917422ea444d89b8932f26644cb8ac715962db457f8957116e23746d08e19096a17cc6b88987179a138c60f8bb913ee2f5c5e284111bc2256448f8925125224fc49a88e317dd38661cc8ac691ff23fc70c48dd85062b1a57cc995133223fc5b68bcd09c62be446588dd12f6307c6fa893d17722b045348e6b0eae305257cc999132e23fc5b68ac7179a138c57c89c912ae17cc46588dd183e34145dc8a4114d224f46b48b8d0402311c5e281ff1cd538665e68e1914d125ee4cb897b18ea138c7288d0498df))) (q (ReplayFast.packedGroup 2 0x232e4bd88ca91f323e45b64c0d92ae3032486cb6d157e24dc4864af995f224dc55f8db8958f0e64563495792ae12d2465c9991195255e4ab8ac6926f2be449b8b6c957f2be455f8b6c95f32be44ca8ac716da23746d08ac112ae12d462f88ff0ea638644cb8a6f1d262db46988bb5139a28742c78db516da) (q (ReplayFast.packedGroup 1 0x23e647c8a4518de2b1c4654c6f98de373c6064af99196273447f890d16822be459b8c0d13ee389c5b649f7958e27da465c8ff1196239c5b68abf1829) (ReplayFast.packedGroup 0 0x11fe24345a088cb139a2be447c8de916d9))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000000002000040080020000004000000450000020040400400400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000000002000040080020000004000000450000020040400400400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro d mem z inj adj ends l holes seen dbl _s _n orient j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14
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
    exact Bool.eq_false_iff.mpr (fun a => (j8.mp) (eq.mp a))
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
    exact eq.mpr (j9.mpr trivial)
  have b50 : plus l z d 50 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 50 = true ↔ _s 49 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 49 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j13.mp) (eq.mp a))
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
  have b67 : plus l z d 67 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 67 = true ↔ _s 2 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j14.mp) (eq.mp a))
  have b80 : plus l z d 80 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ _s 15 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j12.mpr trivial)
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
  have b102 : plus l z d 102 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 102 = true ↔ _s 37 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j10.mpr trivial)
  have b121 : plus l z d 121 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 121 = true ↔ _s 56 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j11.mp) (eq.mp a))
  exact peel_all [8,34,46,58,66,77,100,102,106,134,161,175,186,205,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b23,b29,b33,b38,b50,b51,b53,b67,b80,b87,b93,b102,b121]) rfl
