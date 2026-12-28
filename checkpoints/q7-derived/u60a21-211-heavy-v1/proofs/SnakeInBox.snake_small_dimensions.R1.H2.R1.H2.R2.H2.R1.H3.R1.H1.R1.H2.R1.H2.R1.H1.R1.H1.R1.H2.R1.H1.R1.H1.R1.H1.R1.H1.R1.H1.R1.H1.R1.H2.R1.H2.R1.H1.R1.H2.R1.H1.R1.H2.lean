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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 53331750395921)) (leaf 4260193)) (.fork (leaf 92918464454791) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 42817151055) (leaf 56924943)) (leaf 136903762026697)) (.fork (leaf 583) (leaf 455858856691)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 123705863938201)) (leaf 891386950410734484999266664488)) (.fork (leaf 136905775308983) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 117110136316053)) (.fork (leaf 4522421) (leaf 119311441764563))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 125908377215173)) (leaf 130304007577645)) (.fork (leaf 140203907735727) (leaf 1228113899115955198964373520496))) (.fork (.fork (leaf 119311441764505) (leaf 4243739)) (.fork (leaf 871577492225609516479488393248) (leaf 2698708711537573147103288501221146424141955106)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 141303419248833)) (leaf 123709890928845)) (.fork (leaf 437334549187) (leaf 4473299))) (.fork (.fork (leaf 31339772813353) (leaf 4555265)) (.fork (leaf 57645927) (leaf 4489713))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 20, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (leavePort h 48 (sub (by decide)) [50, 51, 53, 57, 33, 17, 114, 115, 117, 121, 97, 81] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 4563499)) (leaf 35737953542169)) (.fork (leaf 44535388905489) (leaf 1030033819615609698666218192928))) (.fork (.fork (leaf 136905775456473) (leaf 4506085)) (.fork (leaf 95111849844781) (leaf 127008962797667)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 137997098901595)) (leaf 1109271653573455062324326301760)) (.fork (leaf 136904298930329) (leaf 123708011454621))) (.fork (.fork (leaf 57056031) (leaf 62129722466349)) (.fork (leaf 99517413531813) (leaf 136904835670185))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 106115557138605)) (leaf 469282267927)) (.fork (leaf 50601672770) (leaf 55417431))) (.fork (.fork (leaf 4407775) (leaf 136905641074869)) (.fork (leaf 1267728283084202655529647472768) (leaf 1030033819615609698665949691936)))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 70926889590881)) (leaf 140204444672231)) (.fork (leaf 58399683) (leaf 141304358969585))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 42414448713)) (.fork (leaf 1247920940039705215139034103928) (leaf 42334217674757))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 649)) (leaf 4440573)) (.fork (leaf 4210971) (leaf 136904835899593))) (.fork (.fork (leaf 67626072629275) (leaf 54680061)) (.fork (leaf 935920755438411884356153589818) (leaf 123709622395033)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 29139004465157)) (leaf 134705544077493)) (.fork (leaf 641) (leaf 55810695))) (.fork (.fork (leaf 49796268086) (leaf 18143888220177)) (.fork (leaf 35737416605737) (leaf 109411541508227))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 35736342732825)) (leaf 135802505322675)) (.fork (leaf 1247920940039705221736103870584) (leaf 792339658304644129070137147424))) (.fork (.fork (leaf 100616656707719) (leaf 476799378221)) (.fork (leaf 100615985488007) (leaf 891386950410734484999266664520)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 1105924)) (leaf 85218258313243)) (.fork (leaf 4260169) (leaf 123709890863261))) (.fork (.fork (leaf 123709622493337) (leaf 114909770817679)) (.fork (leaf 46732801122309) (leaf 123709085556937))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(monoC true 11 4 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 123] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 1247920940039705221737177874552)) (leaf 120407194820635)) (.fork (leaf 647) (leaf 4456897))) (.fork (.fork (leaf 42145980485) (leaf 121510062301261)) (.fork (leaf 48934106505241) (leaf 67627683438643)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 110512261243017)) (leaf 95115071070253)) (.fork (leaf 4358441) (leaf 47782756376))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 4211015)) (.fork (leaf 136905372803303) (leaf 1257824460501553204927940493436))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 4555261)) (leaf 140200686117039)) (.fork (leaf 4374789) (leaf 141304224751857))) (.fork (.fork (leaf 140203773452463) (leaf 55024167)) (.fork (leaf 792339658304644129070137081888) (leaf 466060649233)))) (.fork (.fork (.fork (.fork (leaf 4522401) (leaf 4309327)) (leaf 1084509830362490931463398277174)) (.fork (leaf 136901614297269) (leaf 136905775440055))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 138004481728683)) (.fork (leaf 139103322218701) (leaf 62126769446957))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 70927023808609)) (leaf 443509318355)) (.fork (leaf 1064685864255900868649226977326) (leaf 140204578693311))) (.fork (.fork (.fork (leaf 4506097) (leaf 140204577906811)) (leaf 87421577486363)) (.fork (leaf 56908557) (leaf 1138976170883411369896697168012)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 18144022454287)) (leaf 101717107974313)) (.fork (leaf 135804653084887) (leaf 4260121))) (.fork (.fork (leaf 95111044505613) (leaf 5021748)) (.fork (leaf 114912724033613) (leaf 4588003))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 5021876)) (leaf 51944013910)) (.fork (leaf 48051224604) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 673482905652448230117843501064) (leaf 54335955)) (.fork (leaf 1059748007188411278803332268172) (leaf 478275953455)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 132507057823917)) (leaf 112707257376845)) (.fork (leaf 4227417) (leaf 128108474425541))) (.fork (.fork (leaf 88521357598865) (leaf 56711925)) (.fork (leaf 4587977) (leaf 4243741))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 123] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119307817394327) (leaf 56875785)) (leaf 106114751766673)) (.fork (leaf 4276505) (leaf 134702322065461))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 767577834835439091427274276886)) (.fork (leaf 593) (leaf 1158785629216065251710269030484)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 1158785629363652716749034913876)) (leaf 4456953)) (.fork (leaf 29138736029701) (leaf 38521659407))) (.fork (.fork (leaf 70926889525313) (leaf 475322802985)) (.fork (leaf 4227353) (leaf 1143928535577249675704961974350))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 140204310323383)) (leaf 66527500640329)) (.fork (leaf 53332689936415) (leaf 53328528777233))) (.fork (.fork (leaf 123708011454609) (leaf 52228882915351)) (.fork (leaf 132507057627309) (leaf 78624276406403)))) (.fork (.fork (.fork (.fork (leaf 673) (leaf 106115288703129)) (leaf 4440493)) (.fork (leaf 85214097530891) (leaf 460154348287))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 4555183)) (.fork (leaf 70926889607285) (leaf 130306155323469))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 108] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 123708011454617)) (leaf 4407783)) (.fork (leaf 106115691372719) (leaf 44025258081))) (.fork (.fork (leaf 4563499) (leaf 97318390243373)) (.fork (leaf 130) (leaf 29139004497941)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 125909316690019)) (leaf 131407143362735)) (.fork (leaf 88521223381137) (leaf 440556167885))) (.fork (.fork (leaf 40132468775) (leaf 1064700371882245078263190896686)) (.fork (leaf 96217938911367) (leaf 66526963769429))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 141304358904033)) (leaf 53330676293649)) (.fork (leaf 140204578660475) (leaf 95119232573485))) (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 136904835915977)) (.fork (leaf 68727329169461) (leaf 101717107974297)))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 127005338427527)) (leaf 871577492225609516479488393296)) (.fork (leaf 132505178595533) (leaf 112706183602245))) (.fork (.fork (leaf 120407060602907) (leaf 1158778375661147563935220793428)) (.fork (leaf 4210987) (leaf 4358445))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 97318390292525)) (leaf 4260161)) (.fork (leaf 575) (leaf 4522489))) (.fork (.fork (leaf 57285435) (leaf 851768033450220264447797690392)) (.fork (leaf 85214231748619) (leaf 136904298930391)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 1228113899115955198962762645616)) (leaf 4555235)) (.fork (leaf 4588027) (leaf 1247918824308831417896466317432))) (.fork (.fork (leaf 846815668756404478286534066198) (leaf 66524279119913)) (.fork (leaf 1183547452611514839355532492894) (leaf 55630449))))) (.fork (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 643)) (leaf 58383297)) (.fork (leaf 56187573) (leaf 56335047))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 172)) (.fork (leaf 940910596906454227163330347068) (leaf 1049828770395719859609753681960)))) (.fork (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 585)) (leaf 106113677910169)) (.fork (leaf 4211023) (leaf 4465183))) (.fork (.fork (leaf 47834058006599) (leaf 140200551833775)) (.fork (leaf 57088803) (leaf 673482905652448238364382052364))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 25 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(monoC true 19 8 (by decide)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 58219437)) (leaf 69823350956063)) (.fork (leaf 105014032031895) (leaf 478410187567))) (.fork (.fork (.fork (leaf 88520954880137) (leaf 4407779)) (leaf 1129071441495734758279361364040)) (.fork (leaf 83022322917507) (leaf 42951385169)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 53332555702301)) (leaf 55958169)) (.fork (leaf 4235779) (leaf 476665144109))) (.fork (.fork (leaf 4571561) (leaf 4424117)) (.fork (leaf 139103053652125) (leaf 688339999733990172990103502854))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 23641312026627)) (leaf 1158785629363639204299945443412)) (.fork (leaf 464852542219) (leaf 97318524526737))) (.fork (.fork (leaf 4456857) (leaf 673482905652448238364382052360)) (.fork (leaf 141302345244833) (leaf 4456951)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 89619258433539)) (leaf 18144022437905)) (.fork (leaf 1228113899115946189564484649072) (leaf 124808731320451))) (.fork (.fork (leaf 921101138278652443468940214356) (leaf 18144022454295)) (.fork (leaf 99509627953173) (leaf 97318390276241))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 112706183602251)) (leaf 4530727)) (.fork (leaf 58203051) (leaf 134702322573365))) (.fork (.fork (leaf 4489723) (leaf 24740957888517)) (.fork (leaf 4473315) (leaf 137997233135739)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 58384705)) (leaf 129207851311203)) (.fork (leaf 4456905) (leaf 4440499))) (.fork (.fork (leaf 66526426882073) (leaf 681)) (.fork (leaf 4301323) (leaf 45099130993))))) (.fork (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 46173003905)) (leaf 141304224555201)) (.fork (leaf 14844279480323) (leaf 84122371432583))) (.fork (.fork (leaf 53926305) (leaf 472369652513)) (.fork (leaf 123709622493385) (leaf 39058595863)))) (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 136904835899561)) (leaf 473980461859)) (.fork (leaf 140204578824383) (leaf 70926084087873))) (.fork (.fork (leaf 4489697) (leaf 130305886822477)) (.fork (leaf 95111849811981) (leaf 92919001325703))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292957) (leaf 827006209981051255601953849414)) (leaf 693292364427837485998026178568)) (.fork (leaf 461496689413) (leaf 106115288703145))) (.fork (.fork (leaf 4292893) (leaf 4301323)) (.fork (leaf 4424105) (leaf 906244044492249402425136169006)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 4309347)) (leaf 4596271)) (.fork (leaf 128106594902153) (leaf 43354087511))) (.fork (.fork (leaf 4538769) (leaf 88521357615255)) (.fork (leaf 139100905971885) (leaf 57072417))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 1064700371882249584611597336622)) (leaf 4210999)) (.fork (leaf 58384725) (leaf 136905775554793))) (.fork (.fork (leaf 140204578889951) (leaf 70927023808625)) (.fork (leaf 635) (leaf 55974555)))) (.fork (.fork (.fork (.fork (leaf 34638307680295) (leaf 732911281978543932467369508872)) (leaf 56138415)) (.fork (leaf 4538777) (leaf 53328528793617))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 58384695)) (.fork (leaf 129208120270947) (leaf 103915728511021))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 63, 23, 119] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 58384737)) (leaf 4407743)) (.fork (leaf 106113677861009) (leaf 4424081))) (.fork (.fork (leaf 53330676293657) (leaf 57269049)) (.fork (leaf 1163737994057491022556762914902) (leaf 4489647)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 66528305913909)) (leaf 4325755)) (.fork (leaf 137997098901619) (leaf 132506252353681))) (.fork (.fork (leaf 35738356211743) (leaf 55777923)) (.fork (leaf 668530540958600925356459376646) (leaf 53286355050))))) (.fork (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 693292363247137775041065943048)) (leaf 114912858317001)) (.fork (leaf 141304358969569) (leaf 120406925860891))) (.fork (.fork (leaf 48453926946) (leaf 1247920940039705221737177612408)) (.fork (leaf 72019286728707) (leaf 451026428647)))) (.fork (.fork (.fork (.fork (leaf 4538837) (leaf 473711993635)) (leaf 53582199)) (.fork (leaf 112711552868493) (leaf 4571565))) (.fork (.fork (leaf 4276503) (leaf 56498907)) (.fork (leaf 35736342749201) (leaf 4292891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(endC h 47 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 44535522664463)) (leaf 136905775440087)) (.fork (leaf 141304224751841) (leaf 4407751))) (.fork (.fork (.fork (leaf 470893077275) (leaf 4555257)) (leaf 14844816416771)) (.fork (leaf 48856629288) (leaf 123708011454623)))) (.fork (.fork (.fork (.fork (leaf 4276519) (leaf 4211055)) (leaf 111610833232003)) (.fork (leaf 127007083520135) (leaf 54628696190))) (.fork (.fork (leaf 47832447049751) (leaf 4473223)) (.fork (leaf 66526426767385) (leaf 53332690001999))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 121510330736797)) (leaf 87421443301511)) (.fork (leaf 4292907) (leaf 463107498759))) (.fork (.fork (leaf 62127843418129) (leaf 62128917192781)) (.fork (leaf 52883652708) (leaf 70927023743041)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 56515293)) (leaf 53332287332425)) (.fork (leaf 76425118900227) (leaf 452637237995))) (.fork (.fork (leaf 132503030849709) (leaf 47245819920)) (.fork (leaf 1015176725534081272640691126410) (leaf 14844950634499))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 4358443)) (leaf 136904298930377)) (.fork (leaf 457201197817) (leaf 121506840682651))) (.fork (.fork (leaf 4588005) (leaf 435857973953)) (.fork (leaf 138003407855771) (leaf 42280214599)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 118207768879239)) (leaf 250)) (.fork (leaf 4325697) (leaf 17044242358287))) (.fork (.fork (leaf 136905372803241) (leaf 4235779)) (.fork (leaf 62129453998121) (leaf 57990033))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 4268551)) (leaf 461765157637)) (.fork (leaf 112707257344069) (leaf 57252663))) (.fork (.fork (leaf 4440523) (leaf 48185458718)) (.fork (leaf 56531679) (leaf 140203773255855)))) (.fork (.fork (.fork (.fork (leaf 44535523155985) (leaf 657)) (leaf 807196751205625974773244248070)) (.fork (leaf 132506789388457) (leaf 96216999387271))) (.fork (.fork (leaf 58384665) (leaf 80823165411331)) (.fork (leaf 98416693764227) (leaf 469148033815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 51, 3, 99] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 577)) (leaf 1084509830362490931464203714614)) (.fork (leaf 113811198697607) (leaf 112711552966797))) (.fork (.fork (leaf 4260137) (leaf 4309293)) (.fork (leaf 841863304062539150880236142612) (leaf 4211043)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 737863646672391243276268879882)) (leaf 56892171)) (.fork (leaf 132503030833297) (leaf 827006209981051255601953849358))) (.fork (.fork (leaf 112706183635021) (leaf 141304358969537)) (.fork (leaf 4407759) (leaf 70926621089889))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 86322064891931)) (leaf 822024830477183337389646970892)) (.fork (leaf 70926889607261) (leaf 4260119))) (.fork (.fork (leaf 106115288719541) (leaf 43488321625)) (.fork (leaf 57449295) (leaf 95118293082253)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 11545744547843)) (leaf 69823350956087)) (.fork (leaf 62127843385361) (leaf 4342021))) (.fork (.fork (leaf 4374801) (leaf 128108608643239)) (.fork (leaf 137997233119347) (leaf 4555237))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 10] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 4587987)) (leaf 114912724066449)) (.fork (leaf 4530727) (leaf 58384765))) (.fork (.fork (leaf 141304224686273) (leaf 35737416605713)) (.fork (leaf 136905372803273) (leaf 4522393)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 4571567)) (leaf 452368769771)) (.fork (leaf 52212482138) (leaf 226))) (.fork (.fork (leaf 53017886822) (leaf 106113677893785)) (.fork (leaf 29140078370853) (leaf 66524279136309))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 53762445)) (leaf 70927023743073)) (.fork (leaf 45636067449) (leaf 54319569))) (.fork (.fork (leaf 4374827) (leaf 18144022437911)) (.fork (leaf 55401045) (leaf 26)))) (.fork (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 109410601984131)) (leaf 106114751766697)) (.fork (leaf 473577759523) (leaf 118210990497927))) (.fork (.fork (leaf 42334217707533) (leaf 54483429)) (.fork (leaf 70926620958785) (leaf 445120127705))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 127005338443943)) (leaf 45501833335)) (.fork (leaf 53330676293661) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 4489665)) (leaf 4227357)) (.fork (leaf 101716972740661) (leaf 1084492905179650891422031331382)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 57629541)) (leaf 136905372803301)) (.fork (leaf 58022805) (leaf 125906229502117))) (.fork (.fork (leaf 122) (leaf 14844413698051)) (.fork (leaf 615) (leaf 4358523))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 117110136348821)) (leaf 4522491)) (.fork (leaf 4440475) (leaf 470624609051))) (.fork (.fork (leaf 4325659) (leaf 56351433)) (.fork (leaf 665) (leaf 53331750363153)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 99517815234611)) (leaf 91819355463811)) (.fork (leaf 68727597867061) (leaf 70926889607277))) (.fork (.fork (leaf 53565813) (leaf 136903761928345)) (.fork (leaf 68725718556749) (leaf 123705863954585))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 34636696870927)) (leaf 439079592649)) (.fork (leaf 100617059377319) (leaf 57826173))) (.fork (.fork (leaf 58384681) (leaf 55433817)) (.fork (leaf 4555201) (leaf 132506252353741)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 836910939368709853920291733522)) (leaf 42336097181701)) (.fork (leaf 4432411) (leaf 472235418401))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4342113)) (.fork (leaf 58186665) (leaf 56154801))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 4366867)) (leaf 4456879)) (.fork (leaf 99516339658901) (leaf 41743278143))) (.fork (.fork (leaf 94018647187587) (leaf 123705863905425)) (.fork (leaf 4243763) (leaf 57809787)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 85218258296859)) (leaf 4456865)) (.fork (leaf 53332287348809) (leaf 136905775325399))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 110512261177481)) (.fork (leaf 98) (leaf 625))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨(endC h 19 true (by decide)),(monoC true 15 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(monoC true 19 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 85221748859011)) (leaf 4587989)) (.fork (leaf 812149115309177476872504115208) (leaf 55990941))) (.fork (.fork (leaf 136903762026649) (leaf 732911280207620468745741565960)) (.fork (leaf 4497955) (leaf 4342045)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 4571583)) (leaf 861672762837928402911926845468)) (.fork (leaf 31339638497305) (leaf 4473271))) (.fork (.fork (leaf 4506083) (leaf 4227441)) (.fork (leaf 68726792233005) (leaf 35736342749209))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 112707257475149)) (leaf 629)) (.fork (leaf 1049843277800734667185862017064) (leaf 732911281978507899821858521096))) (.fork (.fork (leaf 476933612333) (leaf 141304358985919)) (.fork (leaf 455456154355) (leaf 132506789388489)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 54499815)) (leaf 132506789159081)) (.fork (leaf 138004481728715) (leaf 4407687))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 132505178579089)) (.fork (leaf 4391267) (leaf 141303956299993))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 1049843277800703140339202981928)) (leaf 45631544647683)) (.fork (leaf 136905641205941) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 110511187370119) (leaf 4391281)) (.fork (leaf 4432411) (leaf 53332555735117)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 437468783299)) (leaf 1153833264669796396540917596242)) (.fork (leaf 123709085556881) (leaf 114909770817673))) (.fork (.fork (leaf 44964896879) (leaf 4506087)) (.fork (leaf 457066963705) (leaf 4522453))))) (.fork (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 135804250415303)) (leaf 2431034422976244434814670925645829369170640906)) (.fork (leaf 66526426865689) (leaf 26941055115281))) (.fork (.fork (leaf 4538779) (leaf 4309291)) (.fork (leaf 141303956300021) (leaf 47830836387863)))) (.fork (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 1030033818471898054197563752480)) (leaf 31339772813337)) (.fork (leaf 655) (leaf 475188568873))) (.fork (.fork (leaf 4292909) (leaf 4571545)) (.fork (leaf 965653078595662189055595044870) (leaf 136903762043093))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (leavePort h 12 (sub (by decide)) [14, 15, 9, 5, 29, 45, 78, 79, 73, 69, 93, 109] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 136904835915945)) (leaf 70926621139049)) (.fork (leaf 851768033450251791294590943256) (leaf 70926889590897))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 841863304062557166928214392852)) (leaf 463241732871)) (.fork (leaf 4424129) (leaf 4555249)))) (.fork (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 4506057)) (leaf 653)) (.fork (leaf 693292364427837485998026178580) (leaf 66527500509225))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 139103053717709)) (.fork (leaf 1064700371365736244199323451438) (leaf 85222151577731))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 34638307581975)) (leaf 131407277777123)) (.fork (leaf 127008828317795) (leaf 139104127590573))) (.fork (.fork (leaf 106115691307167) (leaf 4506063)) (.fork (leaf 4424149) (leaf 48934106603545)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 87421711769627)) (leaf 4227333)) (.fork (leaf 141303956250817) (leaf 116008879808643))) (.fork (.fork (leaf 57465681) (leaf 4276579)) (.fork (leaf 132507192058031) (leaf 4211019))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 11] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 55040553)) (leaf 53332555767885)) (.fork (leaf 132506789404841) (leaf 91818415939715))) (.fork (.fork (leaf 51809779796) (leaf 110510650499207)) (.fork (leaf 4276533) (leaf 135805324288227)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 135805726941411)) (leaf 1049843277800734667185996464168)) (.fork (leaf 4243811) (leaf 99513654517813))) (.fork (.fork (leaf 57729796874309) (leaf 4522493)) (.fork (leaf 127008023044231) (leaf 4489633))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 58039191)) (leaf 138004616012003)) (.fork (leaf 53330676293663) (leaf 4334095))) (.fork (.fork (leaf 52228882915343) (leaf 132507191861423)) (.fork (leaf 86322065793051) (leaf 51132727140421)))) (.fork (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 871577492225609516479219892256)) (leaf 4473301)) (.fork (leaf 70926621089897) (leaf 679))) (.fork (.fork (leaf 136905775554777) (leaf 757673105447744466510940487698)) (.fork (leaf 124808194449539) (leaf 67627817787491))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 52] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 4571571)) (leaf 43432789811215)) (.fork (leaf 70927023349823) (leaf 35738221977645))) (.fork (.fork (leaf 54696447) (leaf 4407803)) (.fork (leaf 4555177) (leaf 4456895)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 54843921)) (leaf 4571547)) (.fork (leaf 57613155) (leaf 29140078338053))) (.fork (.fork (leaf 138003407790235) (leaf 66526963769417)) (.fork (leaf 54303183) (leaf 1163730740281207899548793618518))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 4473303)) (leaf 67627683438675)) (.fork (leaf 4522451) (leaf 4243757))) (.fork (.fork (leaf 128108608430249) (leaf 55827081)) (.fork (leaf 1228113899115955198964373258352) (leaf 43891023967)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 7129)) (leaf 671)) (.fork (leaf 931005867408065628105368862776) (leaf 467671458581))) (.fork (.fork (leaf 56548065) (leaf 70927023825007)) (.fork (leaf 132505178546321) (leaf 114912724066501))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 97318389293101)) (leaf 4276521)) (.fork (leaf 99509896388629) (leaf 4456873))) (.fork (.fork (leaf 4407727) (leaf 141304224751809)) (.fork (leaf 4358505) (leaf 138004750229731)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 57432909)) (leaf 4571537)) (.fork (leaf 1158785629363652716749034520660) (leaf 58384719))) (.fork (.fork (leaf 4440533) (leaf 53746059)) (.fork (leaf 53778831) (leaf 1084509830141125496230477217846))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 66524279119897)) (leaf 140204578889919)) (.fork (leaf 4325729) (leaf 5014111))) (.fork (.fork (leaf 450892194535) (leaf 742796666782183246296282071052)) (.fork (leaf 4424165) (leaf 58384753)))) (.fork (.fork (.fork (.fork (leaf 113812943986823) (leaf 138003542139035)) (leaf 470758843163)) (.fork (leaf 1030033819615609698666218127392) (leaf 693292364427837482149534138376))) (.fork (.fork (leaf 453979579121) (leaf 133)) (.fork (leaf 4309253) (leaf 4260159))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(monoC true 6 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 53332287348821)) (leaf 87420906365063)) (.fork (leaf 469013799703) (leaf 66526963769431))) (.fork (.fork (.fork (leaf 4276597) (leaf 4456849)) (leaf 139104127393965)) (.fork (leaf 88521223397517) (leaf 66524816023605)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 99509896421429)) (leaf 4210959)) (.fork (leaf 4489725) (leaf 141304358985967))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 69825498701855)) (.fork (leaf 35736342732817) (leaf 50064736314))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 4440501)) (leaf 121510330736837)) (.fork (leaf 99515801968661) (leaf 136904298930389))) (.fork (.fork (leaf 56367819) (leaf 106115691372703)) (.fork (leaf 473846227747) (leaf 127004935774343)))) (.fork (.fork (.fork (.fork (leaf 53332555800661) (leaf 1129071441495734758279226654792)) (leaf 911196409186092209084383756336)) (.fork (leaf 4506031) (leaf 50467438656))) (.fork (.fork (leaf 4424177) (leaf 4473289)) (.fork (leaf 52229017165851) (leaf 119311307448473))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(incC true 25 50 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 4522395)) (leaf 123705863954577)) (.fork (leaf 4334095) (leaf 39192829977))) (.fork (.fork (leaf 4374829) (leaf 41877512257)) (.fork (leaf 4506001) (leaf 4555259)))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 141304224768237)) (leaf 55056939)) (.fork (leaf 464449839883) (leaf 51132995575837))) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 4210983)) (.fork (leaf 141304358985975) (leaf 443375084243))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 4260135)) (leaf 4342043)) (.fork (leaf 1079557465668652625655670014100) (leaf 53188935))) (.fork (.fork (leaf 139104664330421) (leaf 38655893521)) (.fork (leaf 1129071441495703231432567619656) (leaf 762606125262424593148619816980)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 4342031)) (leaf 74225826193411)) (.fork (leaf 70927023611969) (leaf 85218258280459))) (.fork (.fork (leaf 54663675) (leaf 1228113899115955196763739390064)) (.fork (leaf 4440531) (leaf 53328528744465))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 139104664461493)) (leaf 127008023060679)) (.fork (leaf 673482905652448238364382035976) (leaf 871577492225609515379708264480))) (.fork (.fork (leaf 4227393) (leaf 58384669)) (.fork (leaf 58384761) (leaf 56695539)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 47380054034)) (leaf 52231030431771)) (.fork (leaf 4588017) (leaf 1183547452611514839356069363806))) (.fork (.fork (leaf 134702591025205) (leaf 467805692693)) (.fork (leaf 5014110) (leaf 4243717))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 53332287234073)) (leaf 110512261111943)) (.fork (leaf 44) (leaf 58384657))) (.fork (.fork (leaf 70927023808577) (leaf 4325657)) (.fork (leaf 35737953558581) (leaf 4260111)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 931005867666333557036501762104)) (leaf 136901614280857)) (.fork (leaf 105015642808479) (leaf 911196409186092210184164016176))) (.fork (.fork (leaf 130307497500845) (leaf 141304224768245)) (.fork (leaf 54876693) (leaf 4440571))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(endC h 13 true (by decide))⟩,⟨(endC h 59 true (by decide)),(monoC true 22 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 72018481422339)) (leaf 46843117578)) (.fork (leaf 57662313) (leaf 139105066262651))) (.fork (.fork (leaf 67627952005219) (leaf 1064700371882249584611865968782)) (.fork (leaf 70926889525345) (leaf 70926620958809)))) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 4292941)) (leaf 4596271)) (.fork (leaf 58384693) (leaf 4211027))) (.fork (.fork (leaf 4424109) (leaf 43085619283)) (.fork (leaf 645) (leaf 118209782145159))))) (.fork (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 66528037642313)) (leaf 4407799)) (.fork (leaf 4407767) (leaf 812149115899473287231209766920))) (.fork (.fork (leaf 129207851573347) (leaf 58384727)) (.fork (leaf 138004481663099) (leaf 4473337)))) (.fork (.fork (.fork (.fork (leaf 69827243663423) (leaf 103916265447477)) (leaf 4456945)) (.fork (leaf 53959077) (leaf 846815668756404478836625522758))) (.fork (.fork (leaf 51407077454) (leaf 4227345)) (.fork (leaf 911196408632676376074215096368) (leaf 461630923525))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(endC h 42 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 4571575)) (leaf 58006419)) (.fork (leaf 62125695672361) (leaf 4227433))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 4473257)) (leaf 792339655980340863884071403552)) (.fork (leaf 46734143692805) (leaf 132504104607917)))) (.fork (.fork (.fork (.fork (leaf 70926621122665) (leaf 464584073995)) (leaf 53942691)) (.fork (leaf 53823291506) (leaf 132506789404873))) (.fork (.fork (leaf 4571585) (leaf 53002939)) (.fork (leaf 141304358772929) (leaf 40266702889))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 4505991)) (leaf 454248047345)) (.fork (leaf 137997233119323) (leaf 4342033))) (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 96218610196615)) (.fork (leaf 807196751205662006868798095366) (leaf 85214097530899)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 4260113)) (leaf 70926889394241)) (.fork (leaf 18143888236565) (leaf 134702322327605))) (.fork (.fork (leaf 67626206978075) (leaf 4358465)) (.fork (leaf 464718308107) (leaf 4227369))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 137996964618331)) (leaf 4325661)) (.fork (leaf 4522423) (leaf 466194883345))) (.fork (.fork (leaf 42334217805837) (leaf 35736342700049)) (.fork (leaf 1223161534459014884902752075886) (leaf 92919001391241)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 633)) (leaf 139105067163771)) (.fork (leaf 129207986053219) (leaf 1134023806189564056888371396682))) (.fork (.fork (leaf 136901614280873) (leaf 693292364427729395758477246472)) (.fork (leaf 54494462076) (leaf 4489645))))) (.fork (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 4211031)) (leaf 673482905652376172523805573128)) (.fork (leaf 57105189) (leaf 1064700371882249584611865968686))) (.fork (.fork (leaf 112707257344075) (leaf 127008828055651)) (.fork (leaf 4309265) (leaf 88521223397525)))) (.fork (.fork (.fork (.fork (leaf 140204444672183) (leaf 33538661785629)) (leaf 455590388467)) (.fork (leaf 4292879) (leaf 1143923699357457876775989264462))) (.fork (.fork (leaf 130303739125805) (leaf 4276553)) (.fork (leaf 53332690001951) (leaf 141304224686305))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 99509359386645)) (leaf 639)) (.fork (leaf 444985893593) (leaf 442032743119))) (.fork (.fork (leaf 132505178579145) (leaf 4268551)) (.fork (leaf 140204713140347) (leaf 4292929)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 132506252353737)) (leaf 30238650343447)) (.fork (leaf 99509359501333) (leaf 139104933028021))) (.fork (.fork (leaf 4407791) (leaf 698225385127853240133640929290)) (.fork (leaf 53331750395977) (leaf 57730333745221))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 812149115899509319876720754696)) (leaf 122608365592731)) (.fork (leaf 117111747322053) (leaf 4440549))) (.fork (.fork (leaf 43756789853) (leaf 85221614641283)) (.fork (leaf 106114751783085) (leaf 441898509007)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 53332287348761)) (leaf 727958917284696619459446849542)) (.fork (leaf 100617059360903) (leaf 48933972287513))) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 100615582834823)) (.fork (leaf 48934106603603) (leaf 454113813233))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 48934106112023)) (leaf 58384685)) (.fork (leaf 34636696870935) (leaf 4391245))) (.fork (.fork (leaf 62125695672337) (leaf 119311441764553)) (.fork (leaf 101716973658265) (leaf 673482904471784551806394269704)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 4276569)) (leaf 599)) (.fork (leaf 631) (leaf 140204578791547))) (.fork (.fork (leaf 135805190037703) (leaf 68725987057741)) (.fork (leaf 123705863938193) (leaf 438945358537))))) (.fork (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 4440525)) (leaf 85214231765019)) (.fork (leaf 443643552467) (leaf 62127843418185))) (.fork (.fork (leaf 4424185) (leaf 125907840344261)) (.fork (leaf 24740152582149) (leaf 139105067032699)))) (.fork (.fork (.fork (.fork (leaf 455724622579) (leaf 112705378295877)) (leaf 67626341195803)) (.fork (leaf 99517816021045) (leaf 53689057392))) (.fork (.fork (leaf 623) (leaf 114912858316945)) (.fork (leaf 56171187) (leaf 4538831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x185449c4b1185e224e2587c75912712c3624489389617057449c4b0984ce24e2499c9390d9e24ca583c939032e24ca582c93911ee24ca581c9390c4a24ca580c93905fe24ca57fc9390d0615e257ec939074215e257dc84312712be62c0893895ef098c49c4af586b224ca579c8b512652bc6161893295df24cc019825692fb25f44994aed9266186c12b4aeb90f624ca574c5b912652b9e149893295cb1c1c4994ae3884224ca570c10312652b7e3de893295bb13cc4994adb838224ca56cc35712652b5e49c862912652b5649c830312652b4e3b3893295a324cc40f8938959f24cc11d8938959b24cc3558938959724e41e28932959324cc0568938958f24cc4438938958b24cc14f8938958724cc4618938958324cc34d825692bf257c4994abf9266091c49c4abd87a224ca55dc0b512652ae64488932956f0aa44994ab58e3224ca559c5fb03452ac62da848509aa19e410a87a302561d543e383b300d12a7e380826095172a2c54388db006a1394141828f044a054c3028a9293cb2a9c552848f0ebe21f405284f511662792519ca3d0f6a172424e8a3914662a7c54388db151628e411281531556181415e8a93079e0a3c18484e507f208dc0868ab0953f0a0c01a8237021a0d3454f81bc956311840de4aad8f2a28e45564aaf8f2a2ab63f681bc95572a1c46d899b132e08940a9860515212aa612489dd0ad92a9e2dd8aa583862a8e5518aa512262342552c9af136210dc44b858f0582199a551c91511a12a86141834707812a7e23086da953b1e5429a87ed0db62a5a54dc56d1262092254cc13907f2165c2308a97869a28bc0de4939909224e2499c589127319ec1cb49e593ca24c449c824913be225a4f2c56d13ba27941248933112d2a561d789930d192a4e4ca899915230ebc532868c951f0a3c4ca87b514ce0eba546c1bd146e1ed2545c86b15132014543c8db05c12a1630484ac95070b942564a8188f612b253fc155095929f62a984ac94f71a1c2564a79874e12b253bc039095929d645384ac94e7175c2564a7183e212b2537c4ad06ee060a536c4ad04b2060a535c4ad0d7e060a534c4ad0efe060a533c4ad095e060a532c4ad063e060a531c5070af129860eb857894bf192c2bc4a5d86d215e252dc04f0af12966464857894af1af42f884ac94ab1af416984ac94a71af439d84ac94a31af423584ac949f06fc35e4a4d807a1af2525c8ab0d7929262ee86bc948f1cac35e4a4588961af2521c6c90d79290631986bc947f1af425283e2947b1af40bb83e294771af42b783e294731af412583e2946f1af41ea83e2946b1af405d83e294671af444c83e294631af415783e2945f1af439083e2945b12b40cd80c4945712b419680c4945312b400d80c4944f12b447d80c4944b1af4362831894471af41f5831894431af40668318943f21842bc4a1d853a15e250dc70f0af128662148578942f043c2bc4a158f8a15e2509c4fd0af128460e68578941f19142bc4a0d86be15e2505c0470af128261a48578940f15e401b8256940b15e42208256940715e43ea8256940315e428c825693ff15e40f7825693fb15e432c825693f715e441c825693f30c6404986bc93ef117c06249f5840a03124f9c075018927c62ca80c493df18b406249ed860e03124f5c76f018927a61e680c493cf0314218877c93cb0314284877c93c703140ec877c93c303141b5877c93bf0314028877c93bb0314465877c93b70314365831893b303141f6831893af0314067831893ab03143c5831893a718742bc49d185ea15e24e7c75d0af1273618c848d0189272e18c81630189272618c88130189271e18c855f0189271606c831893871e4418c49c189860c624dfc01d063126f647e8318937718ac18c49b9860a0c624dbc769063126d618c804b000126ce18c88c5000126c618c85ed000126be18c82cd000126b607b81829357176c0c149a984ba060a4d3c6c3030526961f481829347060c48484ac9343060c31b84ac933f0c440c1499d830620bc256499b8306093c256499983060f74256499783062284256499583060ad4256499383061c94256499183061cc41f1498f8306116c1f1498d830604dc1f1498b83061fac1f149898726095a4c3c5a104ad26160f083e29307060c088877c9303060c27f877c92ff060c0e7877c92fb23bc12b497b827e095a4bcc7f104ad25de29e825692eb083c12b49738ce6095a4b8c39104ad25be12b883b0af125b62bd825692d7095c1f2857892d3095c258857892cf095c0c4857892cb095c190857892c7095c004857892c3095c05f857892bf0ef412b495d892e1df24adc16b0ef92566411877c92af15a43be4955847e1df24a9c6ad0ef925461e3877c929f02bc3be494d91121df24a5c5c50ef92526167877c928f1df433a80c4928b1df403f80c492871df442e80c49283167c3be493f8efa1b9c062493d8efa1344062493b8efa0ce406249398efa009406249378efa238c06249358efa0ba406249338efa1d3c06249318efa11fc062492f8efa10cc000492d8efa1f34000492b8efa14340004929825e095a493c7e104ad24962928256924707f412b492186fe095a48fc001108a1df248ec0010b061df248dc00104ca1df248cc8dd0001245e00084e70631245600083750631244e00080630631244600088370631) (ReplayFast.packedGroup 6 0x25444ae850e98e32cfc5768c7098eb1bec2be80f898e72d7c52e824110b222e2638c79315c6143a637c7df0d8d31b611285a898d7056c3a3883297d30a8c4828a4094672cfc50f834509412a7e189877697e70af45f981db028e09e4015855b0f722a7c3488a3317d12a865328a6b075e2a841474c0f9226303a5dccbb90eed31a65db800c98cf10245b3856c98cb009c2bf88c698c730f44c98b6c987f056c61f4bd594de1ed427d8bd507812a364ca8a8c97f70f5c5fd830c96d30ccc0504bd594da2f544c989950d1a0a3c5b48c05868e08941414bd5980a2f52630c7c717c12bd657a890a952b103c1d185510e922a5262fc643040d317633c80e698b707ec27789b504c1316654e849c98af0a14005899e98ab1e5424e4c5394a6295c29b4c3580ba30d261eca9907820d7427d88830f6a30f41474c51969e0c725ddc57f1775313e5a7890a989b23d40544c4b892a063a624c44f0d8d30d65058afd0ad6134c61a804297db2fb41304c4796c21a02622c5430dd207da600cc010f69310e3c386cd094d2a1e04d83af150e16a2620c34500b12eee5928611177530fe146804c987b23d45358c3b881e1a3461cc74907452a6623c822505060d1c1474c21969e30825e2c4bd17892f0e0bd8bc297e32fc400f4a8b951615925bac21f16e92a3e5478a9897e72fcc1224bef97de165a61bca8f08c130d65cb8252952311e45484c2398461eb2619c88311ea0a3a5cfcb9f0cc213bc4da8260985330a44634c3184c213bc3304b999642298c59587b117320a1c617c31309d530b639e8c2b884a000a614c3c9177a20ca5f6c36d17d9309e3aa83b2984b11b43744c238d1a1d243424c219316263c0024c1f8162307608c831a98372be449c8081057622b460ccb4d14492e7e5cf8b74982f0c4c2e34c05933229a45368a6f075e1a3460287b4951b1c5c4148a9713322a3424e888f057a29a45368a6f075e1a343da87490c86305634288830f5a1d8a54bc1a10cda081c06f8a96951b2a4c207862307822a7427d8a8c952711e41d185510e922a4a609c40f15230e8c2a887491521304645d820703792eee57f8bba981f2d1c3244ba190822e82606c31310b52db65b6828e98171a8c37f4c0984fe187a5eacbd5051d2e8657f89390ea62eea5f2c61317c92ea65ba8ba915462e843584c07847a222a602cb6909f615441e0840f0c45300e321866c98030f0427d4b9d973a20aa5ffcb210f612e865ca8ba106192e5657e8b9497fb0ccc13b4bfb8236016c3fe4bf996a203ca5fbc88f11992fd65a881b897e724045f8c26f17df04e4547ca8f151608da5f0c09f0eaa2f843d14bed8a8603fc1ff8beb8c261a425edcbdb0a912fa6309836d17cf150c1ff4aaf955e1dc401d4be5845a01a2544c3471512026a5f1c8210e152f862a187f707fe04ac3098bdd045a097c0344bdf892a17ca5eec8a9126617625edc05b0f0e046c36684a707ad2f661eb811b00b52f5e199813a97ab29a453783af15431ed45438aa109f52e7e5cf821e944b276c5128a2b03152f4e06f882897a320ac5e7c67d017a14444694bcd8db61272547c1cb021a2a3c1e04bcb836e28225ddc06b118e2eec32f4bc994a60cba5e3cb5f07ed2f162b88bc39136079c2fe839b16e92a3654783c103962a3423086db069a28c43da4bc196ce102433e88d30a2202f441580d10cc213bc4da8260977f04ac03487f707661e8c3aa4bbd892a06125ddc6f905492ee618987c0976f10940844b8f93a22e3a5dacafd03012ece10c8bb18f0e06443668774975f26841bc4bad895626ec1294bab92422cbc16e894d8292253410b4ba990fa123c2048ba78cfa1e1c46980d10a2220ac05e49e592261e1c068882b017a1444469867d08122794296858f174b26bc21b4ba389ea1a641244ba1843e2e7e4698511017a20ac5cec0d10f0d2e6e37682010a9e274457f82ed0ba62e340c04b7b96f6243a5cccb4f04be1f1c57c8128971b0c6c5c68178972f2e2c3e04b9596321de25c9caed04d61b941b84b918a9e1de25c7c5d302f12e36410819497170c4c4874b898df221fa5c3c33307392e1641083229707125425d4b818df206ea5bfc1bb0df212a25bec5c716f70c4c0094b79921e0c4c4814b7790fa13d2553caa5091e10244d9817496eb2dd43d38165154d2dd64d98174951f1ed45338a6b151e2da4346899313322dca547c623081e08942a88283068e2a3a5b9c3af051e2a1c5b8c283068d2dbe5b4868c96db0894141834707820d7427d88830f6a23d45338b6b881e15441d74b6991b61812543ca8702a52a26544809496cf1d7c5534aa5814a2a92551c7bf15452d96044886496c7169413e4b618dd6100a5afc0e90f492d7626d81b296b70d0c0184b5991da18625abc2f30eb52d56245815e96a720442ae4b5184621a525a7c3b701452d3643c85b696970a443824b49883e04025a3c35500812d1645785e096870afc3964b4188a604c259fc7e30a4d2cf60ff866296770e0c0364b3981a61e3a59bc4bf03312cd61948016966723e43134b3186021d92597c81d0acd2cb611c86a89273124449c4b2b82ce24e2594c81712712c9e2b08938964b08cc49c4b238d3e24e2590c939072a15e258fc939010a15e250fca1f12712c7626b8938963706bc49c4b19867e24e258bc02d12712c5647489389627)) (q (ReplayFast.packedGroup 6 0x9c45594dad817207724cfc8630f06267a6d5c863016e26126d4c8630fb225b26d3c8630675369643185ce9b47218c1584a09896e1bd450449e9896e126c4f44da1896e224a6cfc4b7101d367625b88bc9b370ccc28d8a709b330ccc20c80fc9b2f0ccc3698ce69b2b0ccc23b4d938666067a6c8c33302c1363e19980c89b1b0ccc3064d8b866610d26c4c5ad0e3a26124a0c5ad042225026c3c5ad10dd36162d682f89b0716b43e54d818b5a16c26bfc5ad090d35f62d686b69af716b42d34d798b5a22326bbc51f055626126bac51f00322b4a6b9c51f0a822502548c51f0f922a426b8c51f0f2e2aca6b7c6b10776108a61ec6b110fa2a8a5d2c8970b9a30f45d24d6d8df21f5c5384d6b8df200445204b098df2211c5844d698df213a45044d678df2090c4f44d658df20f9a6b1c6f902d92ebe31e8bae9ac3032c4cf4d5f896a267a6aec3d31309356e15b8ad29ab307cc4b64d57887e25b26aac1151521354e2178a909aa31c4c5484d4f8a062a426a6c5171521352e3fa89409a93050c4a04d4788ce25026a2c6dd1565350e2658ab29a8301845594d3f824a29c269ec2b914e134ee2218a709a73027407e4d378f12290269ac585161134ce1c08b089a631ebc5044d2f82e627a2696c82713d134ae0388ce69a531d8c4414d27917619b2692c1a11051348e3aa809e96eb234c5ba4c35967230d25d4cb59175131965a28c6497772d145308bba98eb2ccc63a494d965e2532620cb5918812bd65a78af496a32d4437b4d21969e001268fcb5f117134765af86409a372d7c2f34d1996be0d6a5a4cb490ddd345e5a487a89a2b2ccc43a4d13966a1882688cb530a71343e5a9820a9a1b2cbc39f4d0b96a20082684cb3b0f75341e59d84f09a0b2ccc37d4d03969e1112680cb630d7133fe5a7872899fb2d3c0944cfb969e0aea67ccb33010133de5a8879a99eb2d4419a4cf396a2069a678cb4506cd33be5a288c699db2d140ea4ceb968a0132674cb450a09339e48b83f299cb2d8c46b49f993f202aa671cb5b090133865ad875099bf2d8c2ba4cdd96c6030266dcb3511e5336659a876099af2cd417d4cd596b223aa669cb3301f13346599828a999f2d640d84ccd96b21362665cb59068133265a78186998f2d8c16d4cc596c61802661cb4510bd33065a28212997f2d7c06e4cbd96be131a65dcb6506c132e65ac8616996f2d640174cb5965e085a659cb450ced32c65af86d6995f2cbc3fc4cad965e11ba655cb2f0a8932a65a48814994f2d2434e4aff95fe01aa652cb5f0085328e597817899372bb464d4aef94522d5c34b4a9192fa2a42642cb3919092e5659c8b9497bb2d3c5ee4c7996c631e2559cac115652ebe5778bae95272ccc5494bab92f62eaa63dca1518f532865af82c4993f04ac3fb87a2993b10942a54c9b967e015c10d850e99332cec38149e5967610725e8cbd10cc213bc4f24b9195fa2ce41008b90992f0c4c3494c9588921e8c32686789927036c07180f8934b2d240754ba58b1e2e9448988d095af076c547c0b3151e0c225e2cbc50f0d324618483ce97a31e1c5e88aa6955317d45f9c083155b1354640c4850b6a322e645837d1901323e6478aad15422fca647cbd51559322e1a989b504c12a663118a99081d27964da82609537244c4684b6796c609425d4c6d5100200ba550c99d1336265c5504aa5954a09225cfc9b504c213bc3308b33136605d45cf8ba90fca0c3263ecc7d136605d4204848f16ce21f42b68aa312621ac42de8248954f26cc0ba89e713c610245538b6715352f0e0688bc2944b2d343c08a24953b274452e8a1d0ba605e41628be303292a464a181d2951b289c5168708987b22cc2964c5b98b6027c3aa87a30cf2233461e899d151930f662d809f0eaa1e8c33c88cd14da268c61e8a91057a223c54e849c978321b432d896c952f145421d4a9198b6027c3aa87a30cf2233438b882914d61ed41478a91081e23d44418643152d316e4d98175141a1e1c5e28c5b0d8e282c5cf830d15c22bb45e08a0f12de245c4da88d104c2244c277866113ca03442e6882b1786248405e851111a619f42048c8b191e2aa42b68ab907323244287805715ae1f3c21d8285074a121c02a873f042e20341da4ad79242244c4af8a0b141e25bc46a851315ae0e9417780550e7e085c40683b495af2cdc070808d0656041c55984df001e0354569898b15ae269404781c4992324844af8a0f12de10e4156886d044e1e5c1b78ab311fe085a647c8d11242245c570895f15da28345058a0f12de323c4688921122e2b844af8a0b141e25bc4ac81b50e7e06442fb805505be0a141d285a70876137c2894c8f8a1e045c38f82ad050a0e9411385a708aa1c7421d836f0a261cfc4c28b3712a626344c884df191b2cec2944c8b87ea0e1c5544c898e2e2332643c6790f4532164af81e895132a241474a91932e266c5484a93882a2b2c2d74c7b967231ea556c53507f20c2405981db028e09e4015855b0f721c0434882610c262ab41ff849d0a8617241b64aa196da2a845b74a9995262a62641c4ef03f52f665ec854896e32d1446389bd0a0930561d7868d0e923052554c48f16ce2a945544aab933a2aac5b8828e97a303445e84c81978a1e1a63fc425064d31f6552848f081226cc0ba4c7b8e5e2e5263cc3e1160e20c263bcb3f15da) (q (ReplayFast.packedGroup 6 0x333a5d7c5bf131223845d74ed59daa30125d7caf1175d3b5613a820d1d493b467688c049da725846ab4abb92522aea768c7ef10b23a92767cc05071e11947524ecd9246088465a4ecb887a328a764c07d027a0b2c6364ec7822e36942d18cd51972161c2df8c569d8b25e45454ec39466336a760cab91a9939de52e8e7695772aec3538d4c989f10ac6274ebf930225fc6674eb78cae07b475b4ab5956a3a8a75eca0d059606b45bccdf316f23a3275dcab71d73249c51e4eb79956254c5494eb5827a3282759c10b1c653ac65658d409d5f33e44998cdc9d5b2a845ea8bf69b7f36fc3ff496788fa0cdc3ce8e2e995732ac4b38cac9d572ad44948d4c9d5338044b88c4317f53a967528b729d4f30244988e6298db2a1c6368ea593262dba751c929110a3532750c4cf05ce3a7e5b78b6a9d3b2ff41a54e9b9246253274cc853196d304e23c84cf05ce304a74bc00f1c993a5655b8a3c9d2737846218bd89d2330dc5e64a3d8946350251ccd25147228f462f4e8f9a2a371c38f4e8d84462d1a745ca6100ce37a2744ca2f17993a1e5508534989325d44bc8c4917f53a162df84cf175d3a0e73188811add3a062388df29cff200c5a34e7d926e24f46048aa4989331246214e7b93ce366a5dcccdd1772328273cc9b31bbe319c61e89dd10a22a9273bc56b1a3d39d610087e51ade2e926becc27190e17245fb836d17a22f9c5f2492f924223fc4a64d0f989e348468783df059235f44974d0f989e34841ef8d0e9ce730245524e7189821f4412f8ced17ba1bf460c4bbf9bbe319c4ee8aa49917322c00784a3177d2ac65588c8a9c2321cc7084e3b9bc238ea737cae11bf5399e7338b949cdb30cc6014e6b990e317407d8c269997161c6654e6995c6334a733cd97062939965708dfa9cc737845d14e61930e355a72fc98918ad3976691800f193d39466f08e509cb7282c72ccb1b1759395e6338ddf12622a92728caa31ca230f272aca0f16362e42729c91511a139464988c08955332245548c871a462f42727c8a5131216fc22c8baf159a3802726c927157a350254ac4791529392e6eb8bd29c932dac4cc8b6e9c8f30dc6ea4e45973a2f3a721c6fd19ed349e720899d1336265c6938c031906299c5358c229c83306c4ce8c329c7f26cc6f0893d126e38ea71ec93900ce130467e4e3b987a2a8c4ee8c089c7324f471c893713ba2a944d98dde9c7326cc6334e37936a30c271ac9b5136635aa716ce2d16e538ce49b8aa5127a26d44d98beb1812148c5ed4e2b927a30f460489b517b22fac7154e319336265c717cc6d150e38b65328b6e9c4f389c6044ba593622e92715c523188538a65898dee9c4f37844ee8ba29837266c4cb847918252d3e5a78b33183530a65a28afd18512e8652c8ba097372cbc59c8b9a987f115c5a28c3e9c4b2584335857311392ffe4d0811910e22ffa711c961017205f444e4e2192c2218c416889c93f312dc40d89f89c3f25842d683d911393876561851f06c617aa70dc9a10df210445ff4e198df21a944fc4e1792c2093444e4e159342025c5ff4e13934216ac5ff4c738e4628446394b8d942a2ce458d89d115fa2cbc2f1843d0f422e341294c6b95fa2ce422b8c6a973326842c58b989c232d840a74a21968628840ac4e0f96ba1c52706c95f1672194a5c9c979167e2e4a48ec91d165a0ed2705cb4309d938264bf8b550925381e5a1834e9c0b2cf4045492d966224b43c24e0395da2cfc3284e0195da2cfc02b4dff95da2cfc1b84dfd92be2ce446a4dfb92be2ce42894df995da2cfc0f14df795da2cfc2874df5966e137a5a6cb4d145612ca6f9cb3f143e12826f8cb3d03bd2f265ae8bc896af2d5c51483b89bdf2bf459c8778976b2ce45da4ded95fa2ce44194bad96722bf45d64deb96722bf41294b4796722bf42554b8f943a2cbc5c74a2394462d1c51686ae925f2d3449788a2981f260c6074aff82321f7457f4de9884a148457f4de78df2197c57f4de586f62bfa6f1c12d15fd2f0e3c38bc303212dd61868b75017a1442604c175181215b2633cc6702e937860ba827f05ed377e0ba8409091d2a8e12486b10d322a8a626c28f189a1bfa602cc05051d320e14782fd053532461a6803b0db61dc25f7c34d057a2fbc6484c81869a00ec5f7862e979b2f341a64bd397a60d325f9c2bd08922fcc447805297e30af401d8bf1079d2b5e15e83f919212fde5fb82bc95532aa415382bc984b04ac0fb8ad718492ab65568215025531760fb8c5d19012f1613086c719062f125f5c26117d603fa6eec3af013615443794c2398460eba61cc09b0d1a30e43794c6d98da026a547ca8f0a1611226edc64d0891309e0348c271915317e3da8c5f03792a2e3da86ff151613ea601cc030f6937663da804500ed375e3f681bc986f30dc0de4dd580760fe43174c8f80761e543b84c49991e31224c2c66b112a26124b6c66b0a3a25b2559c66b07f62aca6e9c66b11e1374628a85cb13092b4e28a832b15a5373e28a80e11565373628a88be9b9714542f74dc98a2a02326e3c5150451371628a81f494e304643938a709483046425c8a409b8704642e04dc1823224326dfc1190bd136f621285b301f936ee21281931481339e212884f19cd36e621282c69b6f0c4c1928a409b6b0c4c2c68ce69b670c4c3604db18172049c4b64daf8172) (ReplayFast.packedGroup 6 0x3292698cb6d15422f545fb8c871a4630c45ce8bcf11a234c44ee8f931e2534c65508bd517ee321c6918c31173a2f3c6ef8b7711a2249c5b688a50cae319c698896f141e28345058ba5178a3ca41fa8ae118c534c65508bd517ee321c6918c31173a2f3c6ef8f43154a274c7c48b1f18ce2ddc468892715822a6c5b686571a6223447ca8927158224445b681230cae2ccc5508bd517ee25cc7c88e4d129a35045568b4b099208840768acf1596355c6be8ab118ba39ac6fd89611c2e04cc12f821d166e37246768df507922cec6ce8da1041231f46f84f9585322e92698cf2915fa153c2de8b9f178a18ec5c58aed1e4a35b45318d31053225845d289771aae13244a64f939572249c6a086d9166a3532631cd0d12b237da724c9951c912db65b6899518c53e265508bd517ee321c6918f8914d630c45ce8bcf1bbe30f44688927156e300454c8ebb1afa3e4c4ee8f13166a353436c8d409f2707b46438d231bbe2ddc4688ab718623d0c6338aa513a63e4c7948a0b0a9e115c7ca8ba50dda10f46518ee1120e004c56a8b13161a305c5e28bc318ca1e4c24f8b5319a13e265508bd517ee321c6918c31173a2f3c6ef8b77187a23447c48ec513ba3c4c7c78f971d562e92762caa117aa2fdc6438d2318622e745e78ddf16ee23447a18c67154a2c7c4e98f8f114a3aec6be8f931e522bf4505854f08ae3e545d286ed087a3b846518b13161a241c0098bc517863c945c58793036a2ed477284d31d893e265508bd517ee321c6918c31173a2f3c4688ab715820d747c48a5714a62944619898b132226545b68ebb1afa3e2c4ee83991e2625f46ad8ae315ce2f145ba8a0d1ed6153c7c6838a9d57321c6918c31173a2f3c4ee8f13156e249c6a086d91d5621440858bc49f33241c5c086351b1e28966818a2519f93e5e55b89270b22350436c8d4c9f2b115c75d81ed0cae2adc49384c51a82342c5a088ff17863adc6568b0d16a6106c6f78c5d1cd62ef423a83c919d93e4e0f6865713a6321c69188d1156e249c5738d4118ea2d4c7c88ba5141e1bb4295843d1946004c0538c17178a25c478e4f9192e624ba7c7ca9513422db27c6cbd706293e2e6438d231bbe2ddc6188f4318ce2a9458f89d31f16195c6438d2311a22adc4938ac115ce356c6a0896515da24bc5e280a717493e2e7948afd1416153c22b8d690c76118c38d8f6b1bde19bc5868df09f13188c6004f8796262eb2634cc691a3d3e1614c81c91c6531a66348df29ce70fd41c38e72934b15ac4d24f6794ba0f2c6524c1594de29b453489951332305462f4c9d993a2d2262fcd2518be300c7b34f8394c635a2759c0a71d653e06669883f1a293ab66448ead1e353dfe0138de29bbb26746ee8c829efb1cf467c4f7b983233ea7bccb53190e0db417184cd1bb6327c4568af919f139f62de84f91cf93dde27c85bd1c653dd65bb8f6f126e24c46218bf717b2279c6044f7396d2341c1408f719b1a2da46cb8d07149e28826dac52b13a21edc6da4c11984630426eec4791336265c61c8a651bb93dbe7b78bf7127a310c5ec8e269edf278c5ed8e629edb2fec5868f5e9ed7153c7a94f699a162a4c5d88b310502341a7b3ca2f17a533de5c58c0d1c5226f44dc8cf698cb115c6328c3f1c693d963a18cb5199e36b40434e279c4e2dda7b1cb53170235946918c8706da376c60c874b193e13045f04f619e1e2fdc5d38aa69ebf080437689d1141e2e445c580130f56328c1598d129ebb215c6be4ec38f56240c7614f5b931626446ba4f478d66174c2ff8f471a553b864e8843d0bc63b846514f5396263d4a78cc8d91e3134a65be8cec96db2a6423c835d18022db46948a6714d626646114f5991ca3d5e5d68bbd1bc5318e23c8c6295a7262c4c88ad29b7f36fc4d24f539ea638a27aacdef1ea70a545a34f5194ba35a27a7caad1ce30d947384f4d99a6345441f892c9e972b9c6fe879f18e9342e56e849f1a2933d667a87811a153d263c9849f1d1d36d621e86fd194636d40094e8f95c63a3c6fb4f47949a2f2257fca610afe2bfa7a2cc3113663cde79b8c3c9e8724c46188f2a99cf03ec10e8ce69e83177c78f4e1995863862777ca5d1ddd3cfe07d821d1b2d3cf67988f289c8b39147894f3b974e3c4a79ccb771e6f39146ef4f359e523cce5058f318fca153c5ca4f2f8fca2e52796cbd1136226bc31d88811acd3cae5d38c669e532e745ba4f27861e3502792ca5714a235a2791c8b11c513c8652e82d919413c7e16f8c989823320c6084f1d824635046fe8b4116b633ba78dcc8f0a6a375c5178c909e330a346cb4f17931626446ad4f15936638ea789caa51366377a788ca0f15aa2b845c88bfa9ca730c45d28b77173a2f3c4d98dde974b394c5d24f0f974e38e2786cc31173939360078e4c9e172ba45444f098ad63112783c30f18a13c165aa8e1a9e072c0464c4f01993e348a77fcae712ea0eb46fe4efd95ce37ea77dc975013237f277ccae90d1637f277bc07b19a53bd655c84a31de72acc6a94ef188fa0cdc62b4eef823e134c6504eed8b36202466a4eeb9c4236a2774c40119713b9e6d28d509dcb2b8c6fb4ee38fde3a7a770cb7b1bdd3a164c48e849c5b301417384cf1c593b7e4b88ae119353b76602813d00fa3a9276dcc050b3a14ec7524ed9988a309a52dca5b1daf2c8c70d4af184d2)))) (q (q (ReplayFast.packedGroup 6 0x278c5348c15154a2a546218bd9181231c46918c8717ee29bc6448d25182a37642e4836d17ce2fac2918f75188629a454a8aa7145a28a45d28927134a348c6438c89182a36ac32749a5934a321c2e4836d17ce2fac2918c43154e2f646448c1514de278c4938f61026639cc0998aa714de321c6448d25182a37645348a95124e17241b68b15141a3cdc6d3894d17f625ec7b58c4d177a2974269811f052e30d46508c451182106c75686d5195939ce6378e7312ee36145588bfb1b4631124d2cd7d04422db45d58da712de31345fd854f1e5e0c545c389a5166a32b2638cd23190e2fdc4f18aa50a46310c5ec8c0914de30cc6018c891a4a37647ba8aa7179e28b45148913174a249c5608f610b920db47288ab7098a36845fd854f141631c455b89271a46321c6448be7119e01546ad8d711b8e327c5a084a31a162f945e98bb1127229840138b0d1ead31c66388c6f1b7e282c55b8927190e32245898f6b177a2e2c7618bb31a16155c3448ab31ab62d0464f8f7f17a536fe6be822109462eac6558ab3189a2cb420d8557188a342c16c856b176636fc42a4e078c9e36b46d48087130e32dc6268b651ddd32ce4938c87191225cc63b8eb59b56193a707cbd91cf931de59a8881196a20046474ce38b920db45f38beb0a46310c60d8e39133a260c4bf893d128e249c55b8ce313a62adc6918c870b920db45f38beb163e3d846448c771c1e2adc4b98b351afd383e5fd8e0f14162bf455b8d251ed618ec18a8bbd1e4a0a5c6ec8d9b1d6a31344bd8b351afd338e5f28221094635c46e788cf116e11744b48b351afd383e637852f12ee35fa75aca6309a6047c75a4d7f924e24446868cb501da23fc48e8d7f1a8531de6c485f6928322b47214f3587de201c66749a5965a106c62282d913493cde40088191d5931866918c9f17ce31845f24c71898a2bb44bb894d1a1a13244ac8f9b18e13dfe49c8a611efd360e6c188d1174a3cdc4688c311e1e2a847c68d7d1e6a16f47224f35978a3e2c7968f351af6319c5ce8bce9b9706d46fb4d8592ee2bb44938ac112262b846c28da71a1a13244ac8f9b1bed369e4938973129a36166d5864e987f0f246758c3f1b03009c69b4d79900232ba737cc2b18d62eb40138dba9b47282c2a78f2f177a0f2418a863b08ea3cfc0148c649af72b844bb891107ea2db42fb864f1af6368c6d28e6f1bee06d46fa4f8b9f1625dc57684a304423c3c5548927158224544898911196a17dc32788cf00aa35e46bd8d811b0a368c6d28da71ae2372c5658e211bee326c7008da91f3a261c429816f128206d463b8f1b1bea383c1fe8f651cde329c1718ce31c0e32ca7c6cb4511a230c47228b33154222047c68bc51f1625dc5768f0f124e2b044898eeb15da2aa44938ac1122a244c48885f70c9e233c02a8dad1af236046c28d871b4a356c6e680871c3e2f044c489870992214c136816f1ae22b2c6fb8e01193625044cf8c7712b225544c7898d1e36333c70783fd1a22382c3c68ca69c17382c5fa4eeb996a343447f84c91f363e746fb8acb1dd635127cec9591e553e6e08b82ad1c3e25b27c6c5bd1c89356e493800f157a35c27c5c3f518ce2e745e74f838c763e0c5634eab87ea37da6c1cc311e713cde6188f371cd62e946188d83173a2f3a704c9271582244c136892f0c9e38846d44c0f89462aca762ca931982334c0fc8add1259360e6188b9f1e1e2aa46928bd117ee2adc4938aa10a6a319c7898f29098a153c5058d8315fa274c58f8bf7156e249c46780551ae2371c5a084a3001e342c6be8aad1786115c4268afb161a37bc31d8d6517023c946b68b2b1f1d360e747896912ee25ec5e28b131b06282c57e89d3163e2fdc5a088ff0946003c6558d7d155a106c7b5884d15f6317431d8bbd171611d46b28b811e4a0f2469f8c6516563b126c1cd431b9e2acc6c188b7002a155c6858bc30432303c10c8b1314162bf44e98b1f15323dac31d8b8b1e4a240c6b68df3027a302c62f4c0f9afa08846558b2d0836254c62e8c0f1526117442b86df1c1226844ca8a951d5636e462988551bb215ac6264eab801a28cc69d8a3119212b1e31d8b8b1e4a34fa747ca0b0a9e131455b8c31124e2b045b68e9b1a1a24bc6be84c9165a25644a98d4515663a3c2ab8bc51a1634547b58bc3158e0c5410c8da917ae25841044f8f99fa3b16681853f18312e7e7958da192e62b9c55b8927098a3684262897315ce2adc48885f70c9e01546bd8da31b8e34c46fd4da19a1a3e444a98ab30aae3452698cd0b1be939ae6188f389f2709b46b84f898cae24a46a6876b19692db6491822112992a865508bd517ee321c6918c31173a2db47c48bcf13ba3c4c7c988d09f132a845ea8bf7190e348c6188b9d179e377c5bb8f891e862a947358aa117aa2fdc6438d231a6230c46d08f29173a2f3c6ef8f43154a319c5b688a50cae23444938f891416153c2de8b9f178a0c541fa897717ae2ac462e821d0eda215459e85f91bee2b645e14e6b85322e92558c0ed083632ba6d0caa117aa2fdc6438d231a6230c45ce8bcf1bbe3d0c5528f8916ee36845ce8bcf18ce2db4091865715422f545fb88d1124e29ac4b98f911c9a25346a08aad16960884076814d159635f45588c5d1cd637f4099825f0eda33b45ad8a8b016229745088f949b430a645d24f9597c6) (q (ReplayFast.packedGroup 6 0x390c6068ca29ebf2fec100854f1ebe328c5828b0d0c6a241c0098bd71b162e245c58df1176a3d6c42a8a4513fe38d452187089847315c6438d231e852ace55c897d124e2b0448984a31dea373c4298e171ab12a365378a5d151a15fc69b83cb0d1e329260acc89133a30545fb4c0d981a004a62bc91318ae348c64385c906da2f9c5f585231ec2322469289271582360c59a89d11566199411a82991f0a158c6378f13154a2fdc7568aed179e29a45378c15152a310c5ec8dd91812283c3768c831c1e308c18a8b8b00262e3c6518c4d087a17fc4c389791f3631046ff8ad515c22b645728b3d080a2fec5d88c390a9e177c7b94ab398ae348c64385c906da2f9c5f58523166a3d846448d251b062acc59a8d23190e32247198d271d6638ac1df8c6f191e3a646088be510ae0e7c607827b1d7d2ace5fb89e314d229bc5538c15154a2a545e78c4317b237646048e5119062adc5598c87191230545378d251bb2320c553852318861bb45078a69152a274459a8f610b920db4295843d194618d4483801318fe363c5c48b811716305c0788d1302d239c46378c9f001e26945fd854f176a056c6a24d1394de321c6448c151866300c5538a2d144e278c2e4836d1d5a344c7b58bfb15ce324c64f825f17a61c22559cd7d0946303c2ab8d0b17622acc756816918de26947b64c23941e3c44620897117f62c645c84c41988236946114ab3981e155c55b84a3124e350c2918c4310ae0e7c63a8ab315ce3bc45fd8cf7189935160138e34934b2bb455b89271582244c4d289711a8635146118e1f131236a2608cc111a4e323c3768a0f13a214ac6518635120e2eee5718ab71a4a37644ce895719a634545a9807b1662377478c8bbb1c69304e6168f789877328c6c0c01317062e2c5da815b1b01303e55b8927181d30fe5a988df187e1bf46ed49579b120ea2559cab71566155c13d8a9312ae3352608c99d1336265c6928a3714ce304274ccab7124e2d2c21e8be50946215c6d780871d7d2f4e5308bd298af360c62b8e989923295c52980789d8f295c529838a98af30c414c8e449d333a647a24f5b8dda283c4e88afd0402153c104846317ae35a431a87e9194537ee57189711bf5392e3448e6899272adc6498d5b0d113a666188f0f15522a8474c8a31146e392a74ccd83186239140538bc515c62bb41df89ef166a2adc7878aa9158224544898a991d323d6c5698c5f08721a246a58c5712f225c47638c0a98af2b8c55b8ee512aa345274cce99155234945508d8315c6315c7948dd904021bb450789d1192225e47398cf7189a2a5461d8c1314c610147018f5d1946251c4838195172239546e18b071976386a74ccc67173a2f3a72fca5314ae2bf42a78f2508c60e2a620caed124e2b044898c409d8f33dc7944f5d969610f47ae8ec699ef153c10086ed141e27442e98b9b171e251c31a8bb504562fa2739c54f0402283c4e88a99191e300c60585d3128e39cc5574c91955234946ec820115da1bb44938ac1122632446d28cf71c02045c72f8f9a99232bb450789271582244c54c8535191e39b46018c3b19363e6c4c38c0b173632426d2caed124e2b044898c9b0b0e0b9c6d28f9b0b46132474c4e7384562ed267bcc8318762cbc5b286e507fa313461c81ad1539315e5718aed156e2aa44938ac1122625c44d28c3b1cda315c620c989099e310262bc9271582244c62b8d611abe350c711826d12d931067cd8e009cdb39b464749a595c62bb44d28ede9c1f0b9c2678c22928f2e2c0098f238dda328a779ca37155d3b160a88b0d1ea9269655b8ac108723d6c6bb4d8391a2360c49b85c906da2f9c5f58523134a348c6438bf71eea29a45d28a951d8a17241b68be717d6348c7798b35190e3d844948c711dea25dc4428c6f10323ab2779c93118ce2cd42e4836d17ce2f9449b8d23190e2fdc5378aa91a4a30546ec8a2b144e2fac2918c431ec22ae44948c711de625bc4b9897712f62fec6378c4d0a9e2c647918a5d09a6047c737863b177a1ecc1e4829718c2251c40c8c6519421a9c2008ead16a6383a762c523188624c4633893717ee29bc5548d25182a37647ba8bd9174a28ac5148a271ec22f3c55c89111252250c2e48e510b2231c4779896f12e625dc4bd8bfb18de31342a78ec514ba24dc5fb854f174a1644537892912863dac76184d3023e18ec5de8bb307920a5c56e8c6519422d4c4608cd31d5a1a244428a909d8b35f42518ef51ae2221416888cf0d121d5c32e8ead195624743918ec516a60cc46208ddb19ee07924d2cf431b05383e5b28cb8928f356c6b88c9f16821f1c5ee4f6589463b34671cdcf00a93b0e5898f5317163b0a638cab912523bcc65a88cf1ae21b645484ef3957224a40ce88ff1de5360e4688d831a46321c7b08c890b920db45f3892717d6148c7ba8ba518e2260449e897f1c72306c7198d2718862f646048ce3187a3d945f38e3313a6148c6218e39127a2f646048c3d163e26744bf8981128e249c5608c87191234940998cb317f6383c57e854f141631bc4408b9515da25dc647863b177a3e0c40084591e4a0a5c4b08dd91c0e31da7b2cbe51eca321c6448d27133a249c4b98eb518ed3d965fd8b190fca16f42a78a0b18de2e544bb8c2b0e7a2cd44408c8f1ef23d92638cd831a46321c2e4836d17ce2fac2918c8917ee) (ReplayFast.packedGroup 6 0x3c6a537cae11572249c488888514de3b9c6e28dc7152e34547c08dfb109624b2773cee71bed29a64938203110a3bd2553cc1919fd29be03988851aa932767798c03191d3e164f68c3113ba3c4c5ce8bce9e9f128c0078f4f1af9394e4f68e531f0a32745378977154d32764f68c311f0a2e745e78e531ec2321c7878aa9124e27745508c9d18e225bc4b9897716ea2f14534814b1626153c1cc89e708ae3d4c4f8863b062a2e2c5eb8d931e323cfc4818ec710aa37cc5e4813d1ad929a66138ef5110a1c3478d4a6f966a31c2553c4f917893e164f68c3113ba3c4c5ce8bce9d2f2e9c6ef4c57956e35027b2c9271ec932766ef8f130b2230f24f6c9ed11a13ab64938eac93db17241b68be717d6148c4f68f75193a2e9462b8f6118623a5c7c28aa718861bb45078a6f14d228ac51389d10cca348c6448aa1166a08d42b18c6f1d4217241b68be717d627b47b08e970a463dd464e8ba5046a31bc59a8c5718623e145538c430dda283c5e78a2d145628a451389e313a219944528b45087a328c31a8907002606545c18b8717122e045c58be3151a2d246308f1115762f447198df712e22fec2a78c7a9d432f947508bfb1632153c5c8863b062a2e2c60e8b8117ae2da46c58d8d1b26004c65185ff071231146818b4b0ac62cd44f18c89106a2aec5e88f1b099a10ac5784d03993e2be45ee8d03005205045818d971e8e288442a8a4f1a1237c2750c8a5024625c45708a951bfa2d9478d8b5b075a3a8454e86231816317a719cd9317ae2cf40da8bb10bbe0b7c78c8bc910a93e162e4836d17ce3e145fb4c9d9d2e27b47b08c310b920db45f38beb18ae2a8464e4b4981f6087423a8b48993b348c2918f611912249c06186570b920db45f38b35193a1f9458c8e3313c6289c5148a2b145a153c5058def0c760c546158c1d17022e1c39e8d2b193a282c58c85230fca153c6f7831517fa18ec5c08a6f145628a451389e3166a348c7b08c89124e20d432b85c906da2d146d18c61188a2aec0768bd1156225dc63788191e6a3c6a695cbe50442128c51e8cad1c9a32d455c8b2d193e25dc5e88c6f083620646228f1b1ef233045a18d2b169200a41c48bdc9c672c643f28afd166a3d844938ac10cae17241b68be717ee38cc58f89d30b7a31bc2a78a0b15da25dc6f78f8312c2355c2648cb49e6b09a42158f35199e376c5a98940993b2cd469185231ec2322449386570b920db45f38c9d166a348c2918927114a195c5f389971336267471c8e3318862dbc2de888117f631bc4b98a951c9a31dc65a8b65193e375c4008221146e39b45f28b9916d532765fb89e3144e28a45158a2d154e310c5fd89731c9a31c46868cb517a22cb420d8b4b044231145f28c6101f632743d94e9798ae17241b68be717d627b47b08c311d2e27442918e43142a080474e8201142a27447198e2b163e3aec5f286ed0a9e10f472f8ca3120e004c5c58bb502b6009c71a4e9d97ee278c5378c4317b23944376854f1d762f9461dc43d1875390e59a85231ec207b42e4836d17ce390c59a89d10a46249c71c8e2b1d66310c75d8c6f17f62f9450786ed0a5610f46518b7d1845390e5fb89e3144e28a45158aa718862f645fd8e5115ce2adc75d8e4d1a2a3e046698be51662376c5a98e431d3a2f8274bc5231eea2e947b0892703da195c2e4836d17ce2cd474b89e3154e2f3c6218bd91ca22adc75d8f9717ca35045e8892f1f22342c4b7897717f62ec47618c6e9d2f2cd469185231ec2195c2e4836d17ce2fdc49e8e391c6638ac6218b1f13d6274c4f78ab71d763a5c5f28c9f1afe097c4b7897312ee2fec6378afd14493b0e2a782191d853056472880b1ad52f465528bdb18113b4e7698d6893db321c6918f43186239144f68f450532321c69189ed1e8a39ac5d28f43186239144e98b1f17a2249c5608c57114a195c59a85bd178a2bb44bb8c151e522bf4505854f1e5e3e0c4b08d5704da360a756c2211969360e45286571a1a35047ce8acb1bed30565708d0d1f3a37da4f6cc871a463d0c6188f0f1cd639144938c571d7635f44f68ba5014e321c6918bc5087a3d0c6188a0f0a5639144e786ed1946004c60b8b8b120e2c7c59a8c231e52153c72f8bb502b6009c6b54c2395c62adc0f689711cd22d4c78e49ed990e348c74b8aad156e249c6a08b411e8630c47228afb163e2f4432b8b3513de27b45cf88ff1e5232d457e8a0b12ee2f14512cf6b0c762b1c6b28b811656289262bc8d118ae308c60a8c871a463d0a611cc231b06158c11a8b350cca315c4988c67179e24dc5548d25157217241b68be717d6148c4938f4318862e746918c6f190e283c3768bf714d229bc7568dd9110a320c5488e0f08722a545fd8b190a9e2e447708c2b1afa1cf41cf8f791dd12a5659c8ae11d513ba65488ee89847315c49b85c906da2f9c5f58523128624c46338d8318462fdc7a18f611886289c5148a2b145a29a45378bd9152a39447af85c906da2f9c5f5852318861bb450789d1126e2fdc5378aa91a4a376455c897d124e2b044898073110a354c5488d4f1c4a303c2008be50a5610f46518907032a2e0c5c48be3151a31344c3854d1de225b465c8975187e2fea7afcead05661bb450789d112862cd40b48c6f1ebe2b8c4e88ab906da2f9c4b889571f0234546698ddb16622d4c5598be50a56))) (q (ReplayFast.packedGroup 6 0x2f945ec899d166a39f463789771d6a3ab2609cc131e5d247648e8d571c42239a671cb9f13da17241b68be714da2fdc468893717d6148c7b78ba5127a3d8467189ed14da2e7c5fb85c906da2f9c4688beb0a46310c71c8ab7126e3dbc5d2893d17a23d846188927130625fc6448aa11b9e2adc4ce893d12e63ad459a8d7e9b9f2fec6e78b13141a2aac4bf898114d6394c6b88e6f165a2cd4350800d18ba3a046d68cac9b9f2f9411084a31b9e22dc22e8b3512d23d92671cc6f12ee39ca6d6cb650cae36b47208087196e32725cfc8d1190e348c7358c31173e2e946718f2d13da321c6918e6b1862244c5cf8ba5141e27447668bc519c60e647878aa9122a25145358aa114d22ccc787894513ba25c45ce8bcf1e2639e47738a6f1afa283c295839913a210f465186351552109c4f88c8f1e32375a534cf8b0402153c61d8c27181e352453484271e353cb60e48e9698b72cd42138e6910ae323a5cfcc871a463b345e2897719c627745cf8f131e1a2f3a766cc871a4639ac6718ecd13da321c6918c3119c62a8462d8f2d07323c3c55489270b2231c44b98f8b1ca6309c77a88850e1a3c6a796c4f91d2d316e6438d2319c627747898f0d179d3b360858ba49ae3297408f84d3142e2eb45de82971dde29ec6524b9f870e31c27c5cb9d16e93a5e74b8c3c9e5706d47954f298a9e30ea671c8d113da321c6918f43186239147358ce3174a29ac5508f29190e348c7358ce3174a30c47a18e451f1623446438b9f184e128c6918e6b1226338c5d28c311e8639147878927122a245c55b8c0f1ae2373c2ab8867023a3b346fd8df51a962cd46854ecd990e348c0538bc49f170a647a24f299e523e2c64389cf1a4630c43768a0f0402153c61d8c27014e2f147878aa9156e303c2ab8db69f170a647a24db7966a0efc73488571e352c1e24f8d0b1a63253c6464b9f990e348c7358ce3174a30c47a18e45173e27b46438d2311a239ac6718ba51862283c29586ed1e8639144e7843d1946249c48b8ab7014e2f144b88b9d179e319c3c989eb13de34c43c98aed0c6a2da40098c871a4630c44938ac1122629ac5a0800f04da2ab47cd8f991dca2c1c5818939167a06d46db8bc311b221a44f24d319ae2219c08e86891a6237ea5cfc2991e893176400814d18b9338e6438ce3184e348c7a18c31173e3d147c586571d9a2f144bb8b6d18ce2e745e74f8b91a227b46438d231e8630c45cf8f4519c6309c5508ecd178a3e2c62d8f2d1e7a35ec6338b9d179d31766058c9c9d9b16f47224b9f91a2321c6718c270946348c4f68c31124e24544898f43156e303c6b888cf173e3ca4766854f0aae08847878471141a2c4c6a48f0f14da13146858cad17862cb420d895318ba2a4c3b6833110aa2fcc39a80910f6e325c6834ecd978a25dc2978ecc99c7321c6918f4319c63e347a24ce3990e348c6188ce3173a2f3a671cc6711a22adc6438d2313da30c478789271b423ca46718a0b0a9e13142388f6b1626394c18a8b8b165a26fc10e8b69120631746f98a7901da341c6568bc300aa371c6854ce3978a2bb44bb8e0919c63a3a729ca0b0a9e11c47b58b13062a2e2c5eb890310aa29ec6f949ed91a227b42e4836d17ce2fac2918e531a46321c7ba8ef3174a279c5fb8c4317b224dc4a28c2313da17241b68be717d6148c7298d23190e3dd47798ba513ce2fdc6218bd9126e251478a89ed0b920db45f38beb0a46394c6918c871eea3bcc5d289e717ee3d846448aa10732283c29589d1087a328c0098c17171618d46c98bd7120e148c6218e39166a109c4f889f302163c646488c6f1e362eec5fd854f176a215479f84d317913c560e48f1498472f9461184a3133a249c55b8d891a85308e0e48f149777249c6118bba9de727b42e4836d17ce2fac29189e71ca6348c6438bf718862f6471c898312fe24dc4c08f61124e25145508ef312d225bc4b9897717f631bc7bb8f15156e363c0a58b130a9e0e646438c8906da115c7b5831517162cd44f8870d17ae365c78c8f3f12062abc42a8b430dfa31146f9880116ba376c5b28ca911be33546e9827a9b1f36bc5f24ef393da279c7298d23190e2fdc55085c906da2f9c5f5852318862f647b08ef31b1e31ba6d7c221094636bc31f845c9f272ca46f34e7395da249c5608913156e39cc2fb864f119e387c7c98da89b1f267449b8d23124e251475a8e731e2a2a5c6438c890f863c6a54bc80108b232d2739cab70a5e35fa779c5c906da2f9c5f5852313ce348c6438bf718862f6449b89451f0a13e478a4ab38e4632827c2cab713ce348c6438bf7133a251475a8b351afd394e4f68aa118623c3c7b08aa9190e394c7c28b9d179e377c5598ef31566394c4f68c31141e27445ce84070a5610f46518635002606545eb8b8b02162f144b88b750a9e3b1c5da815b004e2902779cc2702162f144b8897916ea072461e8ebb14d2109c7798e729567394c4f68c311f0a2e745e78f61190e25145598e5313da30c450789d11f0a2e745e78ddf080e3c3c7b08aa10a5610f46518635002606545eb8b8b02162f1454b8407141e14ac4e8843d1946004c60b8907170218d44a281c91b1e2ae45548927187a39e45378f1b1e9e39c46e78aad0d4e355254bcb750a9e2ed4763815b004e2902559cc2702162f140e48e7915653b9e5548a69084e) (q (ReplayFast.packedGroup 6 0x355c48f8e2115de351a7c2c9ed1816353c4bf8c55145e2f326a8cc0b1a9e25fa6d8cee117c939f636c88ff196d387e6058e1f1a9f26644c98a6716e5387e4da899b12fe2b5c1b68be717d528fe51f8a3b18a936a64c38acb125236a470f85931cfa353a6d4c929130e2b2c5648da91b6235442998e7d833a32fa6acce171ab13b5e6eb8b2314c608341f88ed70c761d142548cdf19ba0a8439c8c3d1bbe2fec73f8e8d188d2a2e5bb8ba499d3377c61e4db3982e36cc20b8ce89baf2c7458d8c3d17f6377a54cc12315322732511ca99139b27b470cca311d13376c7448c0094ab2ba403d8c7497132e5c5da4f238a563c8a6b1cd63171229543844f8f8f66096c7c74bef93da28dc5178bcd17de2aac6ed4b4d91b20a346de4da38fca368a4fcc98b1aed2a765978b5f15392a5e4bb8923152d39de50882d91ced3af610c8b1b1d79393e4bb84cf1c9d2b0e56189f89c3b264470e49db93b626d45a649d993b2386252aca55139a288a62acc551516375a600cc551802375a4bfca8b0a69376e6008534955b376c5564b7d941e2df25fbc2d917ed30a659c8c2898d3286c6344e5f9416397a7b3ca111ecd3b8650a8ee09563248c5584f41961e3d027a4c1b51e913ade2628eb697432d145d04b9b942e2e6a4c1c3ad15513a564bd8e949e5314bc7944f6b94163daa777ca171ddd39fe5058e7e972328545c84edd9dba188a62bc92118ad296e3388a5a9ccb25c47324e29942638a272bc9b31cad300e3348d4c9e073c0c67c4ea79d4e2dda7cdcad71f362fba518c9ed146228dc7484e879d0e3c4c6218bfa9d0f24c46218bfb18cd2f561b68c9e98ab31544f6c9b513d9246e4818a9f19b93a365058b0d1d193c3e4588f0e9db3053465e4f2194ba3284790811f1db1247e48f891b1aad3a9660286e10ce23a92563cbd5158d2fc65ea85c917e23a1c6ea4bef97aa2fba605cc0b180527a65ea89e89a5b2f546964a7197aa29c269dcbd51a7534fe5ea8d3e9a7b2f5469e4d9b97aa366a6b6cbd51ad934be5ea8d2e9acf2f546b34ad797aa2b5a619cc33180539ce5ea8472947b249c51e491795c225c46fe4c5b8406389a724cc0318663b246058edb15113bee5748efa9dbb3b7409e807d1c913c2e76d8f0b1a4f188c54c81231df62a245ddc995133238ba5eac9b517a93ca64bb89210cae315c47f8cb49e3715fc6f34e8b92723a2a7accb1b164a3d6274ac92105ba32d2559ca5d15653bde57587e71ded2f565ea89ec954308646f9493d927a337262cc6f10ab231e25eacbd518b138fe55b8d4096fb14ac3768ceb16fa328a787cb191bd5313e5b88be495e72af40078af30f32313a523cab715d63bda5b3cb67148e3372554c9751bf9321e50782010a9e2ed2617ca3b146a3a42740ca0d1d0136ce6d98c2f17bb30645ee4a3996ee24dc5e78dde9c8b3d0c6188e44991326d453689ec98070d746018a37191228e44f68dd718a9300e6448a3913da300c62a4c899912321c6918aa91c6f38dc7874aef922a23425fbca0d14ba15ac5fb4a7f94fe2bba49ecde709513dbe3a18be4926f2e745f58c6e97a3270c7b0ccf10fb633aa5fbcec918d12e7e79c8c67098a2e92536cc811baa3e6e5178c369a1f24a455c8a3c93db26cc4f64c219842343a7c4c977124e2ae41c38f889d63229432b897715da249c7048eb118c725dc1fa8c629d6b25dc57689271582244c5708eb5129a343426489591f3637da7c4cf891a8127b62e4836d17ce27b45368b9f17ee23445f58f6117a224dc2918f6f127a2e940858c6f18862f640e48e3f084e2cd471c8a0f13a2101c6188c8914d62a8474a8be50a5610f46518635120e004c60b8f1b1e522fea78dcbbb1e353a5655b89271d2a303c693855718b524f64f68bd114da2e7c5fb85c906da2f9c4688beb0a46310c5ec8927158232244ce893d1ec2245c5508b351ce627b45368b9f17ee17241b68be711a22fac2918c4317b22f4471c83991ec230c4493898312fe39f471f8ab71f0a2fec729898117ca25a46d74e7398de25dc7398e3f0f863ad44bb8aed127e24f454b8cb51a1a327407684c9123a39027c2cb9f11a22f447b08c3112e63e127b2c1511e5d26065e889f3166a17241b68be713da29b45cf8bf711a22fac2918c4317b23d846188927155625fc4c08c8914d62a8473e8b130e1a284c71f8ab71eca2f947378d71001a31746f98dad19692f465cf85c906da2f9c4f68a6d17ee2fac291893d126e2f446718e2b0b920db45f389ed14da2e7c5fb88d1156e338c5f58523188638e450789370dda24f45e889cf1ec230c45358c891a4a37645508eb318de36dc7b085c906da2f9c7598c6f0a4624f449b8bd1077e27bc4f58b35156e2ccc50786ed139e348c4ce8c891672255c78d8e431cd23a646ad807b10ae327c6ee8be504be2c9c2958f99194536de5fd82010a9e30ec5f28c0f0aae36da715c2991c55356e55b8d5b01c6392a671cb9f0b920db45f389ed14da2fdc4688beb0a4624f449b8bd11ede310c7b08c311a46322448b8aa1174a338c7158dcf0a46310c71c8bd9124e2b045358d251bb22aac4ce897f127e260459a8e7d110231bc57689771836249c560899d127e24f475a8cb3196a343469380ed0992247260dcbfb1632282c2a78d711e5e31745de8cb5052e195c2fb8e411836387c7038c9c9b9f) (ReplayFast.packedGroup 6 0x2d3e518863b185618e466e8a05041a35b2563c80b11ca3a4275ec5d3177124be7cd836d17ce288c4588c5d9d722f92645ca2304aa263c4c5800f08563482556ca231e26395c3e18a6d166a3a8a5a1c9ed123a2d0c5e288d11582288c5768f1715c63a5c56c8bc30bbe2b847c581510fca2ab46458a0b1e620c546158b690e7a3c0c67c82d718b92d0e48e8b9d179e30bc4f6891d173a2f3c6ef8f3911a2288c0f68657187a2d0c4a2892f123a2e745e78b431262029c789492f974a2e7c62b8d0b1b422f0c4978f8b12f63af468e495792fa3c5a660cda9133226542ce853b1d3d2c1e51185d503da26444c68b06968727b448e8b9d179e319c08589ed123a2e745e788d11f2e288a556ca2315aa2c5c78b8aed1789322e4938f9b06da288c2e18113191635026dbc9ed123a2e745e78ddf1f360db451185770cae26344c78ab7157a2ae474b8f13177e2c746db8b1d133226546d48a230aee3e6c4c6898f16062c9c5918b2516d63a445b788d902e2138463c8b5300920a845568a6d07de2d445fc8b43166206346de8bc3045e17e478f4db799be33743718b530542170c0898aad14da327c1f78c2717f20e7c4a5895319562602759cb251d2133365ff8999132a36a41c4853104822dbc5b58b231c2637a41e58e9097ff120c1d88e909a3b28c462a897f145e2f32609c07d027a3a7a734cb1101de337a4e5c9cb138e35a2519c7531941390e4d789b11a592a2e6ef893515153aae56c81b51d552cb65968dd51c722b5c1b68be7136627744688c671bbe24840f686571d62390c3688881187a2adc62b84c51d76342c64588ff19562f945e68eb712a62f1448e8b531a2a3e2c5e18ad5043228ca596ce3915ae0db44d988d11bbe277463389211d6239347218b2d109a322c64f8c571a4639a461e4b2d936627744688c670daa195c49088011956256c4a6896f1d6238e456b8ddf106a2cb45b28e7d19aa315c61e8c7d06da2f9c5f58c12965b23444908e3915ae26cc4ee8c670daa195c7588801129a25bc655895b165a2344726836d106a298c1c28d1d1a822d0473e8c8b0db22d945958afb199e2ffc5a98ccc965b106c4a98b2d06da2f9c5f58ddf106a3acc6db88d11c722b5c1b68be717d626cc6ef8b530e6e330455b895699832f9c4688d411d722d046458be5179a2f1448e8a6112723e2c6d48cfd16263d642098c6d18963a026dbce7d18ae255a759c9d311a239345f38beb1366377c58f8835018607b46678a930db230f47598db7178a31bc6918be51f16327c6228cc119862bf42a78e5f16321f945a18b5b1e5e399c31d831518562ef45638d6517ae1cf43b68029169e21546b58a811a7139a62de8bc49c872afc57d8c8b1a81255e61e8db718272f146378d2317ca3e2c2a78b190fca304a6dbc9dd18f93ace4d98ddf187a27743d98c2b18fa31bc7988f8a999b03d467e4d1d86da2f9c4d988d11bbe2adc61e8d1d070a0db45f3854f16321f942de8b95178a18ec6158d2317ca1cf464f8f791656333466a4d1d96ea16f449b4ccd96ca24fa6f1c0671bc525465f38d2317ca327c44f8ba0948701ec6624a339272284c519800d0c6230ac5c08cfd14862eb265cccb912a23332502ccdd14f2340268dcd1b140a34726ecc3bf1749349658b8e809ef735945c08f7a9c570bb450b8ca099c731bc74b4dad8456285c1e58d1898bb2bdc7224d71926e2dd2617cb3309f231f26c0c9b51b0127b661789ec987726d461d4e45936a3912536ca6d13d9390653689ec947326d451c4937936a24da60ac9b5182933de4da8cf69cd726d47354e6f936a39ba7a1c9b51e853d164da8f449e1b26d47864c81990227b26eacdd513d92fae4da8bea9a6f26d469b4be9936a2fa26b5c9b51ad536ee4da8dba948326d45204bcd979a27b248ec9b518612f164da8bc4993b2be474580670f6633f249fca631c352c265ce8bcf177d27664ec8b089b5f2d4c46f8d01050232524b4c773192926065bb8c3d05322e92733ca0b0fca399a5bdc20104562e3c5bd8c86923f115c5da4f419082379a7c9ca630afe3e4a70ac11f14ba09046524ed795322b846fe4f1b94c22c9478d4993823e3d9a6f1ca611272378a784c15b1801387e54c891699db26d469188d11f360db45f38beb0a4613146d08ab7180e36e432b81ed18ae3aec7948d0b125e23fc5f2896f12f632ac6768b2d083626ec22b8c4516ea3b1c49b8e1f136a23445f38beb0a4613145068ab70cae07b462b8d0b11fe2ecc5d88cab05be3c2270fcbb310aa126462a4ced898a234432b8c57168223fc75b8cab16a6106c62280fb08ea33b2784cb2d08363c2442a4a3f9572080c7514f9b9d123e6a70cce1913d93a264f68a3115563a225f6c9b5133a310c7cd8bec9f2f377c5df8b77187a3e5c5d24bed97da148a6d4c623139924a64da8936926b109c1df8e569c8f391c4f64e919d2227b27c2cba513663a9a564cc0b12fe2aac56b4bdb97b63a9a4d6cdff135a229451149ad93da26b426e8405167a266c5768edf19362b245658ae315ca288c7c289351d4624a46d48abb1a9a302c51f8b551a9e25fc56b8dd506da387c2918bcd136a310c4cc8993134629845b98a8916463b5c76a8e1517fe23946cf80f516ea2fec5ce8bb11bbe30c461e8d2305423d0464f8b011c793e164cd8f85124e23427c2cf85130e))))) (q (q (q (ReplayFast.packedGroup 6 0x32224edc9db0a022d345f249db95f630ac51185771f3627b44c6898f1d1a0b7c2fc8e991a0e319c59887b7192a3dec5fc80d707de29b2699cbb31dfe35c45818c2b168634cc5a98eff19be12a46b289db1f360db45a18d23193e05fc5fe80071b3e2ab44dc8f9b13da05444e089c51d3233cc6ef8c950e9630f24dcc5f91f3627b468389b90f6e37b464a8e990e9633a2699cf9b06da348c64f88d1144609544c7898b1cba3142684cd3f13cb0e1449f4b4d9d72288a581cb431a463e6c1b68da9133226545818b2716462c9464f8b6b1d222dbc378805f169a2d4c63c80071b3e27946848a83138636f25a6c8d11f360db45f38f0717ca05c45a64d71946208bc6b88b0316462c9469d8e9101de017c2fc89e49ae318e45d98eff1cfe2d0c6918f9b06da288c12a8a31131e262c66e8cdf1cd22d4c3788d3b1d22297c7098b5500de33266648c9e9dff23445608aad16863e6c1b68be71446048c4f68bff158e356c68e8e9917ca377c61e8cf11dfe35c25d9ce7f163e2c5c6608bb315fa2b1c5098eb30c7630ac00686391be627ac699800d198228c45918d251a7534ce66f8d3308a227625d9cbed13da2ecc73f88d115822ab45a18a23024607b44f68f6f1cfe330458b88d115822d0c6918f9b06da2f9c5f585231446048c7b489691676250c46889151226244451181ed133a2b9c6e288d114462b045738f17024625946fe8b5b19822c5c0f68c7516a634f45504dc59a96371459a8f4c92d3250c4f68aad17da2f6471d8de11ade288c32b80a7174a3a6c3508c889ed32ec456d8f1712ca25ac6fe8d4116b62d042518e4d17ca327c593850115f621345bf4f6f979e377c6338b77187a2b9c63a8f1716a625946fe8b5b1ede301c62780a717493dbe6608b171462003431c8cdd1646349469d4bb397f6319c55689ed17da2fec6ef8c3d16ea330458b88d11f360db45f38beb0a462c1c5d88bb315420b7c4818c971ede2d4c5908a6d01b62d0c6918f9b06da2f9c5f58523144607b45498f6912d13dbe4688b431f360db45f38a231bba356c75d8be49bbb330458b8d3d15412c1e56e8b0696ff33745bf8cfc9d3725cc4008e9a9cff23445608915122626c44d78aad16863e6c1b68be717d6148c5f68bd91446048c0f689ed133a394472b8e431a5e33c45e78c2b1b8224dc6608eb317f62b9c78b896512d625f471f8e731e962c1c63a8be517622d4c62c4eb3962e2b1c5098bac954328345504c599ab62c4466e8c591d6534f6588890318962a7c69e4cf194462bb45718f1698bb2b1c5888cc1141a2de2783ca2304aa263c4c58f0696432d4c5a18d231f360db45f38a2304aa263c4c58647085a327c7838be496f308645bc492998562ef44944aad9686348c7cd836d17ce288c12a898f13162ab45a985c302262f9464f8c51061e23426e7cdcf14d935fe14c8ba4955b2ab44ee89ed1afe2b1c72d8b43155a23446918f9b06da2c8464f8c8b1d4d35fe6bf8b43155a234462e8af7163a348c7cd836d17ce288c2bb898d131e33c45a18aad1cfe23447cd836d17ce288c32b8ddd17fe356c68e8be517560a645d24cf199f227bc4408b31138622b45368c9519160fbc64f8bf9164e3de47bd8be5054a356c12f8cf09aff319c2de8e989bbb0b546e081450e7a2d0c55688d115ee2c746918f9b06da22045368c8b193e2c9c4268e8b1ef637746804e7f91a227b45bb8ddf1f360db455685bd1d3222045368b431a46322c64f8b211cfd3a9e4408c88925318e469e4aad97da2f644f68aad12522ddc7538ddf09f23a62494caad1f360db45f3892909f235fc49488d114462ab427c8e991e2624942268b1d1686348c7cd836d17ce195c7b78d2111a13dbe64f8af9166a1f0c0e48a6d174a25dc6e78cf9196a3d047b74d7f926e2dd446889451446195c59a81c9174a25cc6bf4dcf9f360db45f38a230cae04cc7b78cb49d332fb47cd836d17ce2f3c5fd8e99126d392e59382d51b8205145188cdd1a0228141408d6d1f3329dc7bd4f41964e0b546e081451462356c66e8d01140a35b453a8a771e823dec6eec40d1d21356e30885591d2131767cd836d17ce288c0998c5c92532ab47cd836d17ce2fac2918a230cae27b472b8e87179e3a6449488d1046a2e944b98921166a206465a880114d9313e4af8a231e2e25ac4b288d11f360db45f381230cae37f46a0894d16b62d045a581ab189d3a664af8a2315da2b8478b4d31944617544c8898d129634c2497ca230baa26444c6895912a63232524cb03164a19547488a4913c934f65188cdd18f22c8c0778d3c993b201c5a08c50964330ac31c863b158e2bf458e8a31164e2be45904aad955a2342590ccdd1a0228146b68b2114ee27641408f7a9cff2c9c5638b1d146239fc7488a611d16019c64e8de50c72162c5028d9a9503248c36a8d78955b2fb45ec8a2313da2ab47538e63166a1f0c5a74aad955a2f3c5408b43125e2b1c57e8b1d1a463e6c1b68a311916327c5938af9141637ac31d8c2b0e7a18e467c8cdd140a275c4f88d6d1a5a2c8453a89ca950332245a18ac1158e2c747cd836d17ce2fac2918a230cae28c459a88190ac624dc5d28aed12ee3c5c7568ad917ca2a045d84b4f9d4629b2690ca2304aa263c4c5800f0d4e3482540ca810c7630ac5a7863916462c946b68e9104ea3162540cac71d19) (q (ReplayFast.packedGroup 6 0x24dc54b8a6c972723445568f0113da2fb45ec8de112322adc55c8e97187a35bc5518e3b1bbe2e4c6448aad15963e6c1b68be717d6288c452865718ba31bc63183bf17492e4e5938b5116222ab45658f9b06da2f9c5f5852317da288c45281230cae31746378c6304d62e4c5d28b3d109a0b7c50786ed19f62ef46ce8e5504122fec75489ff122e2d943728b5b1d7a347267dcb2716a22c445568acb157e3e6c1b68be717d6148c51188a5107a104c0038cfd19f6019c60c8e9105022d9c6808b65158e3aa262ecb51155a2b2c5f68a23024631746ee8bfb16b62ffc6fe89751a392ece4f6891d1d2e2adc4684b51955a2d445d98f0116a22ab47cd836d17ee327c55e88d097ef2ab45658a23114a195c4f68d23123a3ce45ce88d1179e24645df8f130b7a2f14631829917493c067808ab711a13c067cd836d13da234474b8abd1e012ece55c88d09e033c0448e4b5196a62ab456589ed17da2f646f08f9b06da2f9c5118577024626344c781130c8e14043f98a6d11a2246455b8ab91d2e30f46b78e3b123a377c6918be5179e32544ae83ef17f22d444a581f9188a2e4c49b8bb316222d8c6d4821917ed2ece68e898318ba2fea5c9cbed1446229432b8a3113da37dc6318b9312e22e9468e8cf717f525765118577131a263c4aa895d17f12ab655688d115822ecc4a28b211a7a0b5c4948cf118563974536831516d218ec5d98aad11a22b044a28b211a7a0d447468151158e3bfc5a18d231f360db451182551462263c4c58d0719321f4c1b98a7905021bc45808d6d192a3a4453b8a751ef6379c64e8c9e925333c418a8b690c762ecc55688d1158225145908d3d06a23a340a88ac71dfe2d0c6918f9b06da288c12a8a31131e262c4948aad11a22b045d9894516420b5c69e492992522d4c68381eb0de203bc7488d6d14be386c6648de699e33a345638e5a9a7b3e6c1b68be717d6148c5f68bd9144627b469e8f9b06da2f9c5f58a2313da33c449b8c6f179e2f0c5df8add12ad34f674b8c3d1c7631bc6ef897d179e3c5c56c8bb096433a3477f8bb31982284c7598c2b001a27cc6f94e8d9dfe2ecc4a289dd11a22b0448a8913155a2d0c69189ed17da2f646f08f9b06da2f9c5118123133a3a346608b2117f634f45518d4b15ce2b4c4b28dfd16b62d347268a0d02962f9464f8df3164e140448d4d3d97da2c845fd8bcf155a23445608bb3128a3a346608eff1f360db45f38beb0a46288c4be8f1715b62ec469e8aad11a22b045d989451d1a2c845e78f9b06da2f9c5f5852317da2fec511897d1e2e2b6c5d8854706a224946608eff1686348c0918b5b17fe356c68e8be512ea38346a08b3715422d0418786311206327c6b28b81192e2c9c78f8d0716022a9a69ecaa11dfe2d0c6918f9b06da288c12a8a31131e262c006863112060c2c69e8b03153e2d4c66f8e690de2366c7488a5f1c3637a4664cb5500ca3322590caad11a22b045d989451d1a330477f8b431a463e6c1b68be717d6148c51189ed1bbe2efc61e897d124a3c5c5738add16ea2ec41a88547154218c44818b211aca2e0464b8d5b14922f946a082df1e3e2d041878d0716022a9c64f4b2191a2249477f8a23146200343188903061634f45818a9f1642337c7348a6d0de2366c0398e9114be3c146a64aa782420a045534e8d9f360db45f38a2313da3a646ef8bbf187a25f46788f17126e2b9c5ba4eff976625144688ac1144627b456a8b1716363c5c74c897d177d2ece4688aad17663bfc5888b1b1d193bfe5d98eff11a22b045a18f9b06da2f9c511812303da27b46b88e7f19e224dc51c8bcf18ce396c5ba8daf15ce301c78b8c7512ca25ac5a98e3f189e2d047a58ba517ca10f45b84e7f9ae22ecc77f8aad13da30f46ef8e5b1d3135c66b88bb31cfe2c7c4688ac1155a3e6c1b68be717d6288c4f6863b18562e2c07880131cba249c7698e7f1f360db45a18d23176635c46158e5d14da342464f8afb164e18e431d8eff163e23445608be7144628c46788ebb1b5e2f9457e850113b228146808d3b05023e62769ce97187a31bc6ef8aed1d322bf44e98a0b19b21bb41008b8f194634743f4898712f23b4a6d7c9ed17663e6c1b68be7126e2f3c6338aad17d631bc74b8b431a4635c472e8a6d1a12327c59386391dfe234451181ed1d1a2dd46d78ae718e9342664588d09cbb28c413a820d1a7535c65d98eff1cfe2c7c4688aad1686348c7cd836d144609544c7898b1ae23a3457e8e5d155a23445d98d711d1a3bfc5a18d231f360db45f38da9133226545938b23164a327c5b58e9116de1d1c68484e111a22d0c7cd836d17ce30ac5de863918f22d4c7838be5051a34e2684cd0918d62f9272ece5b0c7630ac4ec863915f6337464f8e5d16a6314269cc1711a713a365608f9b06da2f9c5f589ed1d32377c6338c3d19e231bc5838bc29a132d344684d7197663bfc4688aad1686348c7cd8da9133226546b88c2b1606342414086f101de32547488b6f16d6297c6f48b411a463e6c1b68be7144609544f6898f13163a345a68e9917ca377c4208c3d193e1d2c6284d0997663bfc6b88b031cfe28c466f84a9153e34245d98eff1ae22c0c66f80071b3e12a473f88d1155a2d0c6918f9b06da2f9c69989db18562d4c57d8f9b13da3a3416f85f91d32341c6ef87b7187a32547bd88df01ae) (ReplayFast.packedGroup 6 0x3a645c98da9155a2eec572896f144622944a48e0101ca284468e4b939c4e253c0728a111a39330666088d115822e4a660c8d1141636a45568bbb15ca2fb44e689ed19822bb46d48aad17762b945118ac11e2e24644b788a50cae253c63180e5174a287468e4cc1977e2fec6938a111a393a0e7cd836d17ce24dc7418da9155a2eec57489cd1a4e284468e4e8394162dd2588c97d17272ae478b4aad9f360db45f38beb13da2ab455f8b9311a22adc55e8b1109523a0c6608a01140636746918c9f164e276458b8b1d19c536766608e83141a2f12660ccc11d0636745888007189612a455688d115722adc48c8913136226bc4958acf15a23e6c1b68be717d6288c51889ed133a2ffc68e89871aae38846a389451ace3c044d889af162212a44688913155a2ae44ce892b159e36745688919144633045ff8d1d130e355c7108d47128a359c2de8e831b3a2ab44688ab912322e4c5658f9b06da2f9c5f58a230cae31bc5548bc29e033c0474b8b27109a31bc49f8d251ad933067418d9d155a234455c8ab717263e6c1b68be717d627b4660893718de28e45e78e9717862efc6ad8f129d07367455688d1157224644898acb12562b3c5688a23114a26747418e9f1b3a2c442548aad11a22ae455b8919122626c44d78acb12562b3c56889ed17da2f646f08a23114a195c4ce89871aae38846a38945129e318c6b386e51bb13a7e5088d1c9d073a0c5b28e9f129e34746a4898712d93a0e6ce8b1109522ab44688ab9156e246448989b1135e2b2c4958acf15a227b45f68bd91bc2288c4528657133a2ffc68e89871aae38846a38945129e318c6b386e51bb125b6712896c9bb332247418dd897ff2ffc5888639176e33326cecb110c722edc4b78d9d12de2c440038c4b0c7230ac2548aad11a22adc4d889af13da2fb45ec8de1162e33047598df313e6359c63e85bd014e2fec6b78db69b3b36744bc8d1d17fe3a7c6664d9d962212a455688d115722af455b8b93157e3e6c1b68be717d627b45e2893718de348c5e78e97193e3c4c58e8b27163e36744ec897315fa2dd2666ca5d1a3233346504db792e62e92588caad11a22ae455b8f9b06da2f9c5f589ed162234746db8cc1158e25e44bd893718de28e45d28bcf1d2e0a647894ac793da2ab44688ab71b6e33045b28ab912322e4c5658f9b06da2f9c5f58a23114a195c5638bcf1bbe2efc61e894f18de2f0c554c92f1a6234346ce494f929e38026adcaad11a224645658a230cae24bc6988d0d05322e92563cdb719822d945888d1d155a234455c891912262e4c565892b159e2b447cd836d17ce2fac2918a23114a26745d889371c02261c6988d571c42351a6dbcb111a3a2ab45658f9b06da2f9c51181231b6e2d6c5638d5b15522dd45ce891d17ca36dc5638b111a3a2ab44688ab9156e2b2c5f68a230246195c4f6898317f6377c5df8f1316ee30f45d58299174936de5888d1d155a234455c8ab717262b2c7cd836d17ce2fac2918bed17b2288c45289ed1b6e2c9c5a88bb31c7630f46918ddf179e2ec44c88d3119ba2c5c58d8c491b9624da6dbcaad11a22af47cd836d193e348c6db4b11955a234455e8f9b06da2c4474f8bff155a234455c8ab717262b2c7cd836d17ce2fac2918bed17b2288c45289ed164e2d445d98e3b187a348c6ef8bcf176234c44c88cdd162e375c49b89711b952c4664f8d23162126465568acb144617547cd8991131a2d4c3f98c95031a25746464b119d3e2ffc5568db711a12d4658e811319b93a7e6d48999132a19c43708e9e929f253c6fc4b9397262d445888aad157e177c67d8ac70fca054467c8c2d1bd933ee55688d1157a24645c985df19f62d445888acb157e3e6c1b68a23024636a44cc899517fa348c64f8b2718ba31644b98dfd16b633745028e4b16de33e45b58b35041a373a62cc8d1157224645658bed1f360db45f38a23114a195c4f68bfb16ea2efc6318c2f126d317655688d117fa2ae45c98bed13da31747cd836d155a234455e8d23193e2c9c55c8cfb17262d445888acb17ce288c0918c59164e2ab467d8b5116222b2c51188a50246245c4b88b5b19ba2d9459a8e0098b336746608c5919ba2f945ff89831a3931765fd8ddf1e262ddc14c8ba49b3b3e6c1b68be713da24dc51c8bcf174a0a647894bfd955a234455c8b9313da24747358b9d1f162f3c7898bfd155a234455c891d173a2f3c78989ed177e2e4c51186571d3622046444bfd85322e9267dcb9316a22c445568abf1f360db4511865713da001c5ef8cfb17fa33e46ce8b3511a231743f28133157a327c6918c27123a39ac5e28f8b174a25c47564bfd8bbe2e4a67dcb930bbe33ec5ff8d1d1ab62b1c593817f17fa12a40038bdf1b3e2e4c5a88b11155a2b2c55f8f9b06da2f9c51188a5024628c467c8d9d166a26bc4d888d118ba26f44dd8a9713de3dec1408cf51a0e2a1459e8d6d13ca2d947018bc5126e2f944c18b7499f72c9c0bf8d9117fa001c5ef8d9f095218e45c98b5116222ab455f8e8b1d221bc467d8c19007e33e46ce83ab137626bc4d888d11b7a33d46838a97150627dc440849916ad30665c08d651ef630642238cfe9b3b041467c4cfb800e312c5888cc1154131766e089af136216f427c8d2e952f2ae46e08bed17b23e6c1b68be71446195c4f68f131cc634bc5e78ba50f86))) (q (ReplayFast.packedGroup 6 0x3ae414c8ba493032dd474d89809d73200465549499f360db45f389ed1b523be449b8bcf11a22f146918beb18de3a0c5568bbb1446252456a8ae915d62b7c5ba8e9717863ae44988c67089a1f940a88f2f18561cf46908c9f15f233e40e88b35169d3ae64f68f9b06da2f9c5f58ef918de36a45568bbb12922bac74b8937179e377c5528ad515ee2b7c5e185df15d22dd43f281511d063cbc615873d110229b467c88d1178a348c511825515e6327c3e38eb917c92526511894916b63e6c1b68be71df224dc4688ac11e2e25945e28123133237f45f28b7502b6009c74849499f360db45f38ef9178a25245f2899991a23ae4511494993da3e6c1b68be717d63be463789491d2e266468e88d11582288c78b8bc51a4625ac3e38711193e322c536496b9df225f40998f9b06da2f9c49b8bcf13da2efc4b58965147223447418a230cae35045a08a5516960f6c4a68ba494ab33bc52a8ef912fa04cc7cd836d17ce24dc5e789ed177e377c5528a391d06288c32b8cef0162301c5f18d1b1afe28c442c87ef1a7535fe5368e9b1afd29561e48b75177a3c3a4a4c9991a3a3e6c1b68be71b523be449b8bcf13da23445608a231e2e25f45df8ddf154a25ac5e28d231d062ab45dd81ed146225245f28a551f360db45f38ef9126e2f3c4f688d11582288c78b897d177e07b44ca8c7494ab2dd452a8e3f191231d45a0889f16a609cc5b88c9f054a02c46038afb01ae2f8c7c78d1b14e621646b649499b522ab45dd8a2303da0e3463a49999f360db45f389ed1b523be449b88d11582288c78b897d17d631bc5e28aad17760c5c4c6898b133227b47cd836d17ce36a477c8937179e377c5528aad177626345118317131625246638ce50e6e220464449999d2e26645f28d2716ea265466382eb1989349e5568d27139926567cd836d17ce3be449b8bcf13da25f45df8beb18de26545868b071785265677c84571f362f146918da9155a2eec1b68273193e01ec64489ed1d0628c45d68e6f177a096c3d983c91ce126666d48aad1776288c18b898d13160e3443b8cc692932bdc77c8bc51a463e6c1b68be71b5224dc7418aad1776288c18b8a3113da26344c5809905d621dc5ba8cc517ca1f9458c8b531cde1cf467c8881115a29b43038c949df336a45568bbb13da2fb45ec8a23114a2b9477c894913da3be45bb8ddf1b522ab45dd8ae515da3a0c4cc899517da2f646f08a2318b632245be896312e23c5c5fd8cc117421c8c6b78b191d4e346c6398ee296fb27b477c8b771bbe36a45568bbb15ca2fb4511812316fa2d6c6608dfd17f52df677c89ed1b522ab45dd8ae515da2fb45ec8de114462df44f68ef916ee377c6d48aad17762b947418bed14460c5c091898d13163e547418ef918b632244f68f39123a2ddc6ef8da9155a2eec5728bed1f360db45f38a23062e26344c58a071d063be462d8c8913da3ce448e8da9155a2eec5728f9b06da288c4528b450e22227c5778b351c022d9468d87c1182e23440998ceb157a0a344a88e90940f2f94345846917f6331458c8b651d4e1c8c68d4f9599ca3e545b28c5b19122c6475387231a353e566fe8bfa96fb35bc5d08f17158223424a4cd1d01ca25e4700894f1c4e25245774ba1956e2342753c297177a2eb2577cda9155a2eec5728aed14463c5c56088d098b727b479c891d1a462ddc6ef8da9155a2eec5728bed17b237847cd836d17ce288c18b88a5131a262c1fe8ce5198a2d6c5a9859b00f61e645f28d6f193e316c4b88bfb1e1e22c408f825f1231316e700894f18b524665de83c919dd3be677c88d09a37328468d8a5907963a4277ccda9155a2eec5728aed1d0627b45f68a2314622b0478b8ab715723be44b8897912ee34745d289191d062bbc4a28f9b06da2f9c5f5852313da3d9c14c8e86923330f46ef8cf717f53be65768da9155a2eec5728a2315823c5c55c8ab7157e2fb45ec8317114a048c4f6898d13163be468e80e51df633944a78cc516b62efc71d8b5317f62c643f289191d4d330611582ed1d213d9e79882991856390a577ca9b15de26744d789b105320724739491998562eb277ccef915da36a45568bbb15ca288c5608f1715722adc48c8aef13da2fb45ec8de1114a195c7b38f9b06da2bb46d48aad17762b945118ac11e2e2af46608bcf173a24746918c9f15722adc48c8abf13da2fb45ec8de1114a195c5d08da9155a2eec5728a23062e26344c58b191e6230ac7538b5303a233141fe8a6c974338ec551894f18c60ff45d283bf19113d9e3f28e7518c638ea753c73d1b522ab45dd8ae51446229467c8b3513e2380472183fd1d4d3be67cd836d15da36a45568bbb15ca288c5608f17157a33045e78b9d123a348c64f8be702462fb45fd8ef917ca37f45ad8ab9156e24645ec88a50cae27b47b38da9155a2eec5728a2302462bb45608f171bfa2d6c55c8ab717da2f644f683db0dda14ac5d081231bfa2d6c452894f16ca2a725d0ce3b0f8e2e84748828d079633ac5be80b1140e3e527b3cba518c638ec09987c71ece2d2c44f8cb508b229b27b3cba11d220a3467580b117c63d9a660caed1b522ab45dd8ae514462b0478b8ab9156e2464452865713da377c5df8f1318c62602741cda9155a2eec5118e8315da2b946608e83141636a45568bbb15ca25bc4f68bed17b2288c4528b771bbe) (q (ReplayFast.packedGroup 6 0x275c51d8a231cd624745d28e97124225cc5738ab7173a2f3c4fc8d1512963e5a543ca89150e2a244d08b1118d92a1e5438a671bb53bde5288ab71ded300e5118921110a2ae46014f91958611645f7493b93ae288c4938ac112762e947c889731a82253456784c91ba235624e6ca89165624e46368bcd162329ac6ed49ed93ae25ec0a6894c97db288c468800f16823aec6918be7193e2f94593896f9476288c6ef8b77177e3c4c57d884d014e3e3c6768ba49913294455b8ae71a29397e51d89d3163e397c67b4a3594ba28d277ccd0f14452bfe592861115fd27ee42a89fb0b3135d66028a6594ca2dba5eac00d1d02052c5ea8d3a92fb25f479d49a3944600344b08e231ad2298c69d89a31d0235d477c4bdb94762f6a663cb2319bd3ce651d8a231e723a5c62b8ba499cb274437682b31945262e5118a3b11a2377c61e8ab71a8126363bd8a22929320d45114bbb84aa288a556c6bb144534d60618a22958722945114aa18baa288a5e5c123144529460f68a2293af195c51149d593aa275c67c49b7887a3c8a72cc9f31be527660b888d910a92a2e51d8a8a9e9326c44d785bd09f227a2791c9d11e452a6654c89711e9138a61cc814b10a9247e2a7891e93bf284c5898afd13be28ec2a78a1317ae38a45098b13163e2bf431d8c2b001a3a044ec8d6d13a63c92714ce291cb226dc472880b1d8e2fa24efc3151cb2239440589df163e295c52889d31795277e51d830b1d02277c58f8d37180236ec76d8d3b15422c8c4f58ac31a69276658f89eb13b13a062ce8e8093b330ac006863b16462f5410c89d892ab22940f687931c0625546684ca7996e20946534a47960a37aa4fcca3b098a16445df4eab92ee3aaa793cabd12423c9a74dce9b17493b664bd89871db139be51d8a0d136226bc5898e6f0e1a27e25b5ca6714d62dbc5b54931936226bc58f8d2c98272fac2914a6594ca2dca6b0cda9114a2bb44c38979193638046ab81a91c463582619cc1318653a966d48ea49e1736a47854e499b52392275acda91d6938b66d48e2c98db31b46194ed59b523b524b3c96718653b6e6d48eda9d9f36a47674ec99d9230ca768cda91da12dce6d48b72950f2a1c6194b6b96d630ca6aecda91ab937466d48dd0930b36a44c24d899b5236226d5cda91b55267e6d4899e980b36a46024d5f9b52357a77ccda91ac138be7178c32951336a45444d759d0a2f1255ac073156927e63508d2c97ab14ec5068df296172c2c5504bef95ca25dc7004ccb8b0e332c3998cd4946b274c6b44a3b947628d461b8bcc9c6330cc7188bef186e2b5a702c7fb1c0930865f88c2117a93b165058ec4986736a46194e1d97e232526bbcda9122237d46bb886695332b9c55b8ac1122a24445768a991bf637d44338e1d13f235d26d4c8d11b523be459a86a11262291c5364da99b522ab45dd894915d624c24a4c94916b636a45568bbb14460c5c4c6898b19ca331c39b896f1911252646889491b522ab45dd8bed17b227b458889cd1df2290c68e8edd14363e6c1b68be713da3a445db810b1df12ede7228e4317ca30ac5db8d1b0d6a29b4643899d1ce52c465d28e6316222bac4984e91936226bc77c8e91052e042c4f44e7391a23be46d48aad17763e6c1b68be717d6148c5f689ed17f63a1c6ef8f1316222bac27c8c3c9d23273477c8a431a3a3b7450d83db1a361a3c3a98e90933b36a45568bbb15d2288c18b898d13161a2c2cd8cc69487290c644896f92923be45f68bd90d4205a43868f8494872ab46d48967148624c64a48ef913da2fb45ec8de1126235bc5d280a702163942521cda9155a2eec5118317131a262c5758a429263252477c8bed17b213e411a85bd1f0935e64918d7896232b045888a229293252477c893112de13e44688ac1122a244c4d889af1df236a45568bbb1f360db45f38beb0a46288c4f6899d1c86395c7398c2b179e25f455c8f1715d22b7c7438bb114263d924b7c93111a224845f68bd9144627b44b78da911a224845608aad1776288c32b8aeb156e315c78b88ff12ca2cd465a496f9c762ae46a086d9166a3532498c94913da2fb45ec8de1144624c44a28e431c8a25bc5d98949128a390c61588d11df23e6c1b68be717d6148c5f68bd91446195c4f686d5148e3a6c7288e8714263cc25d9cbb3191125be6768aa29767206477c494991a2248477c8bed17b23e6c1b68a230cae27344f6894313ba25245d98d23166a1a8453688011d7232d44b7897b12e6347476e8a471c7631f420d8bfb188a2c4c6608e77172e2eb2523cda9155a2eec51181ed148d252e4a589531a192ece4908ac1165e36a45568bbb144607b432b89ed123a2ecc7a28b9d15d62f3c78b8bbf173e259468689531a2925262de8ef993da3e6c1b68be717d63be46378937179e23444a48ab71d2e377c55c8aa513022204644498193da3e6c1b68be71df224dc5e788d112922adc55c8bbf1bbe2a945118657130227b47cd836d17ce2fac77c8c6f147224dc5e788d112922adc74b8ab9177e377c5528acb1446195c4978ef91f360db45f389ed147224dc5e788d112922ae45f58c6f156e3a5c3f28b19178a348c55e8c9f177e377c5528abf1d06288c2bb8657131a263c2ef8151172a30ac39e8cf916a61f1c0a08b3505322f9464a8ba50e860fbc655895317f124be5e1892f1a62) (ReplayFast.packedGroup 6 0x32e25f7cac317dd35866b08a22929f2b0c4a74c9f9a46327c071874b1c39327e64f836d151e237c5f84dfd979637f255acab514453ae64eb8eb89d0f28ec7434f97944628ec7cb4c95992a348a5dfca3b177d26b656189ac9cfb252473e4a3f947e288a676cf5b19da288a71fce3f14452eee5dd8af29df72f2c77d4d0f9a1e288a6c0ca3b1b013a4e51d8e9293072f2c4c14c639586275c6314e9593ae3a52794cf2914453ac67588a22952b2b0c54a4c15947630527b1cf631eb528f651e8a229563275c5584b6d93ae2db2728ca3b1ca1342e62b8a229c4f28ec7134ead93ae3ab278ecf1d144529465288d0a9d773aec5114edf95863b7a742ce8514452ebe5d78a229d473a8c5114abb9576288a75bceb7144539965e58e649a8335045114e4d9c9a288a727ce4f14452ea64a48ba89a9b35345114c25984a348a5e2cc9f1a45326e5618c9a98cf28ec6334d37947634da5f4ca3b17d135ae51d8d6a9b7728ec6dd4c45988a348a4dacbe51eb5302651d8c089bbf28ec6ef4de194763782661ca3b1cc538ee51d8e3a98eb294463a4d579aae288a642cbcb19092bd65dd8af49a2b294468a4e039586380a700cac31c0137fe5618dfe991b2f2c6fe4d0594a234126fccac31bf137de5618df695432a846464cd592923352549ca511525334e5288cd299a329446684d359a6a330a65fc98d197d32f64c68cbc996f252465b4cb593ae32d2658c98d196132ae4eb8caa9b5328ec6d489b50e812eae4eb8baa9357177c6834d3f94a6090469f4b7b8dda2dea5e3c98d197a26ac5e3494b8c223c6a7a4cc6f1f153e267c48a22948328ec2ac861114812a064eb8a809a47348c7ad4e2d9c5a1b946054a1b943629746508f49052d3d6e5618a3b1eb62cf44a58bc5123a2a643768b3513e637dc7018e4512f225c41df8f8b1cbe2e9a7adcb3514762f14468894b123a2a647ad896113fa295c71b89a712e23e2c67b8a3b158627f44a58bc511a2247454c8f5b12c22cd47958a23166a249c56089dd084e2a2c4bc897f1baa28fc79d4f2b9c8a3cac1df8df71c0625e45d349a79586288c4938ac1122a244c5768d57193638046fb89a710a606d44cf8ec11a8d39865118aed12f239825d3c97f174d27f65118a3b12962f14468891d15323d6c4b08a5713fa1bb45078bc305be338459a8dfb1d2e3aec6bb8f8b161a30ec6728c27062a30744a38b6917ae364c5a585ff13f62d7455683511ee2341c04885d11e8d2ab65618a3b12922ab4468891d178a37ec74b8d771f16249c4a58a990dda2b045078b2f1c6e3d0c72283bf1cbe2a2c4bc897f18162b5c6ea836d1c5a2f9c6228e03136609a47ce8ca6936723445f58523122a244c4d98e0518862f644cd88d11c4e244c48a8ba51a9226bc4d88bbf179e2fec5ce8bb10402153c6078b0d1bde38ec31d81c90532359a5cec9b518862f3c5fd8b9d1762153c3768c31161a36c2702cd731c092a2e5118ac315da355c64d8e01134e261c6ba8ba7981638b46ea4d77979635da6fdca3b1296072414c8e449aef35dc6fd4ce5961a2e427adcf5b129624746728dd5165e2e9c5454ce594762f2c5618ce512962344376891d178a283c71b8d5112fe322446c8c36991308245eb8635171e08043328b351f163a5c64489711dfa212c7724d7596d635d26a8ca231582244c4938b351ac135d66ba8dda99cb288c7ad894b11a21bb448e8ac112262f145078e3717860b7c104892717ae18d46708b8f19ca2cd46ea8d6112ff25fc5358d5099c328ec5e582010cca3e2c74b8d771bf536266c4860f19c13d6e511894b178a234451f891d1eb62c7c7898b9d179d3d6e5118a3b147e2e745e78bbf1e263d6c14c8e96953328ec5078ae315c23a5c7c581c91ecd3d6e55b8f5b15323e2a5e2ca4317893cfe6c98f191e7e2f22521c94b021628ec4a580a71c8935466058d5116de30124a5ca3b1296290c51d88d11cd62e9459a8b79123a2c245618a3b13ae288c59a88d11cd62e944bb8aed16f2248448e8ac11226252c71b8afd14163ccc31d8c2b159e3914498888113a63c947a88a3b13ae23444a58f33185624747358ba512422cd45bc89771d5a18ec567893115fa282c72289d31e4a22045de829715ca25347ce8caf1af205340768bf11baa25fc1b68ddb150e3a940d68f20929b275c5618a3b14462eec5728acb159a23444a58f3318562b0448e8e6b174a248459a8b7912ee3ab431d894d16a62b3c4988afd141639144e98f2511022c645768913166638dc6ff8b110b86044c6138b9d179e2efc70489a313ae2eec4a484c910a632bc610895b199d268e6ab8961134635a46ea8c2114c6376c4d48b729ea337dc7ce8d61195e35e42648dd51aae25fc4b08f5096133e2c75a8b0894872f1427c85bd1c892b3e4ee8f13173a2f3a4a6ca3b11a2252c7998c2b0e7a1f9458c8e6b174a25dc59a8b79123a25344ee8f13173a2f3a4a6ca3b158624747228af719f2177c5e18ad91e5637da588cac31bee37fc5728a871baa0b9c2678e2e93433b746504b799446248455c8d4d0db235024a5ca3b13ae294451188d11cd6252c48e8ba51f163a5c79c892114162adc5ce8bcf13f22de451d8a2311a224745ce8bcf128a3e5a5bccc671c8a342c7588bc313da23fc5e28b0d1956277c4a98d1515d639245438b79179a009c596494b94a2)))) (q (q (ReplayFast.packedGroup 6 0x32f2697c9af136234ba765cc131bc1271e5f5852318862f646f04be392fe2f8a609cc1317b127264e489c71d9527564ea8d2f13862bdc67c4deb8fd217946f54c1f91623c3c60f8f609bd724646f54b77979e244a609cc131885244e4898c2f16ed2af60078abc96ef23445bb8e57128a3e5c5bb8e570216244a5bbcb7712862efc4688ddf187a2adc59789f91a16248c4a98e4d1d7634545758b41122638c47ad8a2311a2315c4a18bed1f360db25a0c36d17ce26d45a08913139a2fb47ad49cd978a27344b78f5a96ef377c5bb8ba5014e244e4898be71f360db255ccab91d4524e649c88411f1d244e48989251bbe248459c8c3d18ce377c489892512422ce461e8e3915ae0db45bb88d1156a2ccc5d289431a162efc5a0800f19da2f345e28afb109a24e47c74c6798ce26d259ccdd51c722b5c1b68b391bbe2ddc4688f67174a300c7898b2d136a23446ef8b771ece2e946018f1313a62bf4799863b14162c7c7928bbf0daa3ae46d1841b18892cb65a28b2d144524866ef8921136a393c72b898b1242319c4da498b8f8630f2727c8d11bbe220475d8c3c9243244c71c892515ae0db46ef8b7711a22ad45d289211c9e250c4408bbf124630f44c584c519da254c00787b315262f345e28b5315f638f2727cddf1cae2ccc3e18c3c9667395c4a28913156a23445998f96924b377c4928e4f11a23ce44898457124a1f444688ab716662fac6ef8b77124e31bc49a892498df2e9479489f91a163e5c6378b4111fe27b475b8a5112fe2d4c5e1854f09a62c346144f399d7626d2727cc3d11021f0c72b4c679d76234255ac6ed1dc12496492891311a2377c55a8e5718ce0a643768ee1187a3aec4da4c679226153c55a8c6711a2249c5f58ddf16ee2e944008e4f18de3ce455a8c670daa395c4688b190fca2bdc7998c2b177a1cf41e48b6d16ca3a5414b8a5d1b5a30da74ac97f1d2a259c4da85c30f422f4467c4b6d956a395c57b880118ce1b54468892716da3ae44bd897f1e6630ac39e83150fca2c6436a854f11a2254c4ac895b1cfa33546a08b53158a2b2c67c89c30bbe2f0c5508b61186e08ac1e58d9896db3ccc5de83c918561cf45058afd156a395c58f89d30c763c945c08d6515ee1f9458c880118ce1b545b68ab1150226d44ad8cd517522d4c5aa80c719f231946d188ad0712309279ccc3d1e723aec77b8eb7168226d454389ed16a6115c58d87a112fe047c6144bdd9f2635aa612cbdd1849393e36a89771c9e2a046ba895905ce37fa55ac8d11bbe2ddc4ee8f1318062ad45d281c918793b862a789d11dc22c146c0c2010a9e282c4db8afd120e3c946c04925990228bc61b4f67941607247b34913922623444ee8f13157224946a086d9166a35325f1cbe31799244e4898c671bbe2ddc6b08ba515ce395c5f585231efa377c5bb8d61174a2b9c4688c6717d6311c4898c671bbe2ddc6b08e5711022dd44eb8e4096eb244c6338ddf16ee35845d28ae716da26d42e18b1d0266395c57b8beb0a462dd449b83f515862ac45d885df05be339a623ca87188e2fbc637893b1f153df67be8b75126e0fd45618ab117622c3c2ef82df110237c27becddf16ee275c4408dd499cf33e439e8ce7188a3e6c1b64df19226319c6ef8b771ac22e945738b6d136a04cc72b8af71c722b5c6ea836d1be231142e18ce71ef92b9e4bb897315cd2fbe1fa8bef1936008c6ba4df19bbe2ddc6b08ba518ce275c36a8b75126e25dc58889591501362e2ef85c319f1305e6058a8912fe37546d08bbb00de2f124aacbcd14622f8e5178c549ac3244c14c8e5695cf24dc5ba4e2d9c5a3754755897e9b4325fc6058dd515122ebc5b9491398ce377c5f5852311a22b044898e39187a368455b8ae716ea24dc5718793141e249c75d86ed1ac226d4295843d136e18d4483819517ae2f8c4aa8ae717d636846ef8c3d18ce2dd449b8a0f11a23aec4da89b7032a004c60b86351b162f5c483879312262b8c71c8ac1124e35843768b531be226dc0ca8be30026305c31a8bd7120e1bb44688ebb1c720b7c6da8ec719de15fc12f8e35193e264c7b1897f15ad37c66f8852b0dda3c644e18b3111a232546828b53124e3aec71f89b5168234a264ac8d1156e2fac2918b75126e2ec43c98a509be337c471a857f1a521bf4677495599a22554598849f0ee62d9478c8bb105be36d47638c951c6a29845198ac89be329ac6f88c9099df2d4c21e852b1c7234a4677828d14823d246b54ae797d636844688ddf187a2adc6338ae718ea234475d89b50a5610f446889271c7e2d045a98ae7156e38e450786ed1a523c8c4e2828d0dfa18d4009819517ae305c7638b711e3a2fa452089751e931d4c4bf8c0b15ae2a240d28c949b43377c61e8c6716ee23445d28da11d623d22491cddf16ee2e944688c3d13f2342c47f8caa9a53283c295843d1a5226da682cab715ce3412623cae915ca3d2266fc7450952337466f86e3188d31a610c856b18d132d64918cb496cf2c9c3238b6695eb26c44d78b130216029c5c88c1d1a5d2af655e83c315e939d64688de10fca24546a08acb156e2ae473a8c631c7525f65768c6f12f9263622b8f189a5b38a469649938d1e264a5a3c22b168d3aae0d4874d1ae925564aa8a2295872b0c7554e9b9e4e288a4ebc9d71d353b664c68ed8999725246654cb99292) (q (ReplayFast.packedGroup 6 0x36244c38d589d1326147448d5e93eb27447c48d490a462cd44894e5592be39847118d5c9b573a246d549d192e62dda7c4cf8913a239544b989f516ee35242918c4317b22a244e388d11ece2ad44da8ebb1ca22a8c51f84271c8d39564b989f516ee35242918c4317b22a244e38a6711a2249c56089b1135e2d94505854f1caa18ec18a8c2b177a359c5b48bd71b2a1cf414b83991cea153c5058a671512115c7848b5f181638544c98bdd18d939d64da84a31df239d458c844d1cce32fc6058e0105ae27ec7818d07079609047084e01976238044bb8ba5198628fc5c68e469c032b645b28b351c0129e653c8a7d1a0d2e3642c87ef18d932fe4bc89871cc219fc4b08cbf16ba0e2a72aca0b11a23ccc77c89b51e12247a4facb7713ea2f9c5c68e5493eb2ddc4688be71636249c56089b1135e2d946a485231416153c7aa863b062a30ac6b38b6917ae1cf41cc89f51daa3a9460a87e5089a3d645d88ad91bf225fc6ea8a3f18262e944bb84591c01305658d88d117ce3d5431d89f51a9e30547528ed5135e26c46b38399177a0f2418a854f14163be44da845716be3c6c4bf8d6b1baa0a344c68c031ec22cc45718ab7026a2d4c66849f5935e26c458d88d117ce3d5431d8d67073230ac39e831517ae2da42a78a0b124e2b045b28d490a4627d43f2844d1eb22ec456c8ec71ada37e460549f5935e26c458d88d117ce3d5431d8d6707320c545eb854f14163be44da845716be3b1c4fa4df992f239846fc8961167a08227acc2d71a0e1f4c78149f59ada302a5afc39917ae23444938ac116be39844b0838b041229ec4fa8f3e9adb19c43708d6c9eab153c50588d11e663d5477c89b493a335242918c4317f5285649388d0971b23445c689b51d76080450a89d1136226bc31d8b8b1ace004c2038427194607243f4838915463d6451f8c80971b285458d8b8d0f42101c5948bac9f133e2470b8a869f132a2470c4a87950e3e245ad88d1136226bc4b98ecb1cb618ec6158d670e7a18e477787e5089a2f547578bc5157628ea543ca891c313e267c486ed12e635242918e17150e2a246218bcd17f62ddc5cd8ee1178d3e2657a88d1136226bc4b98f891536282c2a787e51e6618ec18a8c2b1ace2f5c39e8639073211347638eaf182a26d45ea8bc51d362e9455d8c12978f302c4da89870cfe25e45e38cbd035238ba70bc9d1141e1bb44d889af1c2e153c72a82010c760c545de8b8b1ace2f5c00989f113e63b1c6518d9713f61fa41c48a4d1eb234da70bcd490a46310c5fd4ef99d763be45514abb9e6630ac31c8bd5178a2cd455d4a9b9a92148c6218bfa9f133b2c777c54f11a2249c5608b7717ce3bbc4da8ebb154635bc7c48ba49ddf2c6c5058f550c762ef44a58297179a3bbc4bf8e611ba22a6c70b4ecb9a92148c6218bfa9d5f2c742e187a11d5d24f65308b25163a170c308857f12792f9e5f38eca938f2f9c4e34c1397ce304c6614e139c26305a51dcbe71476288c5f5852318862f644ee8f131cc62f3c5d28f0d1e4e2f926acca9b1ab12dde5f3893716ed244e54a89129f373e6c7bc8d229e233c444894e2595363892711ca9b1c452f167098bc49a932f9c5f54bfb97f6244a622ce13188926d65f389b497632ec45bb4915953624546a44c559816353c62a4e479c8e375451b8dda94cf299c5358c6c92e725cc5a88e869a9f30145358d4f16dd36ae54d89151a1e36ac6a34c03954635bc6018ba496a33b6c5a88d2f02162d42697caf51a5e2e14585823516b6234458b8d25166a2f9c5bb8dc117d6148c5188c43176229c45ec8adb1646394466e8ab716a6334a5a8ce1311a226c44d78b511db636e457a4b519a5e359c6e08e4d178a2d447248f0b1c312d465ad8af509c62c5c5938cdf16a22d9c66d4db997ce384c0a58a0d16b6234458b8db91be626d44818ebb153e39346878ecb178a2a8c5eacb2716a13b6e57a8edb1c313a1e4b98b5b141a3a1c4898be7141a25cc5ad8beb0a460e640a58c4317f62c4c2a78bad062a30ac5eb8c5317aa2a2470c4e8797ce2fac2918e431d0e30ac7c3497392e630bc7c28b651c9225d44e18ece92e72f9c5f5852312e6310c5ec497397ce2834468810b1c8631fc4db8235136a3aec7284f8597ce2fac2918f8518862f627c2cbe716ee23445f58523147a26d47c28af5162e36e27c2cd2f1f0a2e144b98b0b191a2b6c5d84a3d947a343c5658cc31b6e37f26dcc399029628346f9800d1b7232444818a9f061618c44a58dbb11b215644ec8e291cf6292c6634ec999862e9257aca891c3130be4898be717d6148c6178af518862fea617c91317ce283446889b1135e2fac2918ec9185d3b3e70c8ecf14d939660068e431626284c72c4c2f97ce28344688beb0a4630bc5f3891317d6148c6218bfa9d932d947648e491db22e945ed839918862f645fd8de11626153c27c8d6f1d7626d47aa8e5308ae0c546158bd71a5a27c479f4c2f9626153c6178e431d2630ac7998f55123226d2617cbe70a9e2c4c50688d117d6148c0a584f91be600346158c431eaa2f644da8de112333aec6878aa297cf2f9c709cf9b06d9337e3188b171616349466f4b29983a34ba69fc7d106ca13046d94cb58fce180c65a4d19836a380a52cca5905da30ac5de8b8b052e34647158d3f165214c47094915922a23424e1c9870a9a) (ReplayFast.packedGroup 6 0x29e27cdce2d12fe37541cf8f9b04d6332c65c85bf14c92bde51e894316ee23446a48523188638647498bfb1e6630ac39e863b141622043f28b1915fa2f644938af715823ab45d28e2715b2314c5768a3d16ee28d44b08d5713122dcc532838514b6101459a8b1095b338b44a78ae515b22a245d885df19f22cd45a98113135a2f1455e8a64971326d45c48e191cc225dc4bc8ba51c2625fc71385c30f4237545ac8f0f1716004c61580f10e7a307431d8c1f11622c6457e894513aa27246f58a1f163e335a6f5cdeb139539864a18b771c5a2aac39e88d1124e2b047308b77180a3524291894f176a2b9456c8b3d080a2a245d88b6f01de26aa730c9151c4a3984709897f13c22f325decbbd052e36b452c8d369d5b234459a8eac976b28f45bb813315ee35242918bb497372e6c5444e2d9c5a2dda5dacbb515ca2b645448d8b17612ed65bb8b351bed2e2651e8a0b13a629745c484d3023e2ed452b863b062a2ef469b82971f2638546cd4e9392862ddc4688d490a463a4c6218bd917f635bc4a18b77167e27744688d490a46310c5ec8e4d178a3ca475d8ab7174a26d471384570f2629445d88ec50c7630ac5de8d65170203c41e48e7119b135be6b78e3b1d622e92576caed16ed2cfe59f8b7796ee28f470f85bd128628f44688a67136a35242918e931d7635bc6218bd91c76029c49d49e193c227742e18b1d12962bfc3088145054a27547b04a6794ce2d8c51e89dd051a23644e988d11c9a2f14426825f12aa36a452e811f13260f2c27b87c1038e36646b18db31a7e2e1c6c8821d1a2e0a2453f4b6396c63bec57a4b6396c628f45338559162e23447268afb17892d8e5b18eda95f7213457d825f0a022c9c5bf4a6791a2299c62a8e8b147a30dc4268afb179a36a449c4e8b9c9a2f1249cce8b1271299e5338c3714622982533cefb14cd29865e6857f14c22c5c4a58b250c2218c466f8de51d0214ec6cd4e1f96ee28f44ee88d11a92148c70f85bd1ed626d475d8c3d181228f446889271ed626d425180a71a92148c74985bd1d7635bc5d28d4115962b144ef8a0d1756284c536822116261b5465589590836256c4a98c451c92166c5d78d3512923bb269ac9551a6a33546198a5d05b231a42058aa1176139265898a0d151239246058e77172e2d1a536c6a114d9284e61b8c5514262f341768a591f0d30266048c4317b13dae51e8c530b7a274c05389df15fa28344688d490a46115c7b5863b18562ef479283c9052e39bc6b58a2f02b60a344c98f6116a6384c65a8c4317b132d66a485231d2632d44bd8ab715ea2bac63a497b9ade2e944bd814d1902259c54086d512b6335265ac9431c4e38ec5d2897b196a29b26b5cc3714ce35ac6ea80271bc63e22709ca3d181625fc7098da1151237545dd8bc515f6097c5958f8e94cf299c5448c009c3f35242918c4317f527764ee8a3c9287250c51e4c53963e28f24f0c9e1147b28f46a4852318a6387c70c8b9b166a244a51ecb77147a28745298e1f12aa182c2aa8e88947b2ddc4688e1f18a635242918a3d1432284470c4a3d936a1a2c51e8c4317b128666298e1f1df62552529ca5314322ddc50eca1d11a23524291810b1c863a4c63f89b7046a24644da4a1994a62ddc50c8c531c3e26c44d78ae912aa02644ba8983130e32144da8cb1166e26dc5ae863518fe2f5c6964a5394a6314c70f8d490a46234470c8c4316ee2f646528a1191a2284476e898517ce2aac52e89b1135e36a408f89a114360a5c4f4870d128a29b448a8c0300e62ae26d4ca310d1e1d4c6d4495592fe2552652c9b50d1628f2529ca5318a6387c77d8c5494a7314c70f8a2f179a3bec4bf4a5795fa295c5298ca5052e2ef45238a089713134c4018b891325314e6298ec91a92148c6218bfa9d933b246a4852318861bb45ec8f6711a22ad44da8ebb1ca22f9c5518a3f1c8e353c5bd89271582388c4bf8bcd145e31525cdc02302ae29925bdc20116f62e6c4e88b8e9c8f109c7234ec99c3e3b245b280e507fa008c0ab8b6b14ca302c7238a171c56271c77c4ec991a235242918e191a9e310c5f38bd91d92282c50a8ef91da229b250aca1511a22b04711897f179a28bc62a4ed19da238aa711ce611c463572764ce1f147e3e447644ef9942e23447998ef9136a134c48f4e2b8e46297431d8bbd052e38ac5598d1f148a35aa532ca651809314e6298b771cb230ac7aa4c539a92148c6218bfa94273b7470c4e599cb2390c50988d1136226bc5f38f55062a153c27c814b07322f5c6968ef918a629ec4da89f11a76115c79f4f5597ce3d524e8cd6b120d2d1e4018b469f132eec5e24d3b827a01f469d4f5596263d5270fce1f16ca3e244e88ae112e2253c46889731b5626d24b9cf8913a235244b9897d12be23444b88b451ba227446468f8893a325cc5bb4e1f9c3e1bb47c489d113ea199472a89711dae0eb45ad8a31153a2f8a72ac9b515ea23444938e55127927d64688be7123226d46a488d11f1227444b8895f12e625f45a28dd1191b25c45708c8c9c3f23444e88e1f1f1227d47558be71a1e36ac5d1893a9d5726d457a8eab127b2c744d889af026624f42e18bcd12fe2974508811f067a32845dc829712662f7c4f4844d19f13aae57089831d5626d449e8bcc9c3f35245f38f8912e2257c4b9897d1df2387c6e8c9271ba2))) (q (ReplayFast.packedGroup 3 0x9ac3768a0f139e18ec5c58b810026328c4f789eb0bfe0e246228269196e33542158b530b362f1467e8b27151133966728f111a322ec2560cb771c5a2344493854f15821bb45078ad5129e2e445668315166a2f5c4d68cbf14ca25fc7428dd495ab2ddc56a8b1b1736253a749ca3d16ee250c74988d11a92148c6218bd917f6282c2a78f3316321f94440831518562da45c48a3d12862ddc7498d490a46310c5fd8f3318561cf42a78a0b11021f9458c8bd91c322bdc4bb8979174a389c7cd8c53147a2ddc602831516d22bf44e9863b1e4a2c646a4852314ba2ef45b28ea515122b9459a8e03036a10145d88b6f0bbe) (q (ReplayFast.packedGroup 2 0x37dc53289891ab2355c6e48e25122a06d46fa8e6492e33a4c4b88b7695c33a4c5708b7692bf257c749ce931a92148c6298a3d05323a4a629cc5318862fea629cc53147a250c5bb88d11a92148c6218bd904021bb44e78e191a9e36041df8b7b136a38b475d8e3b158225e44bf8dd504d633945bb8a3d073e) (ReplayFast.packedGroup 0 0x97112862b844af8aed16ee3a4c4688927122238645558b351dbe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000000002000040080020000008000000450000020040400400400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000000002000040080020000008000000450000020040400400400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have b67 : plus l z d 67 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 67 = true ↔ _s 2 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j14.mpr trivial)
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
  exact peel_all [8,34,46,58,66,77,100,102,106,135,161,175,186,205,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b23,b29,b33,b38,b50,b51,b53,b67,b80,b87,b93,b102,b121]) rfl
