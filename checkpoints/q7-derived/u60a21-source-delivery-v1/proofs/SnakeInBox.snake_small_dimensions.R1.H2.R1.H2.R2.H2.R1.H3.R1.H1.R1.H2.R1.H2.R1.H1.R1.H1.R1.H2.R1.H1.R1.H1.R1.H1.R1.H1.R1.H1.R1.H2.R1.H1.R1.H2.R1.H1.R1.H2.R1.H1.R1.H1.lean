import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 47830433718279)) (leaf 140204713140347)) (.fork (.fork (leaf 4506083) (leaf 4489633)) (leaf 55056939))) (.fork (.fork (.fork (leaf 452503003883) (leaf 1143923699357457876775989264462)) (leaf 4440531)) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 50780193)) (leaf 428072395559)))) (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 141304358985967)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 4243837) (leaf 58219437)) (leaf 463241732871))) (.fork (.fork (.fork (leaf 105015642841239) (leaf 48934106603545)) (leaf 4391289)) (.fork (.fork (leaf 47111585806) (leaf 1262776220732490710621275799678)) (leaf 46732801155093))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 58384657)) (leaf 139105067245805)) (.fork (.fork (leaf 42682916941) (leaf 4227369)) (leaf 4456865))) (.fork (.fork (.fork (leaf 42817151055) (leaf 4292929)) (leaf 4555181)) (.fork (.fork (leaf 44535523123217) (leaf 1158785629363652716749034913876)) (leaf 62129722466349)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 1247918824308831417896466317432)) (leaf 4325759)) (.fork (.fork (leaf 58203051) (leaf 58384737)) (leaf 119311441764553))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 139105067032699)) (leaf 62128917192777)) (.fork (.fork (leaf 53332287348809) (leaf 4473257)) (leaf 54483429))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(monoC false 21 8 (by decide))⟩,(incC false 29 58 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(incC true 21 42 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 118] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 10 3 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 1228113899115955198964373520496)) (leaf 4432411)) (.fork (.fork (leaf 44964896879) (leaf 438945358537)) (leaf 18144022437905))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 42951385169)) (leaf 4588031)) (.fork (.fork (leaf 53008689) (leaf 4506057)) (leaf 117110136316053)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 472235418401)) (leaf 141304358772929)) (.fork (.fork (leaf 851768033450251791294590943256) (leaf 30239724216359)) (leaf 4268551))) (.fork (.fork (.fork (leaf 119310502109321) (leaf 708149458509379421723259224078)) (leaf 436126442177)) (.fork (.fork (leaf 68727597867061) (leaf 4243805)) (leaf 66528306044981))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 822053845287203942044074016780)) (leaf 80823433846787)) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 469148033815)) (leaf 53582199))) (.fork (.fork (.fork (leaf 46708883464) (leaf 92919001391241)) (leaf 1138976170883411369896697167948)) (.fork (.fork (leaf 128106594902153) (leaf 119311441666201)) (leaf 4506087)))) (.fork (.fork (.fork (.fork (leaf 47240817) (leaf 911196409186092210184164016176)) (leaf 68725718556749)) (.fork (.fork (leaf 68725718556701) (leaf 141304358904033)) (leaf 4325657))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 57072417)) (leaf 926053502972486242928262037558)) (.fork (leaf 4210975) (leaf 106115288703145))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 2 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩⟩,⟨⟨⟨(carry (missingC h 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC false 2 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 51, 43, 27, 123] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 49393565744) (leaf 4522489)) (leaf 4325725)) (.fork (.fork (leaf 66526426882073) (leaf 66528037642341)) (leaf 4596271))) (.fork (.fork (.fork (leaf 4309295) (leaf 945862961526514563876414799934)) (leaf 40669405231)) (.fork (.fork (leaf 117111747322053) (leaf 4440525)) (leaf 1247920940039705221737177612408)))) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 43354087511)) (leaf 434515632827)) (.fork (.fork (leaf 1178595087991454503741959667804) (leaf 1124114240803434059977488121926)) (leaf 132505178595473))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 441898509007)) (leaf 47833655336967)) (.fork (.fork (leaf 70927023825015) (leaf 33538661785629)) (leaf 70927023825007))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 24740957921293)) (leaf 437603017411)) (.fork (.fork (leaf 57465681) (leaf 114912724066501)) (leaf 118211393167559))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 4555259)) (leaf 43432789811215)) (.fork (.fork (leaf 127007083520135) (leaf 66528305913909)) (leaf 66528440164439)))) (.fork (.fork (.fork (.fork (leaf 827006209981051255051862458382) (leaf 50467438656)) (leaf 4505993)) (.fork (.fork (leaf 647) (leaf 23641312026627)) (leaf 54335955))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 134702859460661)) (leaf 85214231765019)) (.fork (leaf 4522463) (leaf 66526963769431))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 23 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 67, 35] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩,(incC true 4 8 4 (by decide +kernel))⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 463107498759)) (leaf 665)) (.fork (.fork (leaf 4424109) (leaf 107212249784323)) (leaf 56138415))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 68725987057749)) (leaf 69823350956063)) (.fork (.fork (leaf 4407767) (leaf 54843921)) (leaf 4227441)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 4407707)) (leaf 54303183)) (.fork (.fork (leaf 106115691372719) (leaf 4522395)) (leaf 121510062301261))) (.fork (.fork (.fork (leaf 4587983) (leaf 55531042054213)) (leaf 4473241)) (.fork (.fork (leaf 18143888236565) (leaf 4489665)) (leaf 4276553))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 56335047)) (leaf 4309265)) (.fork (.fork (leaf 54663675) (leaf 673482905652448238364382052364)) (leaf 1267728283084220674327277207680))) (.fork (.fork (.fork (leaf 4374829) (leaf 138004750229731)) (leaf 136904835801289)) (.fork (.fork (leaf 136904298930329) (leaf 4407695)) (leaf 69827109511255)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 85218258280459)) (leaf 129208120270947)) (.fork (.fork (leaf 99515801968661) (leaf 46173003905)) (leaf 440690401997))) (.fork (.fork (.fork (leaf 122) (leaf 45099130993)) (leaf 52231030431771)) (.fork (leaf 55073325) (leaf 57826173))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(monoC true 28 9 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 1193447346517305449837751713954)) (leaf 4555201)) (.fork (.fork (leaf 138003407790235) (leaf 61027123585067)) (leaf 250))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 4210947)) (leaf 98416693764227)) (.fork (.fork (leaf 140204578660475) (leaf 643)) (leaf 4489627)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 54628696190)) (leaf 69825364418591)) (.fork (.fork (leaf 453979579121) (leaf 96211495673871)) (leaf 792339655980340863884071403552))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 55974555)) (leaf 1158785629363639204299945443412)) (.fork (.fork (leaf 58384693) (leaf 458677773053)) (leaf 132505178579089))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309261) (leaf 1119166712108022117865006071876)) (leaf 100615985488007)) (.fork (.fork (leaf 53565813) (leaf 72019286745091)) (leaf 846815668756404478836625424406))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 132506252353741)) (leaf 693292364427837485998026178568)) (.fork (.fork (leaf 4489725) (leaf 633)) (leaf 96217938927759)))) (.fork (.fork (.fork (.fork (leaf 4473225) (leaf 140204578791547)) (leaf 136905372803303)) (.fork (.fork (leaf 4276505) (leaf 48934106112023)) (leaf 56351433))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 50064736314)) (leaf 66526426882133)) (.fork (leaf 132506789388457) (leaf 62128917192721))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 25 true (by decide)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 51129237069837)) (leaf 136905372803273)) (.fork (.fork (leaf 44535523156041) (leaf 97318390276241)) (leaf 4210991))) (.fork (.fork (.fork (leaf 4522401) (leaf 1138976170883411369896697168012)) (leaf 57730333810761)) (.fork (.fork (leaf 131403384741935) (leaf 464584073995)) (leaf 5021748)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 99513654517813)) (leaf 812149115899509316028228730888)) (.fork (.fork (leaf 4210971) (leaf 577)) (leaf 1178595087991454503742496538716))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 88521223397525)) (leaf 141304224555201)) (.fork (.fork (leaf 4227417) (leaf 390218375877)) (leaf 757673105447744466510940487698))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 26941055115281)) (leaf 69826572574767)) (.fork (.fork (leaf 4374801) (leaf 136903762043093)) (leaf 106113677910169))) (.fork (.fork (.fork (leaf 4260137) (leaf 648721082183211673325238550535)) (leaf 53332555767885)) (.fork (.fork (leaf 132503030833297) (leaf 87421711769627)) (leaf 66524279119913)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 141304358969585)) (leaf 4587977)) (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 68726792429613)) (leaf 55827081))) (.fork (.fork (.fork (leaf 4342099) (leaf 1163730740281207899548793618518)) (leaf 861672762837928402911926845468)) (.fork (leaf 4424129) (leaf 112711552966797))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 52] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(incC false 4 9 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 70925010083873)) (leaf 70926084153425)) (.fork (.fork (leaf 70926889525313) (leaf 1084509830141125496230477217846)) (leaf 599))) (.fork (.fork (.fork (leaf 119307817394325) (leaf 53689057392)) (leaf 911196408632676376074215096368)) (.fork (.fork (leaf 14844279480323) (leaf 53332555702301)) (leaf 742796666782183246296282071052)))) (.fork (.fork (.fork (.fork (leaf 51501177) (leaf 66528440148023)) (leaf 48174819)) (.fork (.fork (leaf 4358513) (leaf 44535522664463)) (leaf 58384669))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 99517816152117)) (leaf 866625127531766708720460546126)) (.fork (.fork (leaf 631) (leaf 926053502972490749277473914966)) (leaf 42414448713))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 1178595087880760525202285363292)) (leaf 57449295)) (.fork (.fork (leaf 4325683) (leaf 1178586625400023222798062420060)) (leaf 1084509830362490931463398277174))) (.fork (.fork (.fork (leaf 4292893) (leaf 100617327796375)) (leaf 35737953542169)) (.fork (.fork (leaf 1005271995260933923337441165334) (leaf 4571567)) (leaf 127008023109831)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 69825498701903)) (leaf 827006209981051255601953816590)) (.fork (.fork (leaf 4587981) (leaf 35736342732825)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 109411541508227)) (leaf 53332287299617)) (.fork (leaf 1030033819615609698666218127392) (leaf 4407751))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 108] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC false 25 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩,(monoC false 7 3 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 39, 63, 111] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 51, 43, 123] (by decide)) (by decide +kernel))⟩,(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩,(monoC true 26 8 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1030024147065341137164166103072) (leaf 4505999)) (leaf 4391247)) (.fork (.fork (leaf 53017886822) (leaf 87421577420827)) (leaf 4505997))) (.fork (.fork (.fork (leaf 807196751205662006868865245250) (leaf 4424137)) (leaf 53331750412361)) (.fork (.fork (leaf 4325729) (leaf 58384705)) (leaf 26941189365777)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 47782756376)) (leaf 99517413531813)) (.fork (.fork (leaf 444985893593) (leaf 55040553)) (leaf 39033669476355))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 1049828770395719859609753681960)) (leaf 985462536780692576485103419406)) (.fork (.fork (leaf 132505178595533) (leaf 4456849)) (leaf 4227345))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 4456911)) (leaf 54532587)) (.fork (.fork (leaf 136905775554777) (leaf 445120127705)) (leaf 1129071441495734758279361364040))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 931005867666333557035696324664)) (leaf 46843117578)) (.fork (.fork (leaf 4456905) (leaf 931005867666333557036501762104)) (leaf 4440451)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 679)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 137997233119323) (leaf 140204310323383)) (leaf 4522419))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 1143928535577249675704961974350)) (leaf 30238650343447)) (.fork (leaf 4424105) (leaf 91818415939715))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 43, 51, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 4243813)) (leaf 50059209)) (.fork (.fork (leaf 134702591025205) (leaf 4489645)) (leaf 4456953))) (.fork (.fork (.fork (leaf 601) (leaf 136905775440055)) (leaf 124808194449539)) (.fork (.fork (leaf 44) (leaf 66528037642313)) (leaf 114912858317003)))) (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 4260121)) (leaf 4309317)) (.fork (.fork (leaf 51407077454) (leaf 53332287348821)) (leaf 125909315919971))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 85214097530899)) (leaf 130304007577645)) (.fork (.fork (leaf 4358441) (leaf 85218258296859)) (leaf 4358465))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 4243757)) (leaf 69827243729007)) (.fork (.fork (leaf 140202833862871) (leaf 4325753)) (leaf 74225826193411))) (.fork (.fork (.fork (leaf 88520954880137) (leaf 54712833)) (leaf 4587989)) (.fork (.fork (leaf 58022805) (leaf 135805726941411)) (leaf 4342113)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 226)) (leaf 62129453998121)) (.fork (.fork (leaf 96214716899367) (leaf 97318389293101)) (leaf 4243739))) (.fork (.fork (.fork (leaf 43756789853) (leaf 4358523)) (leaf 58383297)) (.fork (leaf 85214097530891) (leaf 931005867666333557036501631032))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩,(monoC false 17 8 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 97318524526737)) (leaf 85214231748619)) (.fork (.fork (leaf 4489613) (leaf 4489713)) (leaf 96218475782191))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 140202699579599)) (leaf 51320931)) (.fork (.fork (leaf 911196409186092210184164016208) (leaf 140203907735783)) (leaf 14844413698051)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 51132995575837)) (leaf 4538839)) (.fork (.fork (leaf 62125695672361) (leaf 123708011454617)) (leaf 55433817))) (.fork (.fork (.fork (leaf 56367819) (leaf 51132727140421)) (leaf 822024830477183337389646970892)) (.fork (.fork (leaf 4210951) (leaf 138003542139035)) (leaf 1228113899115955196763739390064))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 12645390409731)) (leaf 51129237069845)) (.fork (.fork (leaf 120407060602907) (leaf 141304224686305)) (leaf 52232238784583))) (.fork (.fork (.fork (leaf 4563499) (leaf 396258910933)) (leaf 123705863954577)) (.fork (.fork (leaf 4588017) (leaf 1129071441495734758279226654792)) (leaf 55777923)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 131404458745903)) (leaf 4497955)) (.fork (.fork (leaf 4530727) (leaf 4473303)) (leaf 136904835915977))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 66526963769429)) (leaf 53332689952847)) (.fork (leaf 56908557) (leaf 44025258081))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)) (by decide +kernel))⟩,(monoC false 24 8 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(incC false 8 17 4 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(monoC true 17 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 58384765)) (leaf 138003407855771)) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 127008828350631)) (leaf 4571537))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 118210990497927)) (leaf 965653078595662189055595044870)) (.fork (.fork (leaf 134706081079523) (leaf 123705863938201)) (leaf 172)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 440556167885)) (leaf 114912724033613)) (.fork (.fork (leaf 53205321) (leaf 136904835915945)) (leaf 49682331))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 1238016210762704572061983604852)) (leaf 454248047345)) (.fork (.fork (leaf 52212482138) (leaf 53975463)) (leaf 4440517))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342023) (leaf 41743278143)) (leaf 4342093)) (.fork (.fork (leaf 67626206978075) (leaf 454113813233)) (leaf 455590388467))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 4391293)) (leaf 53332690018385)) (.fork (.fork (leaf 53823291506) (leaf 1228113899115955198962762645616)) (leaf 4235779)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 452637237995)) (leaf 29140078370853)) (.fork (.fork (leaf 53795217) (leaf 5021876)) (leaf 62128917192781))) (.fork (.fork (.fork (leaf 4440523) (leaf 40266702889)) (leaf 55958169)) (.fork (leaf 53959077) (leaf 70926889590897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(monoC false 15 7 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 4 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 5 (by decide)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 792339658304644129070137147424)) (leaf 123710025212113)) (.fork (.fork (leaf 69827243728991) (leaf 4211019)) (leaf 871577492225609516479488393296))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 4407683)) (leaf 443509318355)) (.fork (.fork (leaf 68727060930605) (leaf 137997098901595)) (leaf 66526963769417)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 141300197744801)) (leaf 49305453)) (.fork (.fork (leaf 141302345474209) (leaf 4325653)) (leaf 822053845287149898848545570828))) (.fork (.fork (.fork (leaf 476933612333) (leaf 51133264076869)) (leaf 673482905652376172523805573128)) (.fork (.fork (leaf 105015642808479) (leaf 55531042086981)) (leaf 4571545))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 123709890896033)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 123709085573265) (leaf 2163392811492445440261135065858036871672676356)) (leaf 136903762026697))) (.fork (.fork (.fork (leaf 4325757) (leaf 673482904471784551806394269704)) (leaf 120407194820635)) (.fork (.fork (leaf 426461586213) (leaf 732911281978543932467369508872)) (leaf 68725987057741)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 460154348287)) (leaf 132505178546321)) (.fork (.fork (leaf 48051224604) (leaf 443777786579)) (leaf 123705863905425))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 123710025179345)) (leaf 4571547)) (.fork (leaf 935920755438411884356153589818) (leaf 39192829977))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 128] (by decide)) (by decide +kernel))⟩,(monoC false 13 6 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 128, 80] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 104, 80] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(incC false 28 57 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 95110776053773)) (leaf 4506001)) (.fork (.fork (leaf 47814327) (leaf 69827243663455)) (leaf 139105067163771))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 4465183)) (leaf 134702322458677)) (.fork (.fork (leaf 4522451) (leaf 4456841)) (leaf 48185458718)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 55810695)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 4571573) (leaf 50960439)) (leaf 54680061))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 43891023967)) (leaf 121510330736837)) (.fork (.fork (leaf 4588027) (leaf 871577492225609516479219892256)) (leaf 141304224768245))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 4440469)) (leaf 35737953558581)) (.fork (.fork (leaf 4424177) (leaf 4358445)) (leaf 4473301))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 72019286777859)) (leaf 62129454227497)) (.fork (.fork (leaf 4211071) (leaf 110512261243017)) (leaf 475322802985)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 50239455)) (leaf 457066963705)) (.fork (.fork (leaf 457201197817) (leaf 4243781)) (leaf 106115691372703))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 4588003)) (leaf 96214716899343)) (.fork (leaf 136901614297269) (leaf 478410187567))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 5 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(monoC false 22 8 (by decide))⟩,(monoC true 11 4 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(monoC false 18 8 (by decide))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 62129856700463)) (leaf 101716973658265)) (.fork (.fork (leaf 4424097) (leaf 1267728283084220674327277469824)) (leaf 85218258313243))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 123708011454623)) (leaf 4260193)) (.fork (.fork (leaf 141304358969569) (leaf 4374849)) (leaf 139103053717709)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 17044242358287)) (leaf 5014110)) (.fork (.fork (leaf 461496689413) (leaf 4563499)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 141302345441441) (leaf 47830836387863)) (leaf 4358529)) (.fork (.fork (leaf 123709622509721) (leaf 56924943)) (leaf 80823165411331))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 950815326183454880137596502112)) (leaf 86322065793051)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 53332287299657)) (leaf 106114751766697))) (.fork (.fork (.fork (leaf 58384681) (leaf 136904298930391)) (leaf 136904298930377)) (.fork (.fork (leaf 4522497) (leaf 4260113)) (leaf 53746059)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 136905775325399)) (leaf 1015176725534081272640691126410)) (.fork (.fork (leaf 4440475) (leaf 106115557138605)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 136904835670185)) (leaf 4596271)) (.fork (leaf 48856629288) (leaf 4440565))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 128, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 6 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59929625501773) (leaf 64328208916533)) (leaf 105015105871919)) (.fork (.fork (leaf 136901614280873) (leaf 140202833862863)) (leaf 123709890928845))) (.fork (.fork (.fork (leaf 4227425) (leaf 43433863553039)) (leaf 105015105675311)) (.fork (.fork (leaf 53332689936415) (leaf 4465183)) (leaf 125907840344261)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 139104933028021)) (leaf 122606352326811)) (.fork (.fork (leaf 469013799703) (leaf 649)) (leaf 4407803))) (.fork (.fork (.fork (leaf 51681423) (leaf 39058595863)) (leaf 4210999)) (.fork (.fork (leaf 437334549187) (leaf 473711993635)) (leaf 110512261177481))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 53328528777233)) (leaf 4243763)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 53328528744465)) (leaf 31339772813337))) (.fork (.fork (.fork (leaf 4243787) (leaf 42280214599)) (leaf 114912455172233)) (.fork (.fork (leaf 641) (leaf 141303419248833)) (leaf 53957525620)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 432904823479)) (leaf 57645927)) (.fork (.fork (leaf 106113677861009) (leaf 88521357615247)) (leaf 141304358985919))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 35736342749209)) (leaf 111610833232003)) (.fork (leaf 101716972740661) (leaf 88520954929289))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 26 8 (by decide)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 4 8 2 (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (missingC h 57 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 132506252353743)) (leaf 473846227747)) (.fork (.fork (leaf 55614063) (leaf 46574649350)) (leaf 53331750412365))) (.fork (.fork (.fork (leaf 455724622579) (leaf 56695539)) (leaf 4538785)) (.fork (.fork (leaf 443643552467) (leaf 65427317907527)) (leaf 950815326183454877938036244544)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 132506252353681)) (leaf 4301323)) (.fork (.fork (leaf 44535388905489) (leaf 1247920940039705221737177874552)) (leaf 141304224751809))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 26)) (leaf 114912858317001)) (.fork (.fork (leaf 62127843385361) (leaf 841863304062557166928214392852)) (leaf 133))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 125906229502117)) (leaf 52232775721031)) (.fork (.fork (leaf 130303739125805) (leaf 53331750395921)) (leaf 139104127393965))) (.fork (.fork (.fork (leaf 55450203) (leaf 127004935774343)) (leaf 4276521)) (.fork (.fork (leaf 120406926319643) (leaf 7129)) (leaf 4391243)))) (.fork (.fork (.fork (.fork (leaf 50198970428) (leaf 96216999387271)) (leaf 98)) (.fork (.fork (leaf 4243795) (leaf 4268551)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 4391269) (leaf 62127843434573)) (leaf 64328209031237)) (.fork (leaf 130) (leaf 121506840682651))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩,(incC true 28 56 10 (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [47, 35, 59] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56, 48, 32, 128] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 29 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4456897)) (leaf 4243835)) (.fork (.fork (leaf 4538769) (leaf 76424849481731)) (leaf 4391251))) (.fork (.fork (.fork (leaf 69825498701911) (leaf 70926621139033)) (leaf 70926889607285)) (.fork (.fork (leaf 58384725) (leaf 693292363247137775041065943048)) (leaf 52228882915351)))) (.fork (.fork (.fork (.fork (leaf 4276549) (leaf 96210421866511)) (leaf 1119166712108040132263515553860)) (.fork (.fork (leaf 1119166711812874212685653246020) (leaf 105015105904783)) (leaf 14844816416771))) (.fork (.fork (.fork (leaf 42145980485) (leaf 70927023743041)) (leaf 58384685)) (.fork (.fork (leaf 4325697) (leaf 70926889590881)) (leaf 47245819920))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 95119232573485)) (leaf 4424149)) (.fork (.fork (leaf 31339772813353) (leaf 123709085556937)) (leaf 473980461859))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 127008962797667)) (leaf 4440573)) (.fork (.fork (leaf 136905775308983) (leaf 70927023824991)) (leaf 460288582399)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 58384719)) (leaf 4227353)) (.fork (.fork (leaf 141304358985951) (leaf 4342101)) (leaf 4260225))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 95110776004621)) (leaf 127005875314855)) (.fork (.fork (leaf 70927023611969) (leaf 58384767)) (leaf 114912858316945))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 41 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 470624609051)) (leaf 70926889525345)) (.fork (.fork (leaf 35738356211743) (leaf 1138976170440675999679115264076)) (leaf 911196409186092209084383756336))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 66524816023605)) (leaf 70926620958785)) (.fork (.fork (leaf 53330676293663) (leaf 47055545)) (leaf 452771472107)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 4440499)) (leaf 35737416605737)) (.fork (.fork (leaf 141304224751841) (leaf 139104664461493)) (leaf 4522389))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 4506059)) (leaf 53330676293649)) (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 585)) (leaf 4243789))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 57252663)) (leaf 51861669)) (.fork (.fork (leaf 130307497500845) (leaf 21442020302851)) (leaf 1138976170883411369896696709196))) (.fork (.fork (.fork (leaf 4227393) (leaf 53385567)) (leaf 4530727)) (.fork (.fork (leaf 439213826761) (leaf 51129505521691)) (leaf 1005262323854377006304043515926)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 47994573)) (leaf 99509627953173)) (.fork (.fork (leaf 575) (leaf 62125695688749)) (leaf 15976151900248694787))) (.fork (.fork (.fork (leaf 129207851573347) (leaf 131403384938543)) (leaf 400957104865)) (.fork (leaf 88521223397517) (leaf 871577492225609515379708264480))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(incC false 1 3 1 (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩,(monoC false 27 8 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 5 11 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(monoC false 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(incC false 11 23 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 4456873)) (leaf 593)) (.fork (.fork (leaf 4456959) (leaf 53286355050)) (leaf 4555235))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 693292364427837482149534138376)) (leaf 139103322218701)) (.fork (.fork (leaf 50601672770) (leaf 69827109511223)) (leaf 58384727)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 1183547452611514839356069363806)) (leaf 35736342732817)) (.fork (.fork (leaf 92918464454791) (leaf 15971647750865510403)) (leaf 4301323))) (.fork (.fork (.fork (leaf 4407727) (leaf 926053502751125314043747418166)) (leaf 131407277777123)) (.fork (.fork (leaf 4424133) (leaf 980510172086854270676569718796)) (leaf 48932092846103))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 69825364353055)) (leaf 68727329169461)) (.fork (.fork (leaf 132503030849709) (leaf 43435608825863)) (leaf 135805190037671))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 1158785629216065251710269030484)) (leaf 1084509830362490931464203714614)) (.fork (.fork (leaf 66527500738601) (leaf 4292941)) (leaf 4522493)))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 116008879808643)) (leaf 53778831)) (.fork (.fork (leaf 4571529) (leaf 4440501)) (leaf 4506063))) (.fork (.fork (.fork (leaf 4571523) (leaf 53332690001999)) (leaf 48933703852103)) (.fork (leaf 112711552868493) (leaf 140204578693311))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 1 (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(endC h 42 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 51, 43, 27, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 28, 44] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 4342033)) (leaf 35738356211759)) (.fork (.fork (leaf 4440533) (leaf 4243741)) (leaf 136901614280857))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 123709622395033)) (leaf 123710025179297)) (.fork (.fork (leaf 128107132035271) (leaf 132506252353737)) (leaf 88521357615255)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 683387635040034771392100712452)) (leaf 4407759)) (.fork (.fork (leaf 70927023349823) (leaf 56875785)) (leaf 4391281))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 451026428647)) (leaf 461765157637)) (.fork (.fork (leaf 138004481728715) (leaf 4276581)) (leaf 138004481728683))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 5014111)) (leaf 80814775779332)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 140200686117047)) (leaf 4358451))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 4522393)) (leaf 4292939)) (.fork (.fork (leaf 4432411) (leaf 54499815)) (leaf 106113677893785)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 62129722662957)) (leaf 54876693)) (.fork (.fork (leaf 64328477483107) (leaf 69823216607263)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 4571561) (leaf 35738356146207)) (leaf 131407143362735)) (.fork (leaf 141303419248849) (leaf 134702322573365))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 80] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩,(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [104, 112, 120, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30238650327047) (leaf 451160662759)) (leaf 4358501)) (.fork (.fork (leaf 109411004637315) (leaf 4522453)) (leaf 841863303177095435342177665044))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 4571565)) (leaf 55253571)) (.fork (.fork (leaf 95115071037453) (leaf 66524279119897)) (leaf 57731139264581)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 132506789404873)) (leaf 615)) (.fork (.fork (leaf 42334217707533) (leaf 70927023808609)) (leaf 4522465))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 101717107974297)) (leaf 4358525)) (.fork (.fork (leaf 130303739076653) (leaf 106115288703129)) (leaf 58384695))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342111) (leaf 51272843340)) (leaf 635)) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 4440571)) (leaf 139105067180253))) (.fork (.fork (.fork (leaf 4506097) (leaf 137997233135739)) (leaf 127008023060679)) (.fork (.fork (leaf 96214716899371) (leaf 4358455)) (leaf 62128917192783)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 4473299)) (leaf 4407703)) (.fork (.fork (leaf 132506789404841) (leaf 125908377215173)) (leaf 673482905652448238364382052360))) (.fork (.fork (.fork (leaf 53926305) (leaf 802244385921482852506127581188)) (leaf 140204578889919)) (.fork (leaf 458543538941) (leaf 127005875364007))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 27] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(endC h 26 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 4 (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 2, 98] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 1129071441200555326253214793800)) (leaf 458812007165)) (.fork (.fork (leaf 4588021) (leaf 67626072694811)) (leaf 70926889394241))) (.fork (.fork (.fork (leaf 4506029) (leaf 4555249)) (leaf 56171187)) (.fork (.fork (leaf 66526426865689) (leaf 47380054034)) (leaf 65424633258007)))) (.fork (.fork (.fork (.fork (leaf 123709890961569) (leaf 4505987)) (leaf 139100905971885)) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 141303956119769)) (leaf 110510650499207))) (.fork (.fork (.fork (leaf 2832537685053138941085243776625896084418019386) (leaf 466060649233)) (leaf 123709622509769)) (.fork (.fork (leaf 141303956250817) (leaf 112705378295877)) (leaf 136903762043081))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 4587991)) (leaf 132507057627309)) (.fork (.fork (leaf 7194383321030331514884) (leaf 16084304263614980227)) (leaf 470758843163))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 141303956250849)) (leaf 4456961)) (.fork (.fork (leaf 53332555767837) (leaf 56515293)) (leaf 4424073)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 26941189365801)) (leaf 132507192058031)) (.fork (.fork (leaf 140203907735727) (leaf 812149115899509319876720754696)) (leaf 53332555735073))) (.fork (.fork (.fork (leaf 4424185) (leaf 70926621089889)) (leaf 99513654485013)) (.fork (leaf 4227429) (leaf 442032743119))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(incC true 18 37 8 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 80] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (leavePort h 60 (sub (by decide)) [62, 63, 57, 53, 45, 29, 126, 127, 121, 117, 109, 93] (by decide +kernel)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 0 (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 1138976170883411369896294056012)) (leaf 51132727140365)) (.fork (.fork (leaf 136905372803241) (leaf 66524279136309)) (leaf 4358453))) (.fork (.fork (.fork (leaf 460020114175) (leaf 455858856691)) (leaf 57088803)) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 99509896421429)) (leaf 18144022437911)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 827006209981051255601953849358)) (leaf 822053845287203943693542785036)) (.fork (.fork (leaf 822053845287203943693542834188) (leaf 4571575)) (leaf 72018749874179))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 861672761804897222335639683100)) (leaf 629)) (.fork (.fork (leaf 110511187435657) (leaf 1030033818471898054197563752480)) (leaf 4325687))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 53188935)) (leaf 106114751783085)) (.fork (.fork (leaf 107211712913411) (leaf 53221707)) (leaf 53332690051153))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 4211039)) (leaf 140202833862815)) (.fork (.fork (leaf 25840603750407) (leaf 4276569)) (leaf 57731139051561)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 4407687)) (leaf 123705863938193)) (.fork (.fork (leaf 136905641205941) (leaf 4260209)) (leaf 96218744414255))) (.fork (.fork (.fork (leaf 4538779) (leaf 52642485)) (leaf 653)) (.fork (leaf 583) (leaf 136904835899593))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 6] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 732911281978507899821858521096)) (leaf 141302345244833)) (.fork (.fork (leaf 135805190037703) (leaf 14844950634499)) (leaf 1143928535577245169356555534414))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 4489709)) (leaf 136905775440087)) (.fork (.fork (leaf 45636067449) (leaf 130304812884013)) (leaf 4456919)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 54893079)) (leaf 58186665)) (.fork (.fork (leaf 4489679) (leaf 4325715)) (leaf 1064700371882249584611865968782))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 58384753)) (leaf 445254361817)) (.fork (.fork (leaf 931005867408065628105368862776) (leaf 140204577906811)) (leaf 140200551833775))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 62127843418185)) (leaf 114912858284177)) (.fork (.fork (leaf 58384665) (leaf 4538831)) (leaf 44535523156043))) (.fork (.fork (.fork (leaf 51809779796) (leaf 53331750363153)) (leaf 4260161)) (.fork (.fork (leaf 4342091) (leaf 127005338427527)) (leaf 4473289)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 34638307647519)) (leaf 58384717)) (.fork (.fork (leaf 408608449269) (leaf 58039191)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 4571585) (leaf 49125207)) (leaf 1109271653573455062324326301760)) (.fork (leaf 58384761) (leaf 44535388872717))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(incC false 16 33 8 (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(monoC false 12 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 6] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 48990863402)) (leaf 47830836371463)) (.fork (.fork (leaf 40132468775) (leaf 1257824460501553204927940493436)) (leaf 1049843277800734667185996464168))) (.fork (.fork (.fork (leaf 52828443) (leaf 4571553)) (leaf 134705812644067)) (.fork (.fork (leaf 4276565) (leaf 54091759734)) (leaf 132507191861423)))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 66527500509225)) (leaf 4522421)) (.fork (.fork (leaf 47834058006599) (leaf 140204578889967)) (leaf 46440415236))) (.fork (.fork (.fork (leaf 435992208065) (leaf 16084238292916330507)) (leaf 4522491)) (.fork (.fork (leaf 123709085556881) (leaf 136904835899561)) (leaf 4374825))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 4227453)) (leaf 4538821)) (.fork (.fork (leaf 970605443289473469417939566600) (leaf 70926084087889)) (leaf 4440493))) (.fork (.fork (.fork (leaf 53598585) (leaf 4309289)) (leaf 69827243532351)) (.fork (.fork (leaf 4235779) (leaf 4292877)) (leaf 681)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 4243797)) (leaf 54494462076)) (.fork (.fork (leaf 4391295) (leaf 68727732084829)) (leaf 123709622067353))) (.fork (.fork (.fork (leaf 4407775) (leaf 124807791796355)) (leaf 105015105904687)) (.fork (leaf 16079734143533146123) (leaf 405521064685))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 20 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 43] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (missingC h 58 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [40, 48, 56, 64] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 0 2 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(incC false 14 29 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 136904298930389)) (leaf 48933703852101)) (.fork (.fork (leaf 4358519) (leaf 123705863954585)) (leaf 53332287332425))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 53614971)) (leaf 128106595147973)) (.fork (.fork (leaf 57105189) (leaf 120406926254107)) (leaf 69825498701855)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 38521659407)) (leaf 68726792233005)) (.fork (.fork (leaf 123709622509781) (leaf 4571571)) (leaf 41877512257))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 140203773255855)) (leaf 469282267927)) (.fork (.fork (leaf 4506031) (leaf 109410601984131)) (leaf 141303956119745))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 141304224751857)) (leaf 1129071441495703231432567619656)) (.fork (.fork (leaf 56548065) (leaf 62126769446957)) (leaf 4456945))) (.fork (.fork (.fork (leaf 54696447) (leaf 53332555735117)) (leaf 106114751766673)) (.fork (.fork (leaf 88521223381137) (leaf 132507057823917)) (leaf 43085619283)))) (.fork (.fork (.fork (.fork (leaf 47514288148) (leaf 48933972287513)) (leaf 52229017165851)) (.fork (.fork (leaf 34636696870935) (leaf 86322064891931)) (leaf 4522391))) (.fork (.fork (.fork (leaf 450892194535) (leaf 4522495)) (leaf 1030033819615609697566438064160)) (.fork (leaf 30238247673863) (leaf 35738221977645))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 437737251523)) (leaf 4342047)) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 55630449)) (leaf 452368769771))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 66527500738633)) (leaf 35736342749201)) (.fork (.fork (leaf 99516339658901) (leaf 57629541)) (leaf 4325717)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 4538829)) (leaf 4309361)) (.fork (.fork (leaf 53330676293661) (leaf 457335431929)) (leaf 141303956300009))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 1030033819615609698665949691936)) (leaf 663578176264681548157429039108)) (.fork (.fork (leaf 95117218521101) (leaf 30239724199943)) (leaf 128108608643239))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 767577834835439091427274178582)) (leaf 1228113899115955198964373258352)) (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 625)) (leaf 25839664226311))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 135805324288227)) (leaf 639)) (.fork (.fork (leaf 4473319) (leaf 4309255)) (leaf 693292364427729395758477246472)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 134702322327605)) (leaf 4506061)) (.fork (.fork (leaf 55528894341157) (leaf 53025075)) (leaf 96218610196615))) (.fork (.fork (.fork (leaf 388607566527) (leaf 139103322218709)) (leaf 101717107974313)) (.fork (leaf 4211023) (leaf 51140685))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(incC true 14 28 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 6 [5, 8, 2, 14, 38, 70] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC false 3 6 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(monoC false 23 8 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211063) (leaf 4456929)) (leaf 4440461)) (.fork (.fork (leaf 50599947) (leaf 1218209169838954549289179250796)) (leaf 671))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 4342045)) (leaf 1143928535060736335292688089166)) (.fork (.fork (leaf 56187573) (leaf 836910939368709853920291733522)) (leaf 141304358969537)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 59930430972003)) (leaf 53331750395977)) (.fork (.fork (leaf 113811198697607) (leaf 46734412161093)) (leaf 57269049))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 4473337)) (leaf 140200686117039)) (.fork (.fork (leaf 35738356228129) (leaf 4407779)) (leaf 56498907))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 54319569)) (leaf 4424161)) (.fork (.fork (leaf 4276601) (leaf 123709622460577)) (leaf 4227357))) (.fork (.fork (.fork (leaf 50419701) (leaf 123709085573325)) (leaf 45631544647683)) (.fork (.fork (leaf 4374813) (leaf 123709085573321)) (leaf 136903761928345)))) (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 4292961)) (leaf 48934106603603)) (.fork (.fork (leaf 127008828317795) (leaf 53331750412305)) (leaf 472369652513))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 443375084243)) (leaf 56892171)) (.fork (leaf 4497955) (leaf 134702322065461))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 20 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 19 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(monoC true 21 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 104, 80] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 139105066262651)) (leaf 101716973494325)) (.fork (.fork (leaf 57056031) (leaf 127007486189767)) (leaf 95115071070253))) (.fork (.fork (.fork (leaf 4555263) (leaf 96210421899279)) (leaf 53332690001951)) (.fork (.fork (leaf 70926889607261) (leaf 53762445)) (leaf 55024167)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 4473271)) (leaf 139103053652125)) (.fork (.fork (leaf 623) (leaf 4342041)) (leaf 732911280207620468745741565960))) (.fork (.fork (.fork (leaf 57285435) (leaf 95118293082253)) (leaf 51944013910)) (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 657)) (leaf 1158778375661147563935220793428))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 55417431)) (leaf 123710025162959)) (.fork (.fork (leaf 88521357598865) (leaf 4292989)) (leaf 69827243728959))) (.fork (.fork (.fork (leaf 470893077275) (leaf 95118829920301)) (leaf 4407783)) (.fork (.fork (leaf 693292364427837485998026178580) (leaf 437468783299)) (leaf 4243715)))) (.fork (.fork (.fork (.fork (leaf 399346295515) (leaf 124808731320451)) (leaf 645)) (.fork (.fork (leaf 4522423) (leaf 117110136348821)) (leaf 5218911))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 85222151577731)) (leaf 70927023743073)) (.fork (leaf 655) (leaf 131403384971311))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(monoC true 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(monoC true 15 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC false 10 20 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 817101480593356630685620125706)) (leaf 871577492225609516479488393248)) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 119311307448473)) (leaf 132506789159081))) (.fork (.fork (.fork (leaf 4538837) (leaf 132504104607917)) (leaf 45501833335)) (.fork (.fork (leaf 35737416622125) (leaf 125909316690019)) (leaf 18143888220177)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 1134023806189564056888371396682)) (leaf 96217938911367)) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 34636696870927)) (leaf 35736342700049))) (.fork (.fork (.fork (leaf 54352341) (leaf 881482221023039860632889884708)) (leaf 138004616012003)) (.fork (.fork (leaf 76425118900227) (leaf 47832447000599)) (leaf 18143888236557))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 812149115899473287231209766920)) (leaf 56531679)) (.fork (.fork (leaf 4489697) (leaf 461630923525)) (leaf 67626341195803))) (.fork (.fork (.fork (leaf 4489723) (leaf 4374811)) (leaf 955748349207967563039883952259)) (.fork (.fork (leaf 99509359501333) (leaf 1105924)) (leaf 4424141)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 70926084087873)) (leaf 464718308107)) (.fork (.fork (leaf 464852542219) (leaf 4366867)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 58384741) (leaf 56154801)) (leaf 52435179)) (.fork (leaf 123709085196433) (leaf 1030033819615609698666218192928))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(monoC true 19 6 (by decide))⟩,(monoC false 30 10 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 48551697)) (leaf 48934106505241)) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 970595771292620742025836265480)) (leaf 52617555))) (.fork (.fork (.fork (leaf 673) (leaf 1084492905179650891422031331382)) (leaf 66526426865737)) (.fork (.fork (leaf 139103322218653) (leaf 18144022454287)) (leaf 50735906884)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 123708011454621)) (leaf 66526426767385)) (.fork (.fork (leaf 21441483431939) (leaf 85221748859011)) (leaf 4309293))) (.fork (.fork (.fork (leaf 4325659) (leaf 762606125262424593148619816980)) (leaf 110512261111943)) (.fork (.fork (leaf 121509793800269) (leaf 103916265447477)) (leaf 53401953))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 4334095)) (leaf 123709622493385)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 822053844696854088489839919116)) (leaf 970605442699177659059233914888))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 4440541)) (leaf 439079592649)) (.fork (.fork (leaf 31339638497305) (leaf 99517815234611)) (leaf 4211015)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 53328528793617)) (leaf 4407731)) (.fork (.fork (leaf 57662313) (leaf 53332287234073)) (leaf 70927023808625))) (.fork (.fork (.fork (leaf 48453926946) (leaf 911196409186092210183895384112)) (leaf 53942691)) (.fork (leaf 52615425) (leaf 55990941))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(monoC false 9 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(endC h 40 false (by decide))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (missingC h 33 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(monoC true 4 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(monoC false 31 10 (by decide)),(monoC true 18 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 4260217)) (leaf 1059748007188411278803332268172)) (.fork (.fork (leaf 17043571204103) (leaf 4538849)) (leaf 140204444672231))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 29139004497941)) (leaf 58006419)) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 141304224768237)) (leaf 698225385127853240133640929290)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 4211027)) (leaf 141304358985975)) (.fork (.fork (leaf 100617059377319) (leaf 1049843277800703140339202981928)) (leaf 35737416605713))) (.fork (.fork (.fork (leaf 4571543) (leaf 841863304062557166928214507588)) (leaf 931005867666333555936184696888)) (.fork (.fork (leaf 58399683) (leaf 4555257)) (leaf 70922862583841))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 4309251)) (leaf 138004481663099)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 127005338443943)) (leaf 87421577486363))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 478275953455)) (leaf 114912724066449)) (.fork (.fork (leaf 464449839883) (leaf 53332287348761)) (leaf 56711925)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 54155709)) (leaf 4227413)) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 4555261)) (leaf 4538755))) (.fork (.fork (.fork (leaf 49796268086) (leaf 140204444672215)) (leaf 48588161060)) (.fork (leaf 4555177) (leaf 466194883345))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 31 11 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(monoC true 22 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (missingC h 17 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f246c9879f1b4215e26dbcd2114261dfc2fb8dad0cd613746db8d771a3e36a41ca84ef06aa0f94321851b05be053c6da4db7868a10f41aa4db58b4e08e26d6c9e11a3e36b26d9c2d11122342c68789e89b630a7411c4daf93c236b653082389b5335cc5be8c7118de0b040da87cd1af136ae6c88bff17fa2fdc6d58bfd17ee367417a8cbd198236a43864dab965632fc66282f50e1a1fac0654da9978a1fac14a8da7961e36963308b4e9b4735c44ed8b6f18022ffc0368473147a15e459588dd08a2368652d84909b3f2e545fe8bf709a61bc401a8d989b3b36441ea80cb112a1fac330870d169e331c14a8bc49b0b1adc33584dd087a0d525e2cad71ae2276c08388dd011628f45e285789b37365c6c88d9b0bbe2c3c3308991019635f45a78295011636142bc8bf119820bd26c2c76d0bbe2c3c33080cb132236126cdcd911b2e26442ef80cb17ea2fec6ccc2f5197a1c326cbc76d1b2309246cac963052a2b5c6c98d95178a36426cacd950642216c4b1839d052a2cac0458c990af1365608389db1ae1364e5e38d9196de35c451e8d8f91ba276a6c6c345087a13726c5c4d31992330c5ca80350de236263868bf105e9361e24885789b0b1c346be8cc7169e15e414a808a9b070a5c0374d7f95aa35fa6c0c7291aff21cc2564d7d9afa2fc45fc82f5197e2caa6bec70d197a331417a8bf3165535ee2638c6d111135e62638d4b111135de57d8d75950235ce5be83be9ae31ef43434d6f8fa618226b6c5cb0c1135ae54386089ad31b743044d67858618226b2c8810c11358e25f86089ac3192c3044d5f888218226aec03d0c11356e59f86089ab31e343044d5784fe18226aac60908fe07c26a9c609061207c26a8c609119207c26a7c609138207c26a6c6090c1a07c26a5c609080207c26a4c67d0e29351e13187149a8b11ac38a4d4380c61c526a0cb670e2934fe46287b30c1134f646283b30c1134ee46289710c1134e646285af0c1134de50a88c49a6b194c4624d3384762312698c043118934be5a288c49a5b1e5c4624d2b92ae2312694c5931189349e18a88c49a4b141c4624d2390122312690c8c503c613f268fc8c505ee13f268ec8c509e213f268dc8c5165e13f268cc8c5128613f268bc609041203d268ac609082a03d2689c609003603d2688c609174a03d2687c8c5119e0ff2686c8c50a0a0ff2685c8c501f60ff2684c8c5138e0ff2683caed0e2934161b487149a0724bc38a4d018ace1c5267fc1510e2933f6514871499f719b438a4cf984a61c5267bc8250e2933d622d871499e7015c38a4cf1887e1c52677c71500760c12676c71516760c12675c71507160c12674c715129e0c12673c7150b0a0c12672c71504fa0c12671c71510860c12670c18d01e9337e24e80f499bb024407a4cdb95ba03d266cc73301e9335e00f80f499ab1ff407a4cd387c603d2668c9a901e9333e27680f4999b03d459389bc999703d41be89bc999303d42ba89bc998f03d451c89bc998b03d433f89bc998703d413289bc998303d423689bc997f03d403289bc997b03d45b489bc997703d446983fc997303d428483fc996f03d407f83fc996b03d44e783fc99671fa438a4cb187a61c52657c98f0e2932b61fe85dd01e932ae1fe81c901e932a61fe8a9f01e9329e1fe86ef01e932964ec83fc9947082c1fe4ca1974e0ff264fc7f907f932761fe8a310001326e1fe825b000132661fe84610001325e1fe805d000132561fe87ad0001324e1fe83af000132462a381f0991f04c40f84c8d941a07c2645c64f03e1322611a81f0990f11140f84c85968607c2641c79103e132061c881f098ff01f40f84c7d958e07c263dc30f03e131e628181f098ef07c45dd860898eb07c4407860898e70fd40f84c7183e20be43044c6f83e22cd43044c6d83e2252c3044c6b894e0c12634c09d0609319e574830498cb1d041824c63866a0c12630c8f30609317e2fe84fc98bb1c2c27e4c5b85e613f262cc8b709f9315e27e8685118931560f881531379314e0f88a2b137931460f8866f1379313e0f88255137931365c88304989706641824c4994ce0c12623c6bf060931161528304988721a41824c4189460c1261fcae3060930f639c830498770cbc1824c3991d60c1261bc30500f61c5261ac305158a1c52619c719060930c6182830b0e2930be18280f70e2930b618289c30e2930ae182860f0e2930a618281f70e29309e182880d0e29309618280ed0e29308e26a8304984317c44de4c1f955e26f260ec7031379306e17389bc983322b44de4c1789ce26f260ac0dd1379304e58f89bc982320a44de4c0f88ca26f2606cb631379302e3d789bc98130ec44de4c07937a026c07a4c05937a2b9c07a4c038e7e26f2600c9bd11e203d25ffc9bd022e03d25fec9bd0c5a03d25fdc9bd084a03d25fcc9bd004e03d25fbc9bd170a03d25fac9bd078a03d25f9c9bd130a03d25f8c9bd0ba203d25f7c9bd0aee00025f6c9bd02be00025f5c9bd147600025f4c9bd0d0600025f3c305072e1c525f2c17f06092f8e145830497c321441824bdf80022b444de4bdd80021c944de4bdb80020c644de4bd9832200025ebca6300012f5635c800097a70a7c0004bd190ca00025e7c00114060ff25e6c0010c8a0ff25e5c22f00012f26000894d07f92f1e0008a4907f92f16000869b07f9) (q (ReplayFast.packedGroup 6 0x19327b4c9731ecf158c0014f198fbe15b478c4f659cf61f8c642821e9ec7283c02f4f61887a3cd27afc46902153d762748ef3157d3d6e74386709eb3353c6aa84c706aa284c36c88230a7e3d5e5ce8b169e4b11bc7924f559046284a7a9c98909993d462d988f49e9f037c7a6c16507fd3c0e7378f029dab3b546cb4f4b8a221b3c1204f4987ee1dea7a3c53f1af312ec36c897f1af13d16734882e9e870fdc5724e07994e381a749ce9306a93d0645089189e7f0cf43f54f059e0a0d5279ec5b30a553cee3ef8f189e730b945904f379046218a79ac4dd0cd53b4e7698ab89e6738f45034d939c22364a798c42106613cbe19e816700e61b42796c16700e629e26c0ce5d1b013cae5948b6a9aff32246488d81891a215c6c081551afd3ca65d68f27864e063c74dce9b1aee0b7a78ac0bf13123c544f74f258d9204f42958f238fbe2232790c4d307aa0cf4785cf0b0da13c7e3ef846f1e3b1b242954f1b9dde1dea78cc2cd010135d621e8d7501713c5e556892a9e2b1b24537852b02f61f7c78882cd06220202789c5ed0f693c465a08e230f1d3c3e45d89449e1b2c3c2ef853514f23c2e03989c902ce235430084f29e1313cc0b380729e0f10840c94f059a9e35542638d8d942635cc6c6866a9dab3b5415c4f039976343c68a81f89e032ae477fc87701d61a345b94e9b84a2053c74d84dc9dfb3a0428c4efb8e1e3be659882710f8212c46cb4ef79d1614d443b8b730d1a03ac55c8101109e08f432a86a50a1623541f88601117613cc4a2816708f201cc0d786d115ea0cf401a87eb09a62c3c0a386611afa296c6c38b2b169e0a5476083129deb27bc4c44ef38bda07ca778c90d06f13bbe1fb8a249ddb158c0a54ec399623b0a775cebb0ccd3ba670881ec9dcf0ac4772c9c903fe23544d94ee398ea1202770c9df18560c9268dce131a360fa44018373163a24d43238e01194e32ac6784d9d9b2236743f58b2b198a1c3264fc607193e0c02609c1a718260aba76fcd7113b6041c6cd853510ee2dcc34680eb157204044e44edd9d3a2caa76dc87713922dcc080868d157203aa76ccdf11cae0d9c3448de711713b5e330889505e93b565b9868d01d62ae4769c10113913aa67548bc09da339c41888a2f1c1605ca75fc3ff1d7e0792767cebd14493b3655688969d9710240b28a3e9d933a04532870716a9364e71a89b89b0f2f246c38d929d8f37c419188ef08e935f61ea879f08a2198458788950fd635f2762c6d713713b0e3c481e49d83325c64d8bc49d7f2ab41014ebd87ee2f0275dc90d16213ae60a585630d153ade21084b29d6b2ab42044eb38bda1852758c78912513abe1bc8ead921a08ca755c77b1d530fdc00a4ea797823a961fb8bb09b43327464d8b2b17922fe46c985791b4212446be8a5b0fd63a843cf4ea3969e2caa6d3cbf117e61c3459587eb1b4d3a8658786609d3f36442ef853503bd3a765a782949b2f077c4fb81cb1b2d3a6e5098d4d1aa23a6c746888918da3a6274dc2c1068a10f41aa4e99898e0d546b98e97868a10f274ace8d11113a4e1608345087a137422c866b162e284c5ce8d4d1d2314fc36c84c69d1f08f405f898913de21c45b58b290bee1adc6d6851b07ca13bc23786c90a561f7c446813d06253a365be87cc9ae735cc0da4d759aea02c2745c9911b2d36460658d909b2b28846ca4e898f7a29d2743c0a915e13a163a3833a9d0723e42974e81823e27c273fc637044139f621880309cf72e3c3f24e79879e263273bc5db038939d654e86ec9ce70b444484e71899e031a737cb090ecd39b61ae89209cd7155c0a04e6988960132733cb490f3139961cc895c9cc7166c0c14e6194ae1a9a72fc28f10a9397624580889cb704144ea4e598c32081a72bc413002d39565d187f49ca70f6c4ce4e5195521bf2727c2e3114d39360e78d7e9c972a8c6bf4e498de635fa723c2db1afd391644e8d7e9c871ef41414e418f7a212271fc7bd090538f66bf84ab0e2938ee6bf80a50e29341e6838d7e9c7318cc6bf4e37843a35fa71ac42d1afd38ce0168d7e9c632e2c6bf4e2f8fc235fa716c3cd1afd38ae4c58d7e9c53175c6bf4e27838235fa712c31b1afd388e6bf88d71b0138866bf850d1b01387e6bf89d11b0138766bf82051b01386e6bf840f1b0138666bf8b9f1b01385e6bf87f31b0138566bf89991b01384e6bf887d0e2938466bf84b90e29383e3de80849c1b2b3c6bf4e0b8e4235fa704c3171afd381e3de8b929c0b1ef450f4e038f7a197a700c7bd0ade0ff26ffc81d1b0137f62298d809bf701446c04df996a236026fbc7a11b0137d61d08d809be736040198304989b31346c04df19b021f9c1824def961636026f6c7691b0137ae1af8d809bd3248c6c04de78ab236026f2c1431b01378e50d8d809bc319746c04ddf848636026eec44d1b01376e6bf87f71b0137666bf83dd1b01375e4cf8d809bab36042f58d7e9ba736044548d7e9ba335fc2718d809b9f360406c8d7e9b9b360458d8d7e9b9736041b78d7e9b9336045af8d7e9b8f360416b83049847308c6c04dc59b020bc46bf4dc381ca36026e0c7811b0136fe49f8d809b7b1d942ea863110e20ab44f7817b131228bc26680809b77246c1894db987ee16c26bbcd770c860d526dac8ef1b0231346248d829b430f5464e8c9b192e367444a8b2b0cc2) (ReplayFast.packedGroup 6 0x332466185351d3e3a2c6c44d7988d214627e3cc3b1be2260c23488e104da3f1c24b4ef982023be26d7ce851baa37445bc500399623514682878903ca0e8c78b82029eaf301412e4d9f98c61f545088622a02b37947964e8f969e1ab27bdc1b318ca0a6a7cecc7713923e7405f898913de21c45b5893d15663dec6d681df02fa1c8c1f888bb128a11e40d78af51d1e40546cf853f028e3e8c7ab85f72006368a747cf9d017e26244f7887116d631dc7bd8f77139233e46a9839516523a3c2fb86a51b5e3d5c46a88a10a7e180448c8d7909e6059c03981df0da20cf46ce8e8f0d4a3c840a38d7d14b637cc6308dc719ea33cc806900f1b36234429a821914f20fb42a68c0b178e01b46c34c0b9bca33cc61a8b7519ea30d40b4857d18162bf425e8845128230cc096826c9b3b2f245e78bf517f62dbc6cc8bc51b3a198414a8cbf1d4536765fa8bfb1b3a0bd27d5cafd108a30ca7d6c06d08e62dbc7444c0b948215f41a384bd05522504136806f182a302c6014dab8d2615f27cec9c9047a1a9446a860109e6059c03986d103be0cf467a8cf319f233dc61a8d531aa231dc7ce8dab11a214fc7bb90151af20e545098b6f1f5a3eac11e86a51e42051c6be8a5b1b0e2cac76a83ed1bca308c6f88edf178a213c14a9011008e19545a787830eca0c4c330901b0baa347c31880a30f6e0dfc5598db11046228448c821900de250425e857d0a9a2dd26d5c9c9047a1a9446a860109e6059c03986d11aa60cf45b78edf1b56213c1ca80470caa1d9418985d50c62028c3db837f1f462aca810c93d16d5407e43889eea03b308c139501b8a2e124c6cc4d759aea0d5280cc7bd048d3bd605f88711de9400e3bf846f0d9214ac3ef888d1aa62f34189813d03be1a9476f884f0caa02fc4c489ef10e22dac59483951b56400c4e450179cd6342c686833ea02b31bc6388d78a02715246e887569fdb396c7f64eb19a8a3ac27c9c35518ea31b44448d571d1a1a741608373068a08c421e8cf111423e4a808c04f0b42061c6c3845116553b3667889291d9a15026d6c6b70a360f940718267034a0cdc01586e9142e246c44683130fbe36b429585f70d921dfc237500f9d1e295476f81dea01b041c4ed8d70a0173a144b5853b1fd53a4e74990099b1a3a52803c85f08e1401632a82889b5314fc6278c5318de31c46d48d790e9a0c0c05c8df903e9400e46a833d20031804784cf090da13ffe4f98fe29b330f5458788950fd636627b0c3551ec236b27fecc630846042a7fdcd0d1a12352439689289ff31a9411e80bf131227bc4388b6b16520e5474bcda91d2e0d527fbc23d0d49369676f81de9b4f33346658cc919860f546be8da714b60bd46c388951b4a2caa7fac0771ba625e26bdcd531a9e35ce1608d731d1a35ea780c1011e013fce2b1840c9fe336442ef853503bd3fbe5f0872f12e93fb64b08d929b0731347308c3b1bd2148c6c14feb89f2387455e4fe39cc237c47f14fe992261c6c0994fe79d023514175809516a93f967408d4505d62b845aa4ed981a6234461d89f31db13f8e4ee8de70d113f8672a81329fbf33cc728879d0afe32c43a48e671fa63aac0f24fdd9ca230f432b81a69fb729544684fd985821d327ebc1bd12fa2afa7eac51b1d36347411c4fd39a12342c12f4fd186e62edc6914fcf835e2bd27e6ccf51cc2341c5d88a250bf623945aa4fcb9cc2341c21d85fa9e3f0fdc4db4dbb872a3ca413381a5066e00ac3748a171b7622346db8f1e9b1b352c6a884c71b1a0d527e4c4711f8f217c1c14eef9dde26da7e2ce611a0e16dc04a82eb0bf62d547e1ceed00193f0629a8e8b0e193efe014871d16c93d8e0de8f629f7b3dec6368e929f771a4c1834fb99d7a09ba7bec1bd1ef93c166aa8a130cd63c1426e4f2d89e63cb41f64fb7911a04f27dac42101853c166a98f0518da3ece44483551d1a3ec621e82c106893d5e4f08a6110c608e468e8a1306aa3d5c4114faf9bfa2ef26d8cdb1041d3e9e2e28fa69f57326c7d54fad993a3eae7b78ede9de33bc45884fa98a7e12ec7d3c6d912fe35ea7d1cd211426347c7d1820e9f4b39a41304fa386aa2e7411c8b171f43208c14e4f9f90e2046a7cec23d14aa3b7a7cdc347001231ca7ccc9e10bed3e5e69d8d3f0d753e566848d0b10553e3638383b91f193e4e6a289189ee301d47b84f7b9eee137422c866b162e284c7bd83549eab39c45de4daf93c236bc4318d1d1ea93e462f681fa9f1f16544684f8d9a12342c6868f751f0214da7b8ccf31c221c1c3178f7100a53e2e6d685f69e4b3c941894f898d9223d41424f359e6a284a7c3c9c911aa18027c2c0b9098e35cc3a64f83887601c27c0ceb70edd3dfe364852b0fbe0b3404080bf1712212c4c489ef14de3c540bd864d062213940668f749efb0d4402f4f7b973a35447bcc53f111225fc25d4f778b8a0b041a2843d06a93d6674986b70a360f943bf84ef0bee0e544f08f5910c53dd62b08cef02913bee30b8efa9df3079c77c4f279e4e00826bbcd770ded365e15c8d969e533ca41774e9b9d36169a7b9c355123210f44504f719d9e0c026bcc5c51af13c3658b8b9d06a93b5611e86a50a160fc445d894508f216ec76a8f0d067a213c330865506263b0474e8da09ebb3d745b24f6f86263db632a884e9da338f46a48e4d140e3b441a48f6b87ee))) (q (ReplayFast.packedGroup 6 0x3f4e7338fd29aff39746bf4d939cb6364a6dace611b693c467388f109fd73a147f54e0f996a383a771cdf31dc53fd67428ff4a027395480950339ce226fc6ea860a9dc33a047704fed99fa3fb26b9cd7308e540c674083a2a05f308c6f58b74a05b05ec53789ee9e5f158c3694da79cc201bc15986889b0b382c6c24d999b0e19846cc833d03bd362e72e891e9f4739742a94e0d9c1a0fc445d894508f206bc0ef8af51b0e19846648cc317ea2fec17a8fa30e193db6780884f139208f432a86a51eda362c46a8295028e18046d384f31e5e077a762ce111cb60a4c76250019a8a288a752cea5136d362e4e48d8b11aa400447f502b87ee223a812c42b05993e4e4f98c3b1fc53d7e151832d1b6132ce2c789ef106221c276cce01084224d2811ce6b02454036190900c9f9f22ec4a284791f9d409e0158ef7866e35ee0d28fd584ce3ca679480e307ca3f541a28d7b0a363bdc35b4e0d9b5a1c8c4e44efb9df62722746c3e509dd3c064e48f011d3d3dce3db8fff8146368631890118baa36ee3b28d709b5b05f45e7cbcf1b5a35f46dd4ef79afa0e525e7cf051b5935c6023884f1b493b7e76f884f0caa32741894d9b9b36077a76fcedf03bd3db676083129d3b3a747b68d709d3b326c1894d9ba01a14d46cd4d719dbe077a6c7cd8f1ae13c867908e9d179e3d82790cbc91ae62caa7b0cb6f178935ce6b98f6101ea29ac1fe4f619ec226f44c380f49ec3000454983fc9ae735cc7b080010dc60ff27b0c9bd078e03d26b9c0f503460ff27d3cc391cb6308c5508ddf0d1d3e8e01a88949d473a1417f4d879d820a5464e8c9b0f3e2d3c52d8d87165536c66d8889f1b62369442780470eca175431880a30f6e330c751839506fe2acc7d1853f1f4e2ce46908a131ae60d147b085f716522dac43889ef131202fc11e86a5197a3b0414a8c9d1936272446a860109e6059c0ef80731e423bdc36881470e1a0cf48088da1169e157c6d28a551ffe234276ad00d1b3614d40ef501b9bf20cac2df4fff962a136c45c8783188e3ffa6d8ccd51b613e9e7d384baa0530c8c62389f308e936c66d2884f008e1d942ea863101461edc6618ea3072a0dfc6908a131ae60d147b089ab00822acc7d1853f1a3e36c44119029203640a46d2884f008e1d942ea863101461edc6618ea3072a0dfc6908a131ae60d147b089ab008217dc5948b6b10e227bc4c480bf047a295435283cb055a2acc7d1874d0a7e355c34e837308861dbc7608295193a326c76a8f731b4a08f452a86a51f4614fc25d8cbd1d820a5464e8c9b1d1a25fc36c827b1582131c3ba862b1706272446880b911aa383430084f31cae034c3b9816703be01cc7908ef70da2051c386833d202236843c18b4f14fa157c45c810d1b82087c60e87569ee722246368a8b0786131c4e480b911a21b6446a8e0d0b8a18042b48ac109e6395c069877302ce077c0398f210da2051c19e90111b421e0c5a78a7d0abe3d9408688b8a037406c2e78f72a037222474686d9098e108c7b950299b4a213c02387650baa18c405187b719863a8c1ca837f1a42284c6b983451ec226ac02085f716522dac43889ef131202fc1e582ad15663e8c29f8d570d3a0dcc221876f20523b5480d90271b4a08f452a86a51f4614fc65e8ec1052a327464d8c6d098e272436c88d50b8a180459c8ac109e6059c0ef80731e423bdc36881470e1a0cf480887271b42408c5a787830abe3b62813c8891d1a409c36c8c6b098d40a66d2884f008e1d942ea863101461edc6618ea3072a0dfc6908a131ae60d147b089ab008217dc5948b6b10e227bc4c480bf07960ab45598fa30a7e347c6d888231aae1a741b984430ede343468490291b4a213c02387650baa18c405187b719863a8c1ca837f1a42284c6b983451ec226ac02085f716522dac43889ef07960ab45598fa30e9a14fc25d8d1f1b62208c6ab869d06e6110c3b78e3b1a1a342480d884b1eea32cc736824b186e33946738ceb1ebe1b642638c6d12623e4c4448e0d187e25fc05c89bb1b3d40a6814888918da4094263884b1eea1b646598e6d049630dc7af4eb19a1a342475850299d1a409c36c84c718c63dca7afc5c51d1a26ec4448355087a22847af4e0d9a1e34240bd8e0d1c9216227afc919187e3d7a813c4bb1a1e3424746897f0db220542638df31dc6376c6fe817b1c1a1622812cfa30a7e34845098d1f1b62208c65e8c9d193631b4263835513921b6421e85c511422b0448c86d503be3bdc38687271cae00ba811c8df14fa00ba80dcda5109e011c3b285d50c62028c3db8cc31d460e541bf8d21142635cc1a28f61135601042fb8b2916d621c44f78989017e0ab45598fa30a7e355c34e8373088632f46878d09193a326c3ba89670ad2131c0bd86d91e2217147468e75158222244e481df1dee1c343938e5717193b566868d09109632cc6a2824a9d4732f463784c71b4a213c02387650baa18c405187b718e227244448ea31d1a2acc36c853f1f453a8e6618cc1197e24f41bf8b6b072a21c45fe81df13de1c344c480bf1ded302e735863a9b0b39c46878d0902ae39244a94fd58a363f546c28a12a01f1c8c1f84d7d98e231bc7494d9d9d0e21b26c8cd9105e936266548cab0d753a2e6f88121187609b27f8cff103be14d42ef8e8b161e1c346ca8bf111721dcc17a4e9f83be) (q (ReplayFast.packedGroup 6 0x259424c4dad939207fc6d6872310153be64e48ef903fd403e4e48dad201d3c3e1f68f0f08f216ea6cbc3ed1b2e03ac3464f3f83be3cfc3864fc19f82077a7e7cfcf03bd47960ef833d07a93bee0ef85350bbd3ede17a88b90de2157a6cac2f5117222546ca4fd585ea1bc40a34fb19f620d527ffc3950b1e3ffc59480669e4f0e540208f2709dd3a361ca851b1d193cae79583949ee73dcc1bf83949ea305ec1428fd51ea140460bd8285202229bc08d4da19b420ab40bd4f3d82f63f5479e4d7b9af61d0c1424f9f850a3e7c8084ef78626212c77b842b1f6d409e1898081204e2a5c09e5005862623448028efa9e470c4c791813ca3c700d43864fd99fb202e2794cf290d02163a8f0c8310b1d409642580811dee40928efc84b171202fa6ddcdbb0796212a7a9c0811ea635c28eec0e71752238c1064fa194263e8411c4d77942624646bb866a9e6f3cdc50951db94c208e274dce9b04714766020851b0ffd3e3e02089e113552f3e5e78f8e9867217c34f8c32a09f217c5ab904e9797217c43f8bcaa3af217c24251d590be125a8e9c85f128d47463498276a39f1a4c5ad51cd8d261ec28e5c6930105472634982c8a073059408790389aaf05944a88d569a4705943098d2299e305942a08cf0a38f05945df51c58ac61d8409d51c38ac6080469151c18ac604ac6784e018ac622ac70051bf8ac6268a8dec563007d46ee2b183a6a373158c41c51b78ac613428dac56309ad46ce1fb8357027538961fb80871c4946c61fb80db1c0146be1fb88caa35b0fdc06451ab81d205c46194c0381d225bc6014f5781d20ddc7ab51a981d22cb28d3c0e90f0d4696074826898e72bbc4e28c729baf2bbc30d8dd6a3472bbc5268c329dc72bbc2c58ee2a3432bbc2d6519f95de089a8cecaef0531466e5778b4aa3332bbc3c2519795de0e128cac611051a38928c9c611121633c2667c6110bea333a8c8c61103a638028c7c611120d463630881bea317184416951898c222a6a8c3c61116b1461621080232071460e210854f0275460621088b1199d2f3621088db179945fe21081c6a2fb10843ec517b8842132a8bcc42116e141163aa834d208941363aa83e1209945de3aa82a9180545d63aa83a5209d45ce3aa8909179545c63aa8036a2df1d544ad516d8eaa0f5a8b5c755146945a63aa875ea2cf1d5445f51658eaa16728b1c7550c514586350840318e5457e35080191bad457635086c51805456e350874f1795456635082811dc5455e3508a331ead45563508ba0a2a71a8446351518d420bf28a7c6a10f454536350815ca2971a84566514991720b541b151479172134c2af514591722c3c6ca4e8f96561e0c2288186a01b2cac3c18e8f2019450e4868a4b1aad450648680131a4544fe4868ad31c4944f6486864719e144ee48682ed199d44e648687791c0144de486895ea26b24342805133921a0752898c90d0f2944be1639044a25b1304822512b97864112894c9551dc5449e5278ee2a24b05d47715123908e3b8a890c8151dc5447e07c8c72a23b0e246eb511b8b0630ca88cc4172099445e0ac8f56a22b24dc7ab51138cee3d5a888c6991ead443e0cf8c02a21b0154827510b842640e2884c5212071441e4f39038a20b05bc6ab5103871a355a880c5871aad43fe05d813aa1fb273469150fb890e389287cca0519e143de0ed8ccea1eb1c2466750f39562333a878c6ff1c0143be1078ab2a1db262405f50eb8a160fc2874c4d3028d439e04c85250fad43965468b00a1c708dc0bb50e1919a10126cbcb731b2d363e2d08d8ea1bf296c6c7c4911b1d3dc672d8f709f9b3a047e6502f9cb640ba7c6cb5d1d0235144a48fcc9ec7399c7b14fbf9cce3efa7f4ce551fd1406e742901a9fdf39447f74c139ca2304a7f3ccf91fcd3ff67408ffc9b3f3a046cf4f839cf63e0a735ce6b1f193ebe7388faea1bb39cc32450db9ce2001286cce8116a9435e7408820a1ab3a043d250d39d02115a868ce8704ad433e73d8070a19b39ac19f50cb9cd614da864ce6b1201431e73589f8a18b395458150c39cae1fba860cc37146d42fe5f38596a17b371445950bb9cea0a8285cce75032942de7288974a16b395c2f350b39cae00e272ece5d143142c672e8658a15f395448950ad9d0a16fa855ce710b1142a674288c0a14f39c44a950a59ce205ca851ce71071d428672a80a0a13f39cc089509d9ce6085a84dce6708cd42667338b64a12f399c12f50959cce017a849ce670cf12f365e68514a1233a145bc508f9cba0612846ce870e79422e7428710a1133a1407850879cae2e6a842ce57132d420e72b83d8a10339ec5c6507f9caa04ca83ece55069d41ee73d821ea0f339ec31a50779cf610ba83ace7103e941ce74283baa0e33a143e2506f9cce027a836ce67095141ae7338aeaa0d3399c15550679bb62652832ce6b09b1418e740810aa0c33a04311505f9d0e28b282ece7b0fc5416e73d802ea0b3394415750579cce21ba82ace8111c1414e62b89aea0a33944538504f979a25a2826cc071341412e72885b4a093394436550479ca2069a822cc771221410e73580d0a08339ac44d503f9cce20aa81ece8100a540ee72881e4a07331dc5c04da79be2369a81bcd111cee296281acd131cf2224a745ce611d153d5e6268f569b5339c46d4501d9cb640727cace671f29) (ReplayFast.packedGroup 6 0x371c18184fb19da33ac6738ce51cce403c6db90891022001c0f58f671dda46dc8dc91bb237a3f44720863f164a435473692ad093630a46138bdb17c62dbc9848faf21b64a9431388e7036e2fbc0f48abb0c06187c793919f1796300c1ef883d117a4874603835b21ce2c1c3ae83750bde1c02873cc99240a439c231819ca1cf439c87290e321c247b438f82fb0d2947b68f691eb23d2479c98590191e1e4c348f292cb23ba38248a3530d82c20e040eb80e11645498e8a392631b294c2e53f91fca61333b46758ce71b8a372c8ca8cb9249e3b643dd87cb1b114c1e68c8e9aa60b34e461b8e8d0d6e37fc79a8f771aea245c91e53039d1a1adc69c8f351eee30dc73e92aea6033a3435b8d391e6a3ddc61b8d431aee4bfe09b92aea183289474686b71a723cd47bb8ce7186e376c6af8d27220a43040f0923d1cfa245c86a88e91ae94bf65fb8bfd1e7e364297dcdd91c6238ac97b8dad18764be6219920aa5ef2f3c7c352f59a9e43ca979d0891dde40c2978cefb1f82451465e8ad91b214bbe67c870720794bb674392e91aee33e4975c70721b14ba64c1821920114b9e7a9901f0efe3cac2378f6d1e3a3cea85dcf5521b642ec27b83a922ce39ba85dcf5521b613dc85d52e59e7e3642971c61d14860c4484b8f11122a3c0a6decefb1f8232f46c84d719b7a35c294cd1e525314b867868f36a5bf37f495252dda05a3d4a96dc72720ed4b666f3907ea5af220c96acde524194b4e0e6920ca5a32fe486281dd21bd4b3e1b08e02a59b2f9c82c52cba3ca3b5a964c6051d454b1e61e8b3910824b1685b8a8924214b0e28b84932583478c76b52bda3ca4af295fcfc11df62fc46c852bd9b2a4ad48a252bba1d22e548f18bf11fa94ae65e392b796de47d295acbf11e7d3dce8108f73203e43b47b652b3942248f2958c6fb1dc54abe6ff923ca55b2294955cbe509354aa621191209f5317147d452a79d364762952d0db1f5e13dc73752a39da63bfa950d0ed25254a7e59c85c523523a447ec80251bea44a294ecf231b0e49ec5ca8bf71f6e32f49435267a4ce3c3294dcc4f18a241ec40c9078a53345146ca9297997a3cfa94acbfd1f822fdc65e8efb1b214a4e11e8f6f0d4a4a46785926ea51f361c8a0528d9e823ec493bd2771d314a2e5fb8d9124f62ff48f18ed71b0e3c8c79f92898d4a3c2a943d27b17fa478c8a291471e7e361c942cf091e4649e2941cc7118de4a067ec8f8524ef352c74a500d8a4623bc6ba8f40a4ff2f3c7c38f0917fa2fdc750926da4da3cfa93ed27b17fe2ff45fb927d24fe2ffc5fb8cc5197a093c334900d179e49d476b527f8ee60b748f18ed7193149f693d8bfd17ee49f493d8b9517fe2fdc6628cbd029a3edc806527da4fa45148078bff17fa32fc93f8f091f0e2f3c0698fcf24ee403293fcbfd1e7d32668068c990f061e7c0c34c99992a32645e2527da3c6365293dd00f1f9d49e63528f86a4ef478c8a352759e164792939ce2f240549c60c58c3114bd49be5fe8bf71b3149b68f28cbd1dad49ae6008bff1ae649a61358e88a4cf31c463785c51e8d49969328bff17fa2fdc8f28f3f198e331465e8f611dae3b72932cbff17ee3a846c89263998232fc930cedd1ec1497e67d8f2d1b353d767338e111eb9363e0368579147a2cac3c182d5124e205c6c750299cc240a2744cb6f00da3a227f1c6af1ca2311c7f18fc912e949767408f70a1bf01b42bc8a3d1656114486f525b80da15e451e8783009e363a92ccdf11cc210cc3444fc59d0233e47e24f7d8b3e399c7be4ec99a8633e476450539b8e217c0079052a4af2f6c42f8049217d49566e386931766414a799cc7502ca2bfc79952539b8e2bbc2059052a4a3372457786730f51493e3088aa701a9493621084df01a9492e6e4875500b21ea2924cdc70d42201482952479b921a8422e87a8a48b31d448685431e65419e48687ed20cd490e48688a301a949066e381fd20a548fe6e383eb20a548f66e381ef20a548ee6e482590f5142f65f48ab5217948e663a83491e6548de63a80b31e6548d663a87531e6548ce1159066a18334e449d90c0a4631be406a501b9bde406a7f2c94919f23f92805c4c912da402a75fccfd1cb638dc6588e111ca21e742bf89ed1d7e0c027ebce111cb6167c7eb4ed198ea1cb4768522f996e394c1ac522d996e394c3b1522b9a16399454852299846396c41d52279846396c5ba4ec79892398476352259cca04e2911ce6313953d1662a8f449f4b31547d25221989e39dc4cd521f989e39dc2f4521d9d062e6290dce830bc1486673c8c510b31485e73b8d110d5148566f88e611069484e6f88e6100dd48466f88e6108e9483e6118e5b16e948366118e5b0d1d482e6f88e6104d948266f88e610d11481e7308d070bf548167278ca90b71480e7088e5b13713ba672d8ee8a403384472d8abe993f396c7088c9ea3ff396c7088300a3fb396c70886069d8734147288ec2a3f739dc6888290a3f3344473b88589cd334347348d17115d47de6868e691a2e0ba2737ce6f17de2cda703cbe70ac618e470351f580da15e451e879f21bd383e6e2890d109a383a8f9cbe7121a10dc70351f19b8a1a8c70751ef97ce08947034e419cc634247204e3f9cc6342471f4e439cc6342472151ed81fa1f1c25a51eb802227ec2f151e9900e033c40f51e78bfe)))) (q (q (ReplayFast.packedGroup 6 0x4348a3932fa3ca3e1c784532b980a361c6908f351f0e3ddc7848b3923ca36647c99146a643334466a8c05198632746908ec1113e1dcc06993211afa3cd47bb884126564cbc68f8f2b203e43b411e86a51f0e3c248f28d9921d22fe498d8e8ea65f348479a8f771082330c6db8c051cea32746878d091d822dfc0498d75265e3c44724931723c2407c876823d0d4a3e1c78491e51b3243a45fc931b1d1d4cbe6908f35021a3ddc4208cc31b6e11bc6028c9d1d8240b4876823d0d4a3e1c78491e51b3243a45fc931b1d1d4cb667a8e3313fe1cdc7518ea526114c7698e8f10a657361c8a3900f1f9e32f48f18b9522924ca268fcd1f254d4ca67608c9d17f23a3c991cd211e6a3ddc4209323185204fc82453279e7246dc6858d09192e3f4c992d09306c23812991cd211e6a3ddc4209318a643330c6db846f1e3a32f46c38f8b1f1e4c8498a90ef1e1a330c6db846f1e3a32f473a8da51a1e3424788932325264a1c8768b7f0126407c941931d23c14c8e73a8d091a1e3c446028cc31b0e3cac80f90ed047a1a947c38f0923ca3664874914716fe024c7ff931d1d822fe464e8e8f262a43bc7868fd90b8a210498d5321a542043494391471e56479480f931f9e1243b47fbcff71f0d4a866db846f1b4a368481692a11e554c767249316a63730f409f9048a63330f47d0c13f20a14c5e2218f31025e471c7b585451c7632747199317068627fc6d886bd247233ac7d053179c66427c7518d670d7a36c27c7d3151a3e476c7c753159b4a40847b9901f25414c4e6878d091c9a42aa7d0d195249b372492650efa1de347c6908fa0a62347244a0530f857e47f28eecdad1e12499284fcd0f1a16427a986c61d12ee433a80cccc7198a44e28f3d27b172a2ffc5fe8bf724c6478c6638cc5197a3d847db8edca3d3363435b51eb9afa1ada8f6cc4518924bdc79650e1873e125486752c99c8a1cb4534924525914aae5b7806d1ae64642607cc0f2555438e3ba862b22414c1e8458e491e7a4c1c6cd50e59e5a366a860d08b261239247ed8f3d1e452fa60038f911b363cb497b8e332611439e5b780f31cce403c8738365144a3bcc6cd8f1f1fd6209c79e8f230d4a3e1c5f48f2ca1cf435441e88bd233e3c3c873881120664b2c79092b919322f8c86050e79b2e3b4c7b790ed1fd6402c73a8827205a3d44794828720d1467e71b8a7f26160fe4779917d2306001c8cf521d9d1a1adc69c8f35186e3ddc0f092971bf648f448b8d751f6231b474a81371aee23a474d8b250c7e1d6c73e930119ce36dc7368229096e43547938365144a3bb47798d9b1e3e3bfc7f58ed3104e3dbc79e90ed1e463d443528a1d1f0e441c796841d179738dc8fe519fa01648aa982c365144a3bcc78f8feb260a2fa671b930aa183210461e911b121e411a981d2cb162a451a982c371104e451479e8efb260f3c8c93c8f2ca52f34e479a8f77137630dc74c8e931a8635dc61f887b026e35e2980ce8d0d6e34e479a8f77060613ec61b8ab726023a642708dfd255e04dc6bb8d45252e138455b8dc3255a14a47d7529797de2dbc74686b71a723cd455b93011d3213847bb8303252e4c1c70e8e8d0d6e34e479a8fb1156e4c0474c8c6d1d2a30dc2708f771bfa44849828e9b0c7e4abc09b8d77164a35143ad8e87260613ec673900f1b6e39d431385291fd63c9c24d88111e3e2f8c7b3903321824c2c45e8f0f2596326294bcfaf1b822dbc9838e1d1d1a1adc69c8f351f622adc9808e9918da3a5461b84e11eee37f489093051d3618fc95781371aee2c946a2875b1d0e4c0c6738e67201e4a5c006881126123fac5f48bcf0c563c9c1b8900b24c647947878a7f26160fe475e917d2306430441e922a97d32adc61b8e8d0d6e34e479a93011d3213847bb8dfd22424c149818fb118da3a5474d863f1d0e4a5c4088feb1ba2372c5b792af026e35dc6a284fb0f163e1c78491e521d2498c1b88be91e4e397c03587bb096e126c5ed8be3233e330465f8f6106ce3a3a8cfcd9125963bec79f91f51dfe3b9400592a497d33a3435b8d391e6a3ec455b93011d3231b474a8c3709c23ddc6fe9121260a3a6c31f92af026e35dc5928e87220e39e498188111fd62b041b88f27096e395c83d4bef97de2fa486d52a5972e423a94bcb6f260e387474686b71a723cd47d88ab726023a646368e95186e13847bb8dfd22423a6c95781371aee2c946a2875b1d0e4c0c27d80f319ce403c6db8f671dda4c2c86a8f0f1cda126c5ed8be32066364496591f519321a4477d8f2d1f0e1a947918d7b14a641a2984c5b7240d40ce6608cbf1c014c1e74686b71a723cd47d88ab726023a646368e95186e13847bb8dfd22424c1474d863f255e04dc6bb8b250eb63a1c9818303201e36dc9838e7520663ebc5f78dc31b822dbc9848e371c723c3c8f29262a613422c408800703d646ec98453079d1a1adc69c8f351f622adc9808e9918da3a5461b84e11eee37f489093051d3618fc95781371aee2c946a2875b1d0e4c0c27d8b3919ce403c9838e371c7238cc7878feb23ca20448748eed21aa39b4956849b17b62f8c5b78d9b1e5a4bdc3158f27117a496c5e38c991d42451c9658f93252d4c1e74686b71a7230dc79a8f77156e4c1c95781371aee35143ad93011d3213846fe9121260a3a147438fb118da3a546f993031ce2) (q (ReplayFast.packedGroup 6 0x31b474a537f972a3edc8a38bf123c54df6795901f1cea361c6878d0d1a12451c76b810d15be36fc95092e71e22282c8da932b1b764d2e2bf8f74a6572f9458c9110a6534ca461d9210a6534d6c59c8c3b0242484c74a8dd31ba23a449b3c0d7222230c48905359987627cc908535b8c560f0c99fce951d214db66329060a4eb49d48a353179b4a4a4c7b68e751a1e34240868b7f25423ffc9bbcf1126a736cc7988442a6434c548778cc3180a32f466a932126a6136c1b393771e124bdc9b08ac1262e3c2461d900ca62f3e2c7c78f0d262e36dc2378f1d1cea4c548778d0b1a1e3424876901f1e5631446278e97250e416c0868adf012623bc9508f3b25063d0478884f508524db45055317847a1a947c35353a642330c6698cd5180a36946c38d2126a62c5498b900f1f9e32f48f28f0925ee478c5fe9356a62f43a499c9317267e311c65e8c05198634846be8f351eee21049ad8d1f1e56407c876823d0d4a3e1c7848d99027e412299fcf8b1f1e4cfc5f1936726b14cfe98a90ef1e1a311c66193591e124d844208b3926ca2a2482453179fb64bdc93f823d1e1243b46cc901f1e563e2c79a8f77108230f49b45353a642330c6db846f1e3a32f49a293532642334c66a8cc31b4a4c5c99f8f8b1e56407c876823d0d4a3f6c9a19339265e43a298bd321198636dc2378cd5197a39d46d28d0f1a1242143208ead1e224c5c7c58d1f2652043456f8f15047a4caa994d00f1f9e2e5465e8d87228e452499491e2a6a74d4c9a790e923ca3c2497b934b16724d1a9b6cf3921254dee8768f1d1cea343c6848f491ed63c44816862713ca3cec9b88d74a01b330c6be8f870d4a08f4876901f1e56347c9aa93611672403c7e78cbd1b0e484c6f3914726ae478a9bbcda51b0e348493791e51b32451c9bb926f1b6e11bc78e8e751b4a043456f8093201a4de479d823d18763f6a806d31521de369476a8d0f1a1240346d28d211e6a3ddc59c937b1a423cd47bb8b3902da36dc2378f1d1daa342c6878d0921da3cec8168f1114163ce49b6855d0f3a424c73e902f1e5a3e4c97b536da1da348479a8f7713763c746858d091fa6426c2bf84f508f639f49b691dea6f708f47c98fdaa01b3e2c79592a125ce3c3480f8f1121da282c11e8f390d4a3f6c7c38de726de4dcc73e902f1e5a27b43178fd9201a171459c9212a6ef3e3c68f8f351e563ddc80f8b3921da08f47c98fda9d2734847c78f351eee2ce46248da72426086474953799b6e11bc6d28d211a1e34249bc8f8b1e6a35d49bb937306f23ab4788902d21da08f461d8fdaa6f349bc6d28f2b203e43b411e8c3b1fb54dde76a8d2113da10a48f68d76a6eb34346848d4512514dce6858d092136157484953719a1634243ce89ed21354dbe0b68dab26be2504909536d9aee3e249b5cc65105a3bf2757ceaf212d4da609f9048a6cf311c7849361108241629b1cf4f23fd4d96784900f1b6e11bc78e931521de36946868d09241248446ec8de91bba3794477862b07863c3c9408cf326ca407c7958e97252636b47a0936323bd4d96876823d0d4a3e1a9b1cd450436092c9878f4d112d4d8698a90ef24ce4d2a9acd31521de3c346238c051b324d6409f89f326be48441c1900720914d7e2e2862b07863d1a9aecd211e6a3ddc4208c4720b14d6e6908f351eee2ce44208d7d188e361c75093591e7e3c247c386a5047a43b480f8f2b26aa48445449048a6b32104623813f20914d569aa8f8aa6af4d2c59c8c3b198627cc7c392110d4a08f4876901f1e563e2c68f93558c560f0c749534f997a330c6db846f1e3a4d146028da51a424ce49a78fdb25ee08f478490ed1b32407c98d8f2b10823e2c7bb8f34a6a732f46618db708de3c749a293511b0e451c8a491e526723c249a792f6a6a32e548078fcea68f32f47c991e3201e3f3a9a7cd87269e4794784934b10824d343528f86a69f451c6618d21269e379c61d8cc31b6e11bc78e884116724c6c904933515121a94828934704794d3e7bb8f351f163cac80f90ed047a1a9499a8f931f924c6a9a6ccc31b6e11bc78e8cbd047a477c8078be31f9e4c648f1534b998634847bb8f351f0e3e2c35293499e563bd677a823ca68f2f8c8ef5345a62a43bc6c38bfd24f649fc943926723c6379c4208b3921d24ce46239209151241229a1d33d26694d0678491e4a66b32f46c38ea11e7e3e1c784533d988e4c548778f0d1b0e3e1c78491e5228e379c98d88410f7220cc7bb91991b4e484c7bc8f9b04323d0499e8eeb1fc94cfe65e8d871a423cd48078f771f9e21045ca933f266208f48768d211e6a3ddc59c8cc31b6e11bc6028e751a1e342499a8f0925ee379c99d88e7205a3c4450591b5267a35dc6248da724260864749533fa28e45248f291e326723c2497b8c4717f62fe464e8c9721be08fc824533d9a1a34246a2894912514cee6f390ed203e403c6908f35198636dc2378f1d1cea342c6878d0d1a123cec521933314163c54195898123c24cdc6248c411aee3c3c6a2862f12523bc67789092a67332747608c9724b73a3c5e38bc924b54cde3458f7716721fc46d392131d0e433c1228db11d2a35247ec8e4524694cd64208c9d1d8247946cc90e917f24c6c747533394864c9a998cda526571a949958fdaa62f330c6d28d871e564a8480f90ed047a1a947ed932b1f1e) (ReplayFast.packedGroup 6 0x288c68f876f16fe3cc49b6537b9aee4ea46318f091b4a361c96592910aca05345e78fdb047a43b480f93871a3e035c6fd92a8a753403c7e78db708de39d46c38c9d19363e1c97b86a5029a0b740e8823d21ee4dfc87691c7203e3cac68f810d16fe024c81691e11aea39244ff8e330e6e3a8a9b6cdb323c14e3e8078fcf1b6e11bc78e8e751b0e327464d8f8725ee1a940a682dd03a208f4879937f21da3ce480f8f2b1a3e2b7c0498f3b271e35d29becc3b1a423cd48078fcf172a3ddc59c8d8726fa39dc9b692132422374c6e88de7224230c48888ed71f6e27cc12791e2a6fb348479a8fb11eee2ce47828d7d1b0e4df41f793a9201e3f3c5ca8f77167236dc2378d87193a326c876901f1e56347c31592131ba637446f28de7202a3c3c9bd90f5049e4d9c7db53a9847a1a947c38f09259640546df8de7242618ac9748c7b1a3e35dc8888f2b0f122f9480f8dbaa6fb348479a8fb118da3a548078fcf1eee2ce47828db708de39d46c38c9d1a1e326c684937d2752403c7e78b951b6e11bc78e8f771672361c64e8c9b1a1a342431592131ba237946f390151e123c3c7c386a5047a4dec06690f5049e3edc99593a2a753347c37a8565252246049bf8f09088611dc6f38f871e22484c3528e87047a433c8768245203e40b44c091e0a6fb348479a8fb118da3a547bb8b391e0a35f476a8eff1b0e3cac80f90ed047a1a947c38f0923ca4b2c9488cdd049e159466f937d228e379c6df8e93242635dc743802518f635d48888be717ca36ec92c82eb26ea3b943b7812723094e9e37d9398a74b38dc10d92f2a6db348479a8fb118da3a548078fcf1eee3c146be8d871d0e18ac9748d7726da403c7e78db708de3c7459c8d87193a326c9d28f091f0e1a9411e90ed203e3cac68f856521e63bb493a93991dae3e4c8f153a59a0a361c6868d0925964a446df85652222347c5f38be51e56407c1758dbb0f1235145118eeb21b14db680a8f091f0e1a9411e90ed203e3cac7d9cd1f26e31bd42b2937ea4eb3f948ef53a39eea477a80acd8723ca4a441279146a72f4c8473a931521de361c6878d091f161dfc786846f1e3a4e5c7c5877f08de3c7499090151a224e8c80a8e771a224c846d28d8719b2093c66f814d24ea3e2c3bf846f1e3a4c548778f0d1cea36949c38f2b0d4a2f3c6288e9725264a749338adf16fe024c5608f3b23c24a0c82d8db311de025c9bb8f40a4eb407c876823d0d4a3f6c93a90ed047a1a946d29293262a43bc7868f8b1cea3b546f3810d15be2dfc04992a125ce3ffc6d980970e76129479c8ead238e4dcc73e937121da08f4352931521de3c3476a8b3913763ecc6ba936d0f3a4e4431583c325014db698a90ef1a1634249b990971cfa15fc27a8dbb1e8230ec477936ca6e317147ec8f8726e23ecc79683831882474c81753a3a5164a447958f09203e43b411e86a51f0d4e5e7c783ef0dea07442b2928b25223c249cd900f25ee3f3c9bf8f871bce1a9411e90ed203e3cac6898d4f1aa63ea459c939d1d2a3a4461d92131d0e00948678fd90d1620dc79c8ead1e2240b447392e726e610a49cb53a189c24e7e6fe9120a73b379c61d8da6a72f4c5487793971e194e6e2b292911e121dfc2378f1d25163444795901f21da08f43528f86a73336fc5f29110a72f484c6d38e951f623a4410c8f40a72b31ac89053939bd605b461c920d039a09aa84fcdd122213ece9b98ed51a1e342472493710852429c70d9391262a43bc74388ef07863a8c7a089ff1f654e469098c411f0e3cb29bbcf39271f10a49b950159f161dfc2378f1d1cea343c6849015047a43b480f938f199233641278cdf1e564a740868b7f25424ddc8f0538fa02a08f4876901f1f161dfc2378f1d262a43bc786932125163cac6a78d531f52405411e90ed203e3e2c990877f08de3c749458f2b201e3f3c6a98d13270e4c548778f0d1cea361c6878d09192e4e3c76b91e32722405411e90ed203e3e2c990877f08de3c749458f2b201e3f3c6c3938f1dae478c59c8d531a9e4a44784931521de3c34636922d05ba4bdc9ad9358a7233a549c88bcf05ba4dfc0868b7f012640b48f0909f1fb14e4659c8d531a9e4d6c9ac522da03e3e2c3bf846f1e3a4a2c795900f1f9e353c689931521de3c3473a8d871a1e342464b937f021a2dfc049902d23c23e1484fcf110a8a110c8c68f31213e36cc1a1922ca71f405411e90ed203e3e2c990877f08de3c749458f2b201e3f3c9c3931521de3c3473a8d871a1e34349948bcf05ba4dfc0868adf1b7e4b9c99591df271b15fc7bf53299672354c6a7935b26514e2e6a98d4f27134e047d850159f164c843529387203e43b480a8f7726fa4a447c38f08a02b1a948758fcf1f164c8473a8d87193a343c64d8d091eda40540a682dd26fe04349508f11199e151280ac6a51b4a3f6c7c58d87202a33641278cdf262e49d280acf6d1f1636949498f2b203e39ec98a90ef1e1a4c8473a8ed51a1632746878c9b1a1243cc8c08f39045a110c8618f11028a4a8431389e525ce4dcc84b8e7d0afe13d46dd8f41187623bc632906113761acc2e291a91fb23e1c90989ed20294e069c08e98a523361c9c28ea0a6fb36949c3901f21da4a4c7b6824f1f0e4d049be5387a70e33249488f2aa70f361c7508f871e124e1679f8bf125954e0e7c28fd92703))) (q (ReplayFast.packedGroup 6 0x472496853c59a1a34247ba8dbaa7873cb49e0cde5241d3d7e7af844f219d4efe6908f351eee2ce47d88ed51a1a34246dd935913e63dd474392e92412225c6bb8de91bca3c5c67c8d451aea3cb410d9030a77b21046238be3027e42da7d9c1c326b14d4e6858d211a1a4ed46bb8d1f0e0e3b248668a1d1b614e8e6868d0927454e9698a90ef21da407c795926702da49bc74b8db708de3c747368e750a520ef415e88e7093e40bc7a091df25424a0c7878cf91a8a39249d253bb8c4a3c3c779842923f94c8e4208be3027e42da775cd211e6a3ddc59c8fb121da3c747368d0d1a120ef415e83411aee477c7c493591eea351477592ec9c1b2ce46c391e51b323e4c8a3539797c642da990d321272e38349918c35201e4c8c5f8931721d247948f18f0919923e1c6db86a508de08f478e90ed203e4eec690931726462fc487491e319922fdc876901f1e563e2c79a8db708de337c66c8b951cea4d4c876901f262e4c8c5f890e923c633246db846f1e3a4c548778f0d23ca3c2487a8cdf19b22e5473a8d0f1a12289c8a488e7083e40b48f08db30e763ab49db53539a3e2b7c31383c10e6a452481691e11aea4d4c6c253bb9e764eec9cb8d21262e4c8c5f890e923c633245fb8f2b1f163cd47d8931521de3c348f28f0921ea2ce413d8db719be33645ca8e0d1cea289c8a48dbf1bce431456491e11b66025c9938b331aee30ec93d53bba6424e5c98b932317e243a48f18cc917ee3cac7c58db719be33648f28b951c1a398473a8d1f26aa4eb485a914914022dfc7a1936c986b2fdc98a90ef1e1a361c6909339188e2f849bd88410f7220cc5b68f7721ea466479a8f0923ca4a446399147144e3e3c9af9213242237448ab80d702423e6a639d19917ee36fc6f391572426369c63d8c72a75b348479a931521de3c3478490f516724eb46da92131aee30d46208f0f1c6a2d349dd53ad9bb237a46f28d751e1e27b46798b4d275949ee9749212a76f3c4473b861d2732477a991d3211b0e4b2c7849323264238349cb9317262a43bc7868d8725963c2487a884116722e547ea933921da368c80f5323847a1a947c353b59afa3c147954da3988e2e547ea8d871dae41249b491e319922a2432b92092422368c6f38f2b1f6e4d545138d1ea62f403c7e74e0d9c1a4c5c78493b1847a1a947c34e0da62a43bc9908f0d262e3c2487a8ac11cea361c876901f1c1a4c5c78492f7272e4c548778f0d1e1243d487693b1267221049da8c3d26f54ed69cb931521de4c847868f0921ea43b49d893391f16403c7e78b951e0a348479a88411b0e3b5c9da8d1f276e4c8a706c77f270e38342378bcf18a22fdc6278d7d24f63c745ca928b19ba336466f8669125a3edc7c78b7f0126416c8f092831d0e36cc719886b1f2233d49034e0da1da407c98a90ef26424e5c78693171b0e3cac6648e0d201e3f3c5ca8fb3201e3f3c98a90ef272e3c3478490f510822fc48f190e9267230f49bd4fb39dae3f548f1933917f23ecc13553bb8c5e4eb29dcc19721b14ede334932d1f6e38cc0498d74a647403c7e7932323c54cb68078fcf172a36dc237901f1cea361c6878d0919ba336466f86691f6e04345bf8093205a47846ba8db31c9221ac39d8f911d5a3c449968d5d19ea481a996cd21265a450a9dad049201e3f3c496813f23c54ece38390caa7634c847c5900f1f9e2e547828db708de348479a901f1cea343c68490e91faa2fc48f18cdd19b2337c334892d2292347c0868b7f012640b48f08d751b6638cc7248cf5265a21ac39d8f911d5a450c9038d5d1e214ebe2e7842313d64a027d9cf0921ea210411f9048a75b342c68493632135412e4169062a0934124614904aa1eb4c548778d211eee499c79a8f871f161a9411e90ed203e3cac6a78d531f514c5e98a90ef26424e5c7868e751b4a361c690926f23ca4b2c94890e91992337466c8cdf26722f8498b9321272e479487493391b0e4b2c4208c3d26f54c5e2e28f771e6a3e2c795901f21da08f47ed8669125a451c7c78dbf16fe024c98b8fff1fb239dc6d98e3322ae21ac5b68f9126f630d4625920707563d029bdcbe120b14e5e9cb8d211e6a403c7e78f051b6e11bc78e8f77137635f49908e751b0e327464d8fb126f6363474c8e9521ea3c247c386a5047a43b480f8f2b275a4e5c6be8f051a423cd4990937b1d323ec46c68e9521ea3c247c386a5047a43b480f8f2b201e3f3c6c393671f664e5c6be8f051a423cd4990937b1d323ec46c68e9521ea3c247c386a5047a43b480f8f2b1eee2ce49aa93aaa75b4bdc9c7814d05ba07446bb90f326fe347c79c810d15be40b479d8f3126e6477c73e8469187e319477e53ab98763fee09092109e6332c4876901f1b6e11bc78e8e75193a343c64d8d090e5a3c445058545088646d46678f311ff6336466f857f1b663cec1e091e0a6cf348479a8fb11b1a3a547bb8b391bce30ec6d350f59a423cd47bb8b391e0a36dc2378d8725964a4480a8565029a4e346f38c3b1b4d4e366df8f1d1cea36946878d0d179e3f6c11e90ed203e4e1c68f810d15be4cac8168f3b23be1cb49c6537b9a424e5c79a8fb11eee3c146be932118da3a549be937b1b6e11bc78e8f771cea36946c38d0d1a124e3c78492cb252240549d38cd90aca337c0a68bcf1fb608f487691df203e32c43c48d45270e) (q (ReplayFast.packedGroup 6 0x4eee6db846f1e3a477c6a28cf5193a348464d86691c6243cc87b8fc5236a3bb46ab93a31aba43627d9d0ed1b6e11bc78e8e6d1cea361c64e8c9b125a2a94879937f236a4c9c79d82bd11ce477c9d1861d20594a7694e8cd119aa330c7368e751b4a361c6858d0f1a12325c6be8fb31a423cd46be8cc31b6e11bc78e8cd51cda39d46858d0f1a1243b480f8f2b277643b480f8cc31b6e11bc78e8cd51cda39d46c38d0f1a120af453e81251e76347c7c48b15113e4c9c97b8a0b0d163c2478891e5205a451c19589811aea3d7c8f053bba7460b640668f491ed63c4481693bb2316330c6db846f1e3a39d46c38d0b1a12325c58a889f25ee3c248f2930311ce4c9479d53bb9a3e25ec3e489e51e7635dc9dd8d749f6708f43528fdb1f0e227c3b98f0923ca451c7d993a51a423cd47368e751a1634244bd87c9021a2dfc0498d771aea4c747a993c508523bc29d2cd1f276a407c9e282d9019a462c7a48f6b1e223684473932525cd4a7666a8cc31cda39d46d28d0b1a12325c7c5929d1f16403c7e78cc31b6e11bc66a8cbd1cda39d46c38d0f1a1a43b480f8f2b17fa49fc8f1889f0ee6451c7c7897b14fa4f1a94ec23d25263f6c795889f0ee6407c7c7897b14fa4b9c9e2902985b240a406653c7821a3dfa81ccf4921254c766618db708de343c684901f205a4c748f04fb39a423cd46be8e6d1cea342c6878d0903660af453e8d771a3e4ed49739327141620447888da1065626046ba8fff1c660eac21490931fd642241bc89ff1c8a450a9ddc42921254b4698b8b9525a243a47ea91e5197a3c248f18bfd27764d5a968cd8725a24b2c7d99039262a43bc7868d8725a24b2c78490f51dae4ce49908e6d1cea4f1c80790391f161dfc2378f1d1cea4c8499c933b23be43b480f8cc91e563a5c96893870d4a4c548778f0d1b0e4b2c78490f51672311c94e90391f161dfc2378f1d1cea4c8499c933b23be337c66c8cc921da407c98a90ef1e1a361c96892cb1e1243d459c8c47262e2e547368a271f6e379c9098e87274a3cec99980970d1636cc86791e10c3a2604816529d9f1e25ec57b87c903863cec7c48f41242635146ec8de51bce3c3c94e8b4d24b94f1e876901f1f161dfc2378f1d16724c5c98a90ef1e1a478c94593bd1e5634446898d4f1aa64d649d1935b1d0e3aec7c78837219d3ece11e86a51f0e3c2297dcb4d1ee14eee98b90e923ca3c249b08b39172a2c549a39148a72f260c883c219267d4cee66d8cdf21da3e2c3bf846f1e3a39b46858d0d1a12325c15e8a7d024a3cec99d8f8ea0734c548778f0d1b0e4b449658f0921ea3b5c99c93211cda3e1c352823d213a3c146be8d8725963c247c386a5047a43b480f8f2b1b6e11bc6908f351f624c548778f0d21ea2ce462393211cda39d46858d0d19ba337c66d933725d2347c57b87c903863e246bb9211242643243838121086637a453d8e951b5a35d4474812720714ba666f8cdd1e0a36dc2378f1d1b0e4b2c7848f870d4a08f46908f351f624c548778f0d21ea2ce498b8b95144e3edc6f38da72426496474a8e8725d236b46c68d77004a49d41758d751dda049c883533799b6337c8768f1d1cda342c6868d09192e0af453e81251e76347c99dcf892647289c86481b1057640a68c58f49264b4c9484b509d9e0a36dc2378f1d1a423cd47d88b3926724c5c7308c9d193643cc87b918123c646d4776822d277a420c8ef93a326b2144c9748d5724ea35da968d339262a43bc78693211b4a330c66a92d121da407c6618db708de3c7466a900f2672311c98a90ef1e1a4c847368e751a16343c684909d21da330c6db846f1e3a335499c8c471be24c847368e751a42343c6868d091f163cd47bb8b392052348479a8f771672330c6db846f1e3a334c66a8cbd2672311c98b93211cda39d46c38d0b1a1a342458a8e0d2646348479a8f77167221047d88cc31b6e11bc78e8c471bce484c9048da725d23a546bb8d8d004a4cec6f390ed203e330c6db846f1e3a311c7368e75057a107c8ef927523c23bb499b533ba676477c5449396a647451c8f18eeb1e764c8c8ef89f31eea48240668de91bca3d246ba8f0f13da424a814cd1f12f629f457b87c903863cec8ef8f7f1f1235dc909902919f23dd44f28e6b1bb237946cc82d9277635d284ecf2b24de499c784827b16723e1c352909d262a43bc66190ed203e3cac9338b3924de3c2474b93b51b6e11bc78e8cd5201e311c9908e6d1cea343c6868d09162a3e3c4bd8a7d15ee1f240e18f3b23be3dfc7c48f4124264bec67c8f7513ca39ac6f282d927764a0a84ed29d1bce484c74393a51e764c9c50580971e224a841958dc113024a0c86291e11ca642741a192591b594b4611e92930d4a4b449908d211f163cd47c38f771e122ce46cc8e0d162a3ecc68f52d19e56407c9688c471cda348479a8f871eee3c246cc93bd277d4b467c38f0919863cac80f8cd526724c847368e751b0e32746878d0d1a12325c8f28d991f0e2fec9688cc31e56335499c93211cda39d46c38d0f1a120af453e8125277a4b9c7c78f9f0b8a2c548a3932714161a2c7888da1065626047ec8f5f1ffd4b466dd89f31eea03347a48f6b1e2236849688c47264239b473a8ed51a16342458a8f8f12f6070c9739211212e424c1c18b4d1cfa474c9e152d1a28e379c7c98dc11282) (ReplayFast.packedGroup 6 0x4ec453d5341a1d23e1c9a053259e2e4362963c77f08de4c548778f0d17e22fcc5fb8e75262e327476090ed203e3cac6648d111a26353c6a9938b23c63ea48748e8f258a3e3c0e180c5213d4b165f08c471672210478e8e6d258a2f848768e6d262a43bc0d981251e823e2438390171d6e11dc8678e87258d4b169d18ebb106e433c74392c4a7834cb49bb8bf3193a34847608f35276a3ddc80f90ed047a1a947c38f0923ca43a47478c47276d4f0e76a8d0b1a12425c8498b4d1cfa4f0a9dbcbe110822fd45f98c9d192e42dc32b90dea65b4ddc9908d211f163c1479a8db71eee11bc78e932d1a3e29b40e180c5213e4ce487491e51e123e1c35293b726ee34847c58f351eee4c849968d1f0386031484f933921d247948078e61180a39b473a93ad216a4c9c09453b79e7608f284fcb39188e2f8484f9212a65b3e2c9bb8c05265a3e2c7828db708de3c746908f351eee4ddc5f893211cda39d498b8b951a1e3424876901f276e43b47828db708de3c746908f351eee05b48079377180a2fc45f993211cda39d498b8d0b193a326c6848ec1144e4a448f190f321d23ce47978e8f188e2f8494e8f3b212e424c5a68e7d27814ede9a891e319b2337c9db8cdb19be3364876901f1f163c146db846f1e3a4c847368e75262e2e546858d0f1a1a34249928cdb21da3e2c7828db708de3c749bb93211cda39d46908c4717c24cdc1de8341253a477c6bb8f8914f6351467c8707276239aa992d3392292239c20f902d23c236cc04b873b1e5e3ab48648f111f12187411491dea76f3cec9938a0b012e36cc8f090291ebe4ce48a48981276e40b2996c23d0d4a3e1c78491e52522289c9a84f5fa1da3e2c7828db708de3c746908f351eee4ddc9908e6d1cea2f8499b91df27464db673b861d2222370c81650299a16342464b9028a7633c5c15a90d8a6a3348479a8f7716723ec45f98d87193a3b0487491471d1e36fc6f38c4717c244449098da718f640229e0d3c11e1d4a766908f351eee21047828db708de39b46858d0d077a0d0485b8d771f12393c9d95377a6424c5c5ca8d8726ee3f5494e935127623e2c3bf846f1e3a4db47af927ea6db4c849bb9317172a3f5494e8d8725963c249a893b126da4ddc98b8b951faa4a749a881d1179e4cb29b6cf8f26da29b49d88f8b25ce1dfc237931521de361c7868e6d1cea4c5c5ca8d0f1a1a34249c38f2b179e33246888d531eda4e2c16e90ed1f6e48b4086809318da40b47bf8e951e221b547ec812f1e8238cc1d58e49238e10a4844536da03e43b411e86a51f0d3d7e0a6928aa763361c9658f09262e2e546908d7d1e0a3cd47c38db71f624ea49c792f70d4a11bc74a8d7705ba074411e8f1d18da3edc8768e99203e3cac68f86d5021a477c798cf3120594d4698b8b9526ee3f5494e8d8725963c24990931521de3c3487a8b3926a23e2c3bf846f1e3a4ec4945824f0aca3edc7c78de7038630ec90953b1a7624d447c58d8726ee4b2c7848f2b203e43b411e86a51f0d4cb69bb8d8725963e1c78453b1a6a2361c9bb92cb1e124c548778f0d21ea2ce498b8ed7264233248f193b1262e361c9bb8ed71992478c9658f09262a43bc78690f516722e547ea929d0dea3e4c7db53b19f1e070c9ac53498ede4a1e75b90c8a6e7433c968cebb106d4d4698b8b9526ee3f5494e8d8725963c249908e6d1cea342c64e8c9b1a1235f47828f8726fa36dc352936708de08f47db8f1d21da1bd40a2824f203e43cc7958f391a3e425c5368f3aa6ef330c6d28d8726ee3e2c9a893771f164c548778f0d19aa32f4661932125a2136c1b38f8f14da070c9b98db708de3c7498a90ef24ce4a1c59c8de71876484a9b9cf2b25ce407c876823d0d4a4dcc7c38f08a6a34d4494e80d31fb649fc9a453799bce451a9b9c1c321da08f435293731eee2ce47c38f0926f14dce7368e75262a43bc6c38d0f1a1247949bc91471672043404985c525423f647888a0b236a3ce49e293730daa10a47a05377998636dc2378f1d19aa4c847368e751b4a361c6908d0f1a1a34246be8f3526ee348479a8f77167232f466193211b0e4b4426d8367276208f43528f871e1247946cc8f93228d4dde9a8929d09b60d9c0698fdb25ee08f478490ed23ca407c8a38f2b1a3e29b408680931e763dfc8168d750daa3c446bb937714154ec66be90ed203e3cac68f81c31a423cd47bb8b39262e361c9d88f771672379c61d9212a763451c9ac91e2a63b1dbc75b90caa6f3398473a8d8723ca451c6f3810d01264de49095351a1d247947848e751a42330c65e8cd519a24d4480792f71f9e227c3b991e322922ff47c386a5047a43b480f8f2b1f16347c79a810d16fe024c98e8d74a53b361c99092d126724a749658f0927624cb47c5877f08de3c7498b8b95253a39b473a8d8721da407c9c38bcf1ebe3e3c4bd8a7d15ee1f2479d8f8926063cac9458cd919be19a47db932716fe025c9b65303a62a43bc6858d0d1a22344c9c593a31e821dbc3838eb721993d7e876901f0efe11bc78e8e6d125a2a9421d928b1e56344468990cf0d1646d499393a3057a4b9a996d317172a361c94e92cb1e1239b473a8c9d1a42326c6be8f051e6a3e1c6db92f70d4a11bc11e8f1d21da407c7958fb31a3e25ec53e8af70f923cec7c48d770e0e4eec7db9327012643cc6ba8e332659))))) (q (q (q (ReplayFast.packedGroup 6 0x3fec6ba935327461dbc75b90290a664e3479d83bd068235dc9908f88a05303347b58e6d21da3e2c7828db708de3c746908f351eee09ec98b8d871a1e34248148f111e7640b477591e3271e451a9a3d347267142767c58d211e6a3ddc59c9347267230ec7c58d211e6a3ddc59c8841262e361c9b491e3228e379c9048a89209148b69658ed71faa3c248f193391f0e311c352823d245a39b484e522d9a423e2c79a8f7710824da2990c707202d4e3e6e092d8a6a739b4876901f1cf63c146db846f1e3a342c6908d0903660af40928d771e763e24214856d2126037c49c8f171d6e4d4a9c6d01f1a423e2c79a8f77167209ec7828db708de3ec498b8b950ada16ac22f8d7523c240b46f48ffb188e4ce4874914923c626b46e0907c9ff737a46d392131d2a00946c64f7fa0524e8a9a3d317172a43a49a39148a6ef36949bb8bf71efe3fec9c68ef5271e3fec7bf9377180a3d0a9c7d31521de3c349bb8c0525223c2487a938f271a1dfc2378ffb1efe4ddc6028bf7264239b473a93171b0e343c68690ed203e4e1c79593b5179e34447c782dd245a29b49bf93a7278d4e3e11e86a51f0d3bd6664814d1de94e367fd8f7f26ee30145fb9321262e361c6908f8b1e0a3cd46db8fb108de3c747a18d1f271a3c249c78f8727524bdc6bb86a51d2a053416e86d5047a31b49bf90ed23be3a640868f30a71b4c849bb8c051efe3fec7c58f431a3e03140e18a6d1e0a36dc2378f1d1a423cd47bb816d17ea2fcc73a8da51daa4a4480a814d1b7e4e349cc8fdb25ee444474c823d186230a479d91df224209ac7ef8dd325a63cb27a1c1d10aca4bdc78492909ff74ddc5fb93211ff63d0c9db8f09205e3c245f88bf317ee4c5c64e8ec123c643a47479303047a1a947c353b79e863fec7bf9377180a2fdc9908e6d1cea36946c391e5252243a46648cd919be3cac80f90ed047a3f6c3349147276e3e3c5368b7f25ce3ffc99380971b6540be664932d9e564df67c38f5fa03e3d7c35253038efe11bc78e8e6d21da407c79593b51f1e29f457b87c926063e229dbcbf31d8232747478d211e6a4edc7bb4f439ff64c548778f0d1efe4ddc6028bf117e62fdc98b8da5193a3b047d9929123c63c2487490f51d1e4ede61e93b69f6733244968ef59e563bd47ed4f5fa1da08f27fdcf7f26ee30145f88bf3264239b473a9317172a32746908d0f1a123b047c58f051e6a36dc7bb846f1e3a3fec7c58f051efe4ddc6028bf126424c5c7af8f091f0e4bdc352892d047a478c7d98f429ebf3e2c7828db708de3c747bf9377180a2fcc9908e6d1cea369464e8ec123ca4a44874892d144e3a3c7ed8be1047a43b47af876f20523adc79d8c3d25393fee68f8a6d018a3fec7848f8725ee1a9411e90ed1e76407c9cd8cd919be19a49938a0b012e36cc8f087d1150a2dfc6ba902d2292392474790a717c23714888539ba1da3c146db846f1cda4c5c64e8d2119363b048f190f321d24c9c74793bb94fa2bdc3e48f891aee1c1c9dd4ffb9a423cd47bb884126ee2fd45f98c9d1d8247948748e8f17c230f41358657216d3d0e87493389eff3dfc11e86a51e863e1c7844f439e8630ec9bb8bf71ff63dfc7b68f2b203e36ec11e86a526424e6c9be8f8f14da4b9c0e1932d262a43bc7868c0517e6313473a8ed5252240547ef8dbf1bce3e1c796921326de308c8178fa702c615ec9258c5b22bd3d0e7bf823d0d4a4ddc5fb8ffb1eda3cac990939b26fa3e3c9968c051cda18f47cf8f431f0e3c227a1ce751a163434948901519b2337c66d8b7f21923ffc15d8f431b653dfe9bb8bf71ff64c849cd937d1f1e29b497381c30efe11bc78e932d262a43bc7868c051cda39d498b8d871a16343c6868d0921da407c7958cc91a22353c6a98fa916723dfc6e88c3b24253dfe99593a31efe03340868f4926fe051484b537d9ff64cb49bb8c0526fa4ed49b3901f263e40529cdcffb0efe11bc78e932d262a43bc7869377180a2fdc9908e6d1cea15949cd93712522379c78490f51f0e2ce4352823d21da407c7958d131a9e354c9ce8e951d2230ec9d3921327463a1c9b94ffba65a4ddc60293211a423e2c79a937d1eee3ec46c6936716723a549b88d1f038603147fd8dd11d153fee8888c291ff54dc698b93711b0d4cb698a90ef1e1a4ddc6028bf317ee4c847368e751a1632746868d091d824cb49e092c7047a3db43528f2b26823a3c9d892e726664ddc5fb932d262a43bc78693c126424b1c7b68f2b180a08f4352934127624b9c5f98ec1193a3a3c8758e6d1cea3bc49bb8bf7265a4c548778f0d27824c849638f6d1e56301411e86a526824ec49738bf31d8232747478e6d1cea04947cf932325223e1c7844ef19de247949d29290a6673e3c0e180c515ee1f2484f8f9f0b8a3ddc87a8f411e121c1c9488cd919be433415d8f491e86424c6d984291ffe1f447ec4ef1a03e36ec5f08d0b1a123c2487a884102da3bc49e280cd20523d2496b90969de339dc30e91111b86368296bcc47169a42dc96b8f0ea74b3cac80f8dbb1cea361c66c8cdf144e451c9939029012e4f146d9861d1ffe26046d053239a1634346848c9719be336c99153b1a64229b47c7901f26ee30145f993211cda4c548778c9d1d823a3c62383bd057a0d049db8dbb1f3e3ddc87a8f411e1233e46a287072522337c66d90171cd6) (q (ReplayFast.packedGroup 6 0x350c7998e4d20214cde990922d25ae4eb499c8a7d1a3e0af46028f8b1e0a36dc2378f1d1a423cd47bb8da51b0e3f6c97b823d1e1243b479d91e525224cdc513845f228e40b44529398a75b2fc46908f8b1e6a3ddc98b8b9521d24d048f18bcf125a19a468f91491dd736fc9955321a5ae34847c58f351eee21049908be1187a4162990d2d717e248b47c58f051b6e11bc78e8d211e6a3ddc13d9377262e2e5499c90e9268247948f186a5179e337411e892d0cd243b468f91491b7e4cac8ef907f271b348479a8f771b7e33d47848f051b6e11bc8078fb11ba637646f58def1bc23c3c6ba8dad277635dc9c68ac1186230447b292a920114e368888e7706d6035c8168e99275339246a486bd246e3e4490353bb99ea0eac10d8f31a40e3a9c98752d7a45a3e2c7828db708de3c749bb9317172a361c6858d211a1a4b5c68f8f31197a337c66d92cb1faa3c2499c8f8725ee1a94334823d1f6e43b49dd8e6d14fa2bdc3e491df1f1235dc67a8e6b0e0e43246a2887914f63c5c7f393a8a7773e2c6908f3517ba3dda798d2d71a3e48b47c58f051b6e11bc98b8b951b0e32746908c9b1e624b5c68f922d1f163c146db846f1a423cd466a93bb1cda4e344bd8a7d15ee1f246bb938f1e12366466a8f7704f64ddc6c38bf917f64c843b98eeb047a1a947c38f0923ca451c9d69012a71b48b49bb9317172a4ce487491e523c63c2497b8773271a45229ddccd319aa48b47c58d211e6a3ddc4209377262e2e549dd90e923ca478c7848f8725ee1a943b9823d229243b46149375269930a65fd8bf91a423e2c79a8f7704f64c5c5ca8c9d192e404c0ee8d8ea77748b47c58d211e6a3ddc9bb93171b0e4ce49dd8c3d1a423cd47bb88410ee64bdc78493691b314eee9dd8f8b267230f46908f351eee21049b453bba3c62f748a34f31a522460476b8fd51e1208b499c8f8725ee421c352823d21da3cc473693ba9e633e2c98b91e31a423cd47bb8841187a4da29d4d0d91aba450a9e3c62f1f2b4d8c7ca538f9f0e4bdc352823d1dd733e478e90ed23be4e8c7c48d45112e1c1c78b90d91fce065c6d8532199f230f478e8f7702da369476a8fdb25ee08f48768f3b23be4e8c7c48d45112e1c1c78b903d1cfa10a43178d751e5a37b4907538d9f162fec5fc8d211e6a3ddc13d9317172a327464b901303ba363a84ed2071a9200348da824aa0533074976cdd520f93f4e7e9907e97d707748094bdd84f6210464e8c972092404c5ee865717d6437a98dd31b1b313f4e6f78d749eff451c7fdd0491832404a98ec571075640c29bacd211e6a3ddc4208f051b6e11bc6858d0d26d2312c8248d771c9e15447c483b90e0e4c749ba52d7a45a34847c58f351eee09ec9bb9317172a361c64e8c9725d24b5c7c5922d26ee361c58a889f25ee3c248f28d99228e2fec5fc8d211e6a3ddc13d9350a5af4a4476b8fd51e12478c97b8bf917f62a949bf901303ba437a7b8c21b261d4d4680993ad83ba09aa6d1c27b1b823f82974cd87197a24b496592f71e1148b67c58f051b6e11bc78e8d211e6a3ddc5608b391f624ddc6858d0d1cc248b465e8cdf19b64ba468f93551b464eac82e9077213e39b42f2933921d24d048f286a5047a43b47c490c9036221e48c78ebb1d5a44dc85a93ad274630ec6c192111aea32446c293511d29368e9748d1f26aa48b465e8f8b1e0a36dc2378f1d1a423cd47bb8b39201e4c5c5ca8d8725963f5478493391f0e311c3529213047a37646f28de721da3c3c7db8da312f629f457b87c91e76477c7c48f711aed368e7c58d8725963c247c386a5047a43b480f93171a423cd47bb8b391082368a9a8cd4b242d4eb687693551f163c146db846f1e3a403c6908f351eee4cac25b8dc31e7640b451793aca757035c6c693ab1d293dc65a68d451ee14ba69168cbd1f163c146db846f1e3a348479a8f7716723ec49bb9317172a289c974935123ca3c247c386a5047a43b496b9149186a4ce47368c4717c23fec6ba8f7f1f163c146db846f1e3a3f4a7bfd1df1efe311c7368d211f163cd47bb8b3910823c146db846f1f620ef41a0929d216e35dc7c48a7b1512351478b92ed24213dfe79d936d0ada3dfa974d22d197a3e2c7828db708de3c746908f351eee2ce44208fb1262e2e546c392cb1faa3c2499c8f87188e1a949748ffb047a35d4876901f1fa6368a96bcf8b1a423cd47bb827b1b7e4b627e9d337057a3c62916ce611f163c146db846f1e3a348479a8f7702da210480793171b0e3a8464e8c9b245a2fc460291e31e7e43cc8c090e926a23c2479c8f2f045a30d499c8f87210639b46238be10d4a1b1c11e90ed253a3cec96b8fd2a45b39847c58f05193a326c9169029245a347c9aa8d211f163cd47bb8b39262e42749c68e6d26aa34847c58f351eee2ce48078fb1188e1f247fd9213242235dc6ba8dd91bba37949ac812119f2366474a8f091e1e23a41758dad04364d4a9c6d33921d24d648f15029a30208b48415353a1aa3b3c987509d9a3e3e2c6be9317213a4ce487491e523c64d5c78453479d2a1dd46c6509da6aa34847c58f351eee2ce44208c4724222a24824522d9f16348479a8f77262e2e546c3922d1f16348479a8f7716722c547068f091f0e1a9411e909d268e39b48768b1519aa3e2c7828db708de3c746908f351eee2ce47d89377188e) (ReplayFast.packedGroup 6 0x3c248f290b5125a19a48a38dbf1ae239b453e812503660af47c78f9f1aee4b9c79a90c91a063ddc0d8827b1de63b2483f8f2d1bb23784317930f1dc935c69a68bf7245a4d746648f2b203e43b411e86a526824ce46c38f871e12479485a8669228e36fc4968cdd17ca4ddc98a90ef1daa3bfc6908f0d1ae217147bb8f351f1e2c6488b915723922db4764907f26f63cb46ec8def1bc2312c7ec8ee527763d026b8c841187a4dea85ad35d269a2fdc9168cc91e56407c876823d0d4a3e1c78491e5180a4d0499c8cdb19be2f949bb8d871a1634349c38c35188e39b453e8125057a3e7c97390c903620aec8c78f49216a407c876823d0d4a3e1c5f28d21144e3e3c79a8f7702da4f0c99d8d70a16b42d48a393231b7e379c22f907f1b4222144529156a677370c4529110a6bb4d346028bf517e22fcc9169317262a43bc6c38ea123c63cfc8748f0926723c347af90f510824d749a68bf11b0e3a8479f8f09262a43bc78690f504f64c5c8f190e9267230149169377186a4cec7848f5f14fa3e3c98a90ef1e1a43d436392c5047a1a947c3533ba6fe36fc96c535da70e4d7453e8f8f154a4dfc1358c3d25d14d765f88d871d423cfc784931521de3c3487a8841187a4dea974c6571fdd4b165fb877f08de43b480f8f2b1a22344c9c592c4a69b48b49bb931521de361c9909339269a332465e92cb1e123c347af90f515824ba46c3934d197a4b2c784931521de3c3487a922d1ebe4c8499c877f08de3c749bb9317172a4d7453e82bd1f1e289c7db8de71f0e1a9411e90ed1e764cec22f8da320594d766238d87197a4b2c784931521de3c3487a884117c64162974d2e91f1e29f47fd8f2b203e43b411e86a51f0d4d36916932126722f8c9bb9317262a43bc6c3934d14fa4d74916932126724d3453e8be3262e4c548778d8726863c347af90f51f1e4ef498a90ef1e1a43d413d8841188e4ddc98b8d8719862c5496b91e3266a451c352823d21da407c7958bff180242dc8098bd104d54ef676b93bd23c54d0e6238be326ee361c6908f0923ca4b2c6cc93431e124ef46cc53439eee3cd47c78b15228e4d0c6f38c1f183248249889012a68742dc7f1806918364724809535da70e4d7453e8be326ee361c690889f0ee63e3c79a93b51eee407c420827b21da08f43528f871e1247946cc9343228d4d769658ed71e12478c7868f5f21ea3e3c420827b154a4dfc9a1d013183230f485b52d799864b5a9a6d34d21da08f43528f87245a4c8499c934317c64ddc6c38f0923ca4b2c6cc877317f22fec8a3931900d2472480981dd04d54d36916932126724d0c7bf8be326ee4c5c98a90ef1b0e407c9d68f091e1a43d44208ac11ff63cac6618ed72632478a7fdcc51189e41ea7bfd377262e4c548778d871efe4ddc98b931521de361c9da93ad1f1e3c247868aa5113e43d49bf8ed7108209ec7fd91e29eff407c876823d0d4a3dfc7c78f0d154a227c9bf92cb1dae3c248f190f5108209ec7fd4f7fa6ee361c6908f351eee210413d8f871e1247949658d990ee63dfa9a1d22d26424ce45f1931521de4e1c62393431e1a4d3478490f5108241629a1d22d26424ce45f1922d26424ce4623931521de4d0c7848f0d21ea210482c5343a45a4c8499c8d8724de4b2c6618cd519a63cac80f90ed047a1a949a1935d26714d0e7c78b1526864d3a9a6d31521de3c345f18d99269a4d7c98c929d9f924d629a6cbe310824c629d6cd8724de4b2c6618f2aa70f36946c38bcf1fb649fc11e90ed203e3cac66193869ebf4ed47af8f86a6434c5c5ca90e91faa47946618cbd1e12478c96bcbfd265948b69bb8ed51dfe361c6908f8b1e0a3cd47bb827b245a4b5c9908e6d275a4d3499c929d19ba337c66d8d85125a19a468f8af70f9235dc9b68db708de3c746858d211a1a43b48ef8f8921924cdc735887914f6370c78b902d1fce1cb48a1536d847a1a947c38f0923ca451c6df8ec920fe3cb46ec8def1bc235d49dd8ee49b0b336c66f8e6d1f163c146db846f1e3a348479a8f7707f64ddc6d28d871a1634347ed92f7047a3c2487691df23ca361478e91df21da336c66f8c3d17c239b44208d0b1a1a4db49d1876f216e3adc54c93749b0b347c57b87c91f1235dc864870719f2351499b887914f637546e88dc31b7e3ab478b902d228e40f486c8d851cfa3a1c8568d74a53b4eb491692d726424d3499c8c3d17c239b46028bf117e63e2c7828db708de3c746908f351eee361c7508c9d19363cfc87991811e1246d4797822d1f0e4bdc352823d21da477c9d1929d1cee4db479d91111a3e421c9cd8dc327314dd68648f88a73328bc816534d9cda2fc47c58f051b6e11bc78e8d211e6a3ddc13d900f26ee4c5c5ca8d0b1a1a43a49a091e523c61a945e78f0919ba337c66d823d125a19a467a90ed1a3e45246df8ec91e1e38bc9a68dbf1eee09ec717907f1bde37849cc8d74a69b35dc3a58a471f1243240d888791e5e3e4475d9207274639dc6ae91111d32440461891210e6e37d46ba4c299f12404629c8f3a9d9337ac83f5399a77636b299bcd451a1634346848e6b219239dc43c91111d762f9c51153ada64239b496b8c05245a3e2c7828db708de348479a8f77262e361c64e8c9b275a4ce453e81250366347c6bb9337125a2a9421d90f321ee4dfc7769399274e39dc4528e991d92))) (q (ReplayFast.packedGroup 6 0x4f149a48f9e9fcf3ddc79a8f8f15ee1f247cf8f4121923514383887914f63c5c7f390d9032e450a973cdbf25b22a3c6398884992f39b461e901f1b762fdc98a90ef1daa342c6908d0d1a123c3464b8f771e6a3e3c4bd8af70f924b9c7cf8f41219233e46a28707036221e453d91871d763c5c51192ef19c639f431786bb1e5a39646f2936f2039325e4208c3d17c2325c85b4c35a6422f745fb922d19923cac80f90ed047a1a947c38f0923ca4d346029341267230f45f08dbb19ba4ddc98a90ef1b4a361c6908c3526f64e1c7d9884116da01a47868cf50cd217147bb91c9228e3cd46df8f8f20fe455c1b580d71bb237bc73b92a11d224ea47ec4bdda64230145f88bf7269a48b49bb9317262a43bc6c38ea11daa3bfc8f18f3f21d23c2499c8be1187a3c3487a884104f64dec7368bdd262e4c845f891e321d24ce461e8d871d423cfc784931521de3c3487a884126f648b45fb93a3154a4c0c11e86a51f0d4e8e98b932117e2478c8749339187a361c7508f3f1e124c548778f0d21ea21049bd922d180a2fdc64e8c9b270e4e8c98b932117e2478c8749339187a361c7508f3f1e124c548778f0d21ea21049bd922d0d8e4d445fb901f1e564b147b65351a1da08f43528f86a747420c98186411eda44ea5eed37f1b7e41fc88892d9216e37646f08e77270e393c54c8cf517ba1dfc2378f1d1a16343480f8f891e56344c7b690c91f024e8a5eed0ed278a08f416c86a51f22463c7738f7f9f96421a64bcbf517e6195c1355321a69a48b43bf846f1e3a4ddc98b8b95262a43bc6d28d871a1634349909339192e33d47bf8cbd19be336c496866925963edc7848f0d1ebe43d47c78ac117ba39b457b87c926a231446278e97252641dc7a090ed23be3a1c6a28f8921921c1c9925351a60608f43528f8697bb4c548778f0d17ba43d27bfd377262e4c548778d871efe4b2c76b8f0923c63c3487a93511b0e3dfc9658f09245a4c5c76b91e30efe11bc78e928b192e4c8499c8aa527724c0c11e86a51f0d4d469a8937ea64b4c9453d53b99e124c548778f0d21ea210461e93689eff4d3464b8e61245a4c8499c877f08de4ddc66a889f0ee63dfc73693b91e123d7c7c78af70f924c6c98a90ef1d2e4e3c7a0531ba60608f43528f869eff325c3b98cd319aa48b49909339269a4ddc98b8d871efe4c6c784936125ae478c5ee9146a77339b467a931521de361c69091e51b324eb48a3901f1b764f1444b8f1726a23ddc79a8f8f15ee1f247cf8f411a8a3f9c38393b91b614d465fd8bf904f64d4298dccf5262a43bc76a8eff1b0e343468491e51b324eb498d9147203e210403491a521da36ec2e291c9014e404c11e8c1d0bf21a9483d90811dca3b9c7868c7b1d0e389c84e8e90992f48b49909339187a1dfc2379377262e2e5498a90ef1b0e342c6868c97270e42d47369331199232f466f8cdb201e4b2c7848f0d21ea09ec0b68b391186410c98a90ef1e1a43d4560922d1ebe336c66f8e6d0efe11bc78e93771b4a342c6868d09144e3e3c4bd8af70f924b3c6288c4f1d2e4a4c83b8f4121da3cec2918f89250643243bb842920720aea967d303047a1a947c350439f6e379c9049259016a06e45448dad1f0e1a9411e90ed203e3cac6288c5520264b54787926b19e60afc7148bd920863e2486481b11de6462c98792cf24054cc685a922d270e4c8499c877f08de3c7498b8b95262a43bc6c38c9d19364cc485a8e6d245a4e1c9a6877f08de3c749bb93171b0e343c6848cc319aa4df466a90b51cda48b49c3934d26424ce43bf846f1e3a4ddc98a90ef162a405c9b08f5f15823e3c57b87c91f0e1a9411e90ed2606477c9d18f8918a2313c74b889720ee3d0478b9344a02f39b461e931521de3c249378d99275a407c6dd93c50ede033444b8eb722fe3d2478b90171cda407c61e93bea02f3e3c786897b15ee1f249738f9f202e05b459c93c326b21ddc1e185230c564a0280bcf7726be3d049ac8cf91a8a1c1c1c1901721b2474c6b3935d27854df69be8f0926c24b5c13d91e3266a451c352823d21da4e8c80f82d9019a3cac8c78f6b210a4b648098dc124d64a84400934f1e214cc69658ed725163c248f18f0d21ea2ce47c98fb726624d34784931521de3c3487a8b3926b23a1c736922d0efe11bc78e86c725a23cac80f90ed047a1a947c35331a1064c0c3208f6d22754b466888d131eda433c96893a2a69f0a9c8f0537d9b0e47946cc914717f22fec7c9894123924d429a2ce8726894bae6a292eaa6bb2d8481a53458e0e33e46a290d8a16b48b49c3932126724ddc98b8b95262a43bc6c390b5197a4b2c7848f0d1ebe43d49a28d87197a4b2c78490f5158233249bb8a271f1e4a6c795901f21da08f43528f86a68b2f747db50b5a45a4c8499c8c3d262e4c548778d87216a48b49c3932126721dfc2378f1d262a43bc6618cd519a64d14661922d26ee2c549ae93611ebe2b047c7929b1e564df29a2d345269e3cac80f90ed047a1a94998933525ae4cf47868f091f1e4c6c706935f253942d69658ed71e12478c78690f510824da29aed321267230f498a90ef1a423c246cc935d1eee3cd47c78f0d26be4d641c1900726d14d7699c813f108241229a6d22d26ee3b5477f8d871a163484686934d17ee4d746648cdf19b63cac80f90ed047a1a949a08f872672) (q (ReplayFast.packedGroup 6 0x400444b8f17206239f410d920f1e1d4f1e3ce93c6a5af361c99092cb1e124c548778f0d21ea2ce498b8b9525ae30ec91681451a0a4d346c3932125963c247af93b51f1e301c784931521de3c3487a8b39193a326c4f9935924120f0c291862b1bb23794940900f1e1e086c8ff88131ece44ec97a9360a5af3e4c7db53619aa64d6a996d38b2659366622f861d1e214ed66c3932125963c2498a90ef1e1a43d459c922d26e24d340e89387262e3b5c2b28f9323c54c869a6877f08de3c749169377262e4c548778d87198632f466a8cd309b60d9c0699387264230ec67b93b51f1e3c346cc8f0926c24b5c59c8ac123c64cd49b291470d4a04846f3823d242643b48ef8e8711de148c315901f25023cac74b929b1e8239b48008d450ede225c75b8f17276640c47c48429202136669a6922d06ce034c9c38d8723ca36648a38f93128247249a053ad9d6640ea9dacd871a423cd49da8f77203e2ce4876823d0d4a3e1c99a8f091f2647948a35321a69a48b4069938706ce330c98a90ef26424eb436a84b71cda49bc7848f951e823a5c996526fa69a48b4069938706ce361c8f28d99228e3e4c4a091c926813e566828d87262e32f478492d723c6451c6f3936116724c548778f0d201e330c3bf846f1e3a30ec92c92131b4e4cd4291862b0d4a4a0411e8dad21da3cec716901f08523cac5ff8c0127263c3c3ce8f94a75b4c849a68cc326ee4eb4784936115823fec795901f21da08f43528f86a75b4c548778f0d26424d3491680d3270e0d9c9bb8d99275a407c876823d0d4a49bc814935ea4df361c8f291471bce36649378d7d1842484c90a9081185614c460d811d0e8a23dc7cd91c90eea4bb47714d7d82c646643a2908120ba1c9c3ba8f9aa05348b47c38d8706ce3c248f291471672034c7c99386a6434d3491680d3270e0d9c26d8d871a423e3c79a93b51eee407c59c90ed047a1a947c38f0923ca36647c99146a69b48b498b8b951b0e34847c58f051e6a36dc7bb846f16723c749a6932120524d346908f8b1e6a3ddc59c8d7d245a4c5c6c38cbd09b6034c68f8dbb25ee4d5461d93572426478c9bc4dbba69a3e2c6908f351eee09ec6c38f0923ca36649a09146a0534b2c76b8fb71e123e1c352823d20523e2c7848f870d4a08f48768e6d1e0a36dc2378d211e6a3ddc59c922d1b761b5431e8d771f122f740a692f726aa379c61d921297bb327464d90f31e5e4eca6ddcd211f163cd47bb8b39245a4c5c68f85651e863e4c8f15029a3be40a498b85651e863e4c8f150299a3e40a40a68dbb25ed40a69168cb11cda348479a8f77158209ec7829377262e327464d8d0d1a1243cc8f191b51eea288c8008e77186e35246bb8e99148e4aa483b8dd320514ece6858d0d015a4eca610cd8723ca36648a38c211bce48529a0cbfb17f24ddc80981dd04d54c869a68f8b1e0a36dc2378f1d1a423cd47bb8b39245a4c5c5ca8d8726424d049a68f8b245a136c0698bdd1e124bdc61d900c97bb48b426d8d1f01a64c849a68f8b1e0a36dc2378f1d1a423cd47bb89bb15822ce47d893771b4a361c8f28d99228e3e4c7ed823d21da477c5ee922d09b6347c6698cd51c7633dc7c58f051b6e11bc6908f3526ee342c6868eb10f12351416c876f112e3adc99c8e79063a4d1c7c453399e2e3ddc560907b210231ec7438e991e66436471087cf23252f766bb8bdd245a136c68f8cd51a423e2c79a8f7715823ec49bb8d0b1a1a342405687c31eea1dbc75b90c9219639e44d390810b9e3a525eecc3f17ba3e229a0d2cb1dae3edc7848f870d4a08f487691df268205342b292f71b76347a9a0d22d196234847c58f351eee26ec5608b391e0a36dc2378fb126ee4c5c6858c9d1936343468490f321ee478c8da8f2f1f263d0c68f90011aee30fc5ee8f89015a1f0c8658a23134e35246ab4dbba6aa4c4e61d8de7242540066588d0d1a121e248004bdd863a20b48408ffd0b9e40229a3c0ad21914c869a68d211f163cd47bb8ac116723ec49169377262e2e546c39321197a05342b292cb1f6e347c78492f71bce4d54840905d242a1dd46489008a6434d346908f8b1e6a3ddc560827b1f623c149169377262e2e546c38c9d19364c8406981d125963b5c7db90f71a3e3c248f193471f0e1a9411e90ed17ba3a1c6908f8b1e6a3ec473b87752626363474c8e231d2a3ccc2e78d431aed2f7683d8c1d20254c869a68d211f163cd47bb8b39262e2e546c39321269a3e2c91684db17ba4bdc61d900c97bb48b426d8d1f19a233549a68d211f163cd47bb8ac104f63ec49bb8da51b0e3c248f28d99228e4d1c9aa8fdb047a43b4989907b183a404a990d2cb1dae3edc78491e31f264bda989ce871f163c146db846f1a423cd47d887750ad2363474c902d1d2a393498985cf025e35dc6a18f32a69b34847c58f351eee2ce491693171b0e395437a836705ba093c80a8d1f1dae3c248f192f726aa4d629a3d08120ba1c9c9a3522da6ee4c548778da51b0e342c6908d0d245a4d349908bf717ba332466f8cdb1e56407c8768dbb047a1a949a08f8726723c245f08c3d23ca30d473692e7186a4d349908bf7245a2f746648f2b203e43b411e86a526824ce47c38cdb19be33743348a27192e4e1a973d1471b7e4b9c9c38fb319ea3f9c7368c3d17c2407c6858d0d1082444485b8e771532) (ReplayFast.packedGroup 6 0x3e2c6d28f091e1a43d413d9317270e4ed46df907f26423694784931521de3c3487a934d17ee3e2c9968f411ebe48b498b938703a23e3c6c38dd3252230149da8de11bde403c9bb827b1b7e3b247878e2f26563404560877f08de3c746868d091f0e36b435282b1057e08f487691df203e3cac6888d4f1aa63a447c28e95193a3dd416c8ef31f22462498792070d2e404c72990b0993b39b43e1908126e323647c44d879f0e1a9411e90ed203e3cac6a78d531ff14c5e98a90ef264236947848f0d21ea09ec9bb93171b7e4b6298bd32117ee3e2c6d28f091ebe301491693171b0e4dc47c78f870d4a08f4876901f1e5633249bf922d028a4c845fb8f8b201e3694784931521de3c3487a8b39269a4cb47a08db51bca3c3c67b8ddd180a327464d8dad057e364c409932922754a4606b8c63224136967c5934d264230145fb922d26ee369494890150aca3bd46df8de71a424a34989894123924b62690cd211f1e3a4c6bb4f8ba6424ddc6908f8b1e6a3ddc13d93551b7e41fc7c5934d1a4235dc79a8fb11eee2ce49b08c3f26aa49ec76a92f7201e4ddc13d93211b7e3b245f88d871d4248b40a68f3f1e1e38bc6028f05193632748798f671b6e11bc78e8f870d4a08f48ef90ed1e86347c67b8def1bc235d46d682b1261e4e344f685c11e75342e2bf903a9dab4c846028f8b245a4d346908d771e6a3ec47bb8b3926c230fc9aa927b1e86347c9bb827b1b7e3b2467b8f051b6e11bc78e8da51daa342c6868f091e5a4a4466f8cdb029a3f6c11e90ed23be32c48048e6d0e9617047c48f3b21921e749d65009a45a3e2c7828db708de3c749b0934d1a4235dc79a8fb11eee2ce461f935524f636940a68fdb047a477c65890ed19b6337c9908c051e86347c8048ac126ee342c6868d092102417473b80d71b1a3a6474a8d4911b2092c7c4876f0f864a1a9d6d3ad036140262e78423201149ee6f3927aa6ab4d346908f8b1aee30fc79a8f7716723ec49908c05245a40549b893b51e12347c97b93551b6a4eac9088dd31ba204848888e9518624aa46c653619a423e2c79a8f7716723ec49a68d772642301491693611b7e4e9c9958d8d1a3e3a547a1898326254d869b08f091a423e2c79a8f7716724d346bb9321180a48b49b893b51a3e4bdc9958dd11b694d866908f8b1e6a3ddc9908c05245a4a4480a85651b7e4cac68f534da6422fc45fb922d26ee4c548778d871d4236949a6900f26c236fc90a8f0d21ea09ec76493b31fee485498a90ef1e1a43d413d932126c236fc9bb8de71fc13fde9c38ef51e7e3c3c7088e2f1fee2ffc6f7907e9fef341c3bf846f1e3a34146868d091fee407c7958d111eda477c65887891a8a400476688971d6a171c9034ff7a1da3fda9d9d37726424d846df9215262a43bc78690f504f64d347af922d26563e3c0e892d9270d485699093611b7e4d349168c0517ee4ddc98a90ef1b4a348478492910aca3bd490a932117ee4d346028f0925224d846d2922d1dea36fc9bb827b25b148567bb8f351f1e3c349af93131282472496c5361a6422fdc9a6900f180a48b498a90ef202a4dc49da8f09270e3c347af90f51f1e2ce49b0921526424d34602922d202a3c249da9387262a43bc78693711ebe3e3c9b090f516724cac6e88c3b2425485661d92131bba3794787877f08de3c7498b8d871f0e36b435282bf047a43b48ef901f20023cac16c8cc91de63fb49bf536197ee3e1c352823d21da407c7958d4f26c14d369908c05245a4ddc64e8d2119363e2c7828f351b6e3ddc237827b1e3a4d3490a8dbf26564ecc7c386a5047a477c80082d9199e053496c92f6a7674d346908f8b1e6a3ddc99092151b7e4cac9bb827b1d923c146db846f1e3a2ce49168d05180a3b5477f8da51e123cb4948814d276648b49908c051e124a440a693771a423e2c79a8f7704f648546df8ec91daa3cb49a6932b1e0a36dc2378f1d1a0a369474393551fb608f48ef87891a8a400444b8f172062086c7e953b3a6263f6c5e7823d23be400416c8ef320fe37646f78de11aea3dc47725215a69a3e2c7828db708de3c746908f351eee2b0459c8fb1264230149169377202a3c247c386a5047a43b49da92f726aa4eac82e90771cda17947c4921523be4ecc7c09000a42b2ce49958dd51ba2484c90a8c2b1922438c80453b5a62e361c0a682dd26fd4d367c58d211e6a3ddc13d9321180a48b49bb8d1f26e23d0c6df8de71fc14c8698a90ef1b0e4c849658f09269a48b49da9387029a4ddc78690f5262e3b5c8f18b9505ba4b5c7db529b9bea42b27fcc5cf08464cfa5ffc095032e0eac9c152d797f62fe413d8beb04d54ed69a68d8726424b2c7848f5f276a3e3c98a90ef1e1a43d459c8ed7245a4c5c5ca92d717fe33241278fb71bce4a349098c491e823fe47c34bffa62a43bc78690f516721dfc2378f1d262e4a2c8f18bff262a43bc7868d4f1aa64d6c9ac4bff9e56407c876823d0d4a3e1a946d31521de0f0c477862b25194b5e6c39321262e2e549168ed725ae478c1278fb71bce403c6648d05269a4b2c7848f5f276a3e3c98a90ef1e1a43d45608b3902da1dfc2378f1d26ee30ec92c8da724263a1c291862b1f0e36b494086a51c5a08f4876901f1e562ffc600929b1cda4bd47368d051e124c548778f0d21ea4e4c25b8f0f278e3cea97ad1df1a8a)))) (q (q (ReplayFast.packedGroup 6 0x40566c39081202a3a42883cc491b4e441c90953ed9bce2ce461d8f9323c63b5c56c93a71b4e4cfa962c7bb25894fae4ee8beaa6a738a49a953e99c524b141fc931aa7cf1c9c7cd52f99bba4be27bdcbe31ef54f964748fa8a7c737a46d39213004a3e6a7cac7271f294dde3109376a5f738d497d52599bba49629f0cecf20794f7e7698d96a7334e648a253dd89c24b7a9edc1971e814f664a49030a7af1f6c84453999db63bea795cf2b203e43b474e8edf1ec24e645ee5065850e41929eacc6922354f4e61d92e6a19304d415b85bd21914f062bf93c09cd74e0c6f492131b4e39aa9e8cb87152a45029e7cc391bca27cc90453cd9a5e40f29e5cee51dfd4f26632904b987e412a92ec47b21914e9633a8e4921453b2661e81251d913bc65ee8f60a1d7396c6f293909ae3345c6898d70a66729048d392d70d66418a9d8cbdd1789447e88f92c78eea4eb29e0d03b1d8300547598ebd1dd206f4760537398ca1b54831539d99fa3bcc75e8fff002a328c81d531f81820c74826536791fa40ea927c1351815480671793b91d7a3dfa789ce351c223bcc7899195240242844ac924e9b670f0c3158f9aa64f143c542907a9fff13a484a8f7d1d8300a487e502f94fa4142823cc3d024a411a9dbcc3d13e63f7e28b9208a7333dbc9bd539b90263af49e29104a157429485586c11e054dd67b7937a9cd7009499f53378a2e4c629b6ce2f193d2f4661f8fa913763fe42e08bd09b0b25ec60c905926d22f849605357987a41847708c3126ad4d0e9a190d89833237c42e92c0983f30f47d489bb0f923fe45e8cc6120c1368e6ef8da29d9724cc7e58ecb1f05347e6388c6f1a3d4ef62898d0ca6873f0c9034da3954240726d0c29706464b92991c51709264b929ddc8df10ba45726b8c707204538366a2933d89d640f29d5cc3d1cda05ac2de8f411f12247441693aaa5a33b9477392c5a2f63ed4962534f821202349604ecd9d9a481a9aecd492279403683f8ac921894966219900d24b14efe78190a29e571dfc2378f1d1ace3cac6658ccd1ec22f749df8f230d492f765ee8bc91db9359e9328f091f0e3c8c35253bf9d424efc5fb8bf11f0e3cac7848cc91e7d4f0e61c920ea72730e49c953bfa68a3cac5fe8f871e1249b29a2ccc31e164b2a9bed01725fa331c662937ca02f330465f937d97ba2f12687c6d727713e2e4208b391f153efe2cf8fbf1efa4a3a967c97b20b241ec8d280a6a4db49b47505041815e41028f0ce751d5a44d4876901f08de47847818981205a3c5630e8f14a087472496c4f7f94022ec47bf4ea9996215fc3ce8ea920754cc66f083e7218942d69c79197106630e4974509d9c0649ca9dcce2f277136c60968faa979b2dec5e64fbd8b8a3ef29c7cc391bd64b4a952cde107ce4a929dcd3b924e54c6e90193b986c247f2992cecf23f94b167d18d8b017a48ba971c45f25c54d468cb8a8f20fd4c0e6f085f921893fa66f38f9326223fa29d1ce91004a3f629a4cf6f269245127cfcbf11ede3e7a9d4c97b26d1490e6e492429923351464852a3a5464ce2950cedb26714dee7509349a5463bea7cfcedb1f814f1669f8d392279437e5b790de9fcf1cb491b4fb38cae42da64bc1bb1ef14b9e6ee9258986b469c2c053479eee0c0c7aa8df91ae92f361a88bcca6733bec6c84eb1a412403640c920a97bb4ae476e4c99a572326294acedb25294de672b9314a70f239c9c35047923a411a9abc5cd208d36ee48b92ed98d248f260dd1d1215930864b091fea05331a49574c879fea321c7704f9595e64132937cdf322354d066f58c45098a483a808cdef07f609ec582849f215a375483f53659bd6483299acc45016e483a9e3c0c110a6056c83253939bda221c90752f5a2da30f441690411ffa23647cd52d78b9e108c7cd4c9182d618bc8184c2b8b9e11a48314f818e6a2a2c8404fd3894216a47d44ecd9f8640c2800c1cd24513fde6278c5505354ece6e78dcd22354e7e7bb939f1d3148566e78121025a3eac63f8f9aa757418c6189050a08324744169040a50f3b3c8184f7199f23bfc6ec8de91bba37947ec8ee51ee23cb26c6cbe51876484c9088dd31ba204847ab91131f364eb66359128a01320cc5b6919922ae374490952b18df62f946e98dd1256244528d1cf47189237c48cc919d24f648448318dcf1412468a66dcde72411337e4528dc322ad4e365708a651f51347e5708a65267d3aa675492029e870c7441680c120813d1e2e2821913063d1a76acc6b21c549ee2e28c492426369c10c8f46a6c325048e4907ca64337c44208b3920a22a244879320a6ab31ac94f52779f620f0c31592769d2731046f28da6a51b37d49484d219f62065c04a93809deb3ec439b86bd2701405646c8e94a65323648404c299e3a30a48764c9b9cee416a64ec675212534266a18d0d9c8a4912764c91d20a1361e3ba8c6b1706361a7c7cf8f1f61361e6fa9120a76b37d49da4f8f865a0a8c9c0532da65a3ec27afc1211d2948b69168ee4a6772f9499d532d94ca2b849c0534d8656370483f53b58faa44827d7cab71f5d4e1e55b906aa62f26ec0b68efd058a48a26d2cda51f613c6e78d9092a1eb318409b8efc9b4b12842d493809f17482454490b6a64348246e7911aa45b3e9c7965377987a04fc85b4f699ed247fa98ad31521de4ddc9169321180a) (q (ReplayFast.packedGroup 6 0x3abe67b82930dae3ba27c1cc3b1cd53dfe68b8d11196224a2883d2011672354c6a78de5220d4fee795920116724fec7bf8f831e0a3cac7cc91db1e6e03bc7918f2b1f3235546a98d4f1a2e344c68892e127163ea459c89bb1efe1aac1a88eaf24ba3cdc7828f2b1f32476c9c58df70d563abc73183111dee33dc47e8c6925da4acc73e8f41212a13ac27480df1d663c5c827525d86224e0c77b86e511fa425449c8f391d6e1a2c92e90cf1af63a1c4b593c91e813e0e79b86a51f0e1aac0778f051e1a3e649008b391e023a7c6898d1123b60d447578e632752425467b8b7b09d23ce4779868b1dd23e0c8678f2d1cae3f6c74390eaa7f73cdc7828f2b1e1a4e2c90089bb0d6e3db46a98d4f23b24fec736857f08f613d47a08ff9187e31848308c2b20c6316c74a882d1d2235ec890877523bd4fee8078fcf1e563c1435b91d91f32480413d8d551aa6353c68a8d11199a332c6648cc327f63cdc3558f2b1e0a3e646aa8d531a9e35fc7318cf711fa4b848ed938b06a22dec9d4909509d20de406f91871d66463c7568f17238e40ec6718cef267a34546888cc9198639249d28e1b1c16422485490c3116a427299ed38324324cf47a053fba2722f1470090f11026199c302856b17ba282c7888e631596348c67b92e127524ae47848f8721a21a949c18f231c924e9478e8e1b1b8a382c98590a926fe3c3c29d934f1bd6403479450d19e6e403c9c592011aa6353c7428df724323d0427590d5207a434461b923d06a63c3c717930aa5733a846648cc32709480679b8d531a9e3ea4786509d9a5e1aea90ccc611bee4aca9d4cf372716354c6a78e7d0dca222c9c18f411bee318491e4d7f9e563e647828eaf06a2476a9e4c9fd27913dfe7e780ef1a2634446668ccb1992330c89c8bc5106e2f747c190cf1d42395c37a8e8726fe4c4c5e792f7268a3c2495a504fa07633bc81e4eaf9a2a34447578f10a3eb30e41a98da2a527350c86c4f6b90224222984ccf5261146be8d78f6b1e063c4264ccf2119314a5675094031dfe3bea877ce8d1e6a1ada7d6cbfb17f223ec9818dcb254a3eb2657ccb1195e477c7cfcf9f1ede4a8a810ce9d1dbe2f145ee8f6f26f53cde22c8f371a3a40848778f2b23b63e6279bd02121de3cac79b8f989ee733247e78cc32575407e5ca8fcfa01e3f3a810d021203e43b47b9929325292f265e38b6f179247d28cdd4091e3a3c8464c919b209e2dbc95b901726ee3f047918eff0d4a500c7e08eff1f0e3dfc796516f9d3a3b7c778504fa3363c8464c8c3d28123c745f88621027e2dbc95b901703ba4a8c99c8f231fb63dbc77f86a51e763e1c7968f7f11f62e5c82784c30dc245948b79175209a401c52985911afe4ea490c504fa606404c6e592a50f36401c82785d326d13dfe7178cf51dca3b9c15f8f7f235a3af484e519b9e423264a048f1d23362dbc95b90171f823c8c77f86a526ee4804a0153779e461a9432b8c3d26ee36443978dbf1fde4cc48e48068a6ef3cfc7c38f08a3af475c20852019f823bfc7c392011e59466e7338f21193230f4a048f1d17e2188409f8b6f256e405c0ee92a326723c8c7ed8eff0d4a3e1c79692011bc223ec5cb919b09861b848b2916922ea41348038d81167a4da43329224a337404c9818dcb211e1e6c8cd937710be04429bbd007209e012c88c937726d211f461386650aaa08546469218a40333d47728ee7057e4802a04cf1d28123c7495c8f1d27f650149fd8f1d27fa3bfc78a8ea11e3a49e479186a5280205b47de86b71cae399c7958bf11f0e3c249658cc1197e227c7b091d917f2465c5478833148245a45b7917323ca0d6c0e681dd21d2404c886925b16fe489457b9048a4f33c7493c938f1ae62fe47444f159e463c5295ccf230d4a4cbc8a391451e424ae4a039400a813502478e90971e3a3a8493c937b17e25014a058a4102d2465c4198a8f1e461a947c38f092596330465f8f611ede3cec5fc8c3922b64cbc1ad81cd03ba45d48748e8f0c424da42e98beaa8172fe49c78d731d1150268a28f230d4a4cbca0491471e424ae45f89262a8133cfc7c38f08a12f3c8464c909728122dbc80b8d911e461a94a0054099e42425c09f86211e4230e45b792b7202e4e3c0e681dd254629048cb8f6f22ea20cc5478f3b26d2174c809540797e23e1c78491e524c550165fa8bfb250b4a1493654039da63c8c7ed53ffa136294484a4f159fb63b4aa00cf3f1f0e3c2293ccf3f1e123c8c93c53fb9e424fec64c909728024e3c95b508f91f6423a84bd0b5256d500695c919723a6443c54788331932395c8768deb1cce30e472d813f26d22dbc95b8e6d202e07740e690c5202644346e08e751cca40b41889401195a2f145ee8cbb212e43b481684e906f2463c7568f14a12f425c7028b0d235a3ab45008f14a8030c44a0084e906f2463c75d93fea803425c7028b0d235a3aec50093fe9e2b3c5484353ffa10e18747ba53fd9df63f047508bf117f64ce45b79016a7f73a7476f8f6f26f62f747b053e99876336c9738e5f27d23b929fcce2b1df14b06191829725814e8663593a0992f31ac63c9248a74717149d18fd91a96325a9fbcfd91bf23a449d184e127594fd690388e521a9405631e8ac11d0e40545ff53f3896e2b7c8098bd920dd4fc66328c4910f649ec7a3838323aa41829f7c0ad2045) (ReplayFast.packedGroup 6 0x345c6888ccd19964cf465887891a8a198c16c8b6f23214cf66718ef70d4a3e1c6668f0925722f246658edd1ec1338e7808d0519c63c1479586b7199a332c99e8e6d117a13d43c491d920963db45f78f3d1e461a947c38f0925722f2476e8f6097df3cdc7e7900f03c231a478692010606354c6a78ccd199633246618dff0ad2189c9578f55122e1d6c6e0938316de3d8489c8bdd10264ae49bf8f0f1c7230827b6cc6924020c0c27d8f6d199a332c79d90271e7a1a946ff8569176a2fbc956934524c1412e7828f2b1f32476c79b8e7d1e1a48047b68d531a9e13249c18c6920954cf679b8f0119c63c147958f0d1f3248047b68d531a9e476c634933d1cfa222c264904b27054cf67958f051f32476c78084eb267a3c147958f9923b63c046828ce321a23cdc7e78f2b1e0a1adc99e91d918ae3e648ed8f011a0a338c78692011672354c6a78ccd19963324661910d21aa40f47438cef1a8a3aac1a88a0f22722f1476c837917ba0e4c95c8e3f1e1242647c3839b0d4a4dfc791934f24ba3cf46bd92f7021a4052755cf011a0a338c6668ccb1d5644e476c8379072638fc84950d196de3cdc7e78f2b1e0a1adc8ec8f0d24022b046668ccb1992330c89c8bc51026199c2b58bdd21aa4ae47438f091f0e1a9479190271e7a2adc25b86270ad2434482e8bff25824bda825cdf7247a461c5da904a9d571aac47e90951d5640ea886cccd1996443299ecf051e563e648ed8f011a0a3334665933d1116500479b8f011a0a4cf40e88e571e0a3cac7cc91db1116354c6a78f0d26964e0c6348ce324023a7c77f8d55199a332c6778f8328064bdc79e8f09176a4abc95c835317923b747968bc50f3a4e747575401a8023c147958f9923b613ac7805401a07a44361b28a2523223d24886533d9e0a3cac7808d051f32476c6718ccd19964cf479b8c691e1a48046a98d4f1a26344479190271e7a2adc9578e7d122e50049c1533d8d4a3e1c78492b917923b747b0534b9a263444264940192d6433c345826f1dda3c7c86a8d2f1fd5412e79e8f3aa2e738d48ff4fb9a402354c6a78a8b1b0e4cfa780cf371e023c14795938b1e823c3490089bb0d6e3db46a98d4f18c23ee48b98e6d070e1f0c8ec8ff920963cdc6a78d531e1a04dc5e8504b9e76412c6bd5173999a332c8b98f3727163d046308f0119c648046668ccb1e7a500479b8fb91e0232c49a5938b1e823a7c6668ccb0a9a04dc81386a51f0e3c2479692b919fa38dc5e48edd178a4cf41498ebd002a23f481d54019d124aba8b9cf230d4a3e1c78492b917923b747b04e899d122dbc8d880cc9f733cdc8078f051e563e648ed938b1e823184780934b19c648046668ccb0afe1b945b79139178a46c44098bdd019a4ae47848f870d4a3c8c79e8dff1d1248f42a692ff9e1e33f471b879d23fd3a2668b8d111cc62ed47ba4fd79c6e3f5a886c6ab06a24252780cf3726963c14795938b1e82338c7868f9924021adc74f8eff1e0233dc63091db221a4764744939703a23f6ca018ef725fe3cf473386e5176a4abc2a68fb89d133cdc7e78f2b1e0a1adc88691d91f32476c9a5938b1e82338c9008b391992330c7448e5703a21bd48b98f8725ee1a9498993591e463bdc8f18f3d267636528b9c6e518ae480474f91731e5a38dca004e899e6e4e2c7a08ce325fe1a947c38ccd19963c2495c8bc91dba3d8297fcc6124023c8c77b90271e7a2adc97f510d9e6e4e2c7a08c6119c633346658fbd0d4a3e1c78492b917923b747b0517398c230fc4dd816d0a9a415416292289f7b3cdc6a78d531e1a3fe461f920113763c8c77b8f3d0daa4e84615933ea80333dc74f8ccd19963c2479692b926161e745e48edd10263bcc5e2913109d20d4471f909a9f733cdc9a5938b1e823c347808e9f1a26344474381d1272e3f6c97b90271e5a03bc3ce8e37219e3ee48ff53979aa6353c9cb534b9e6e3c346a98d4f27064ff479b8d531a9e3c349c1938b1e82338c9008d171a2233346658b6f178a46c45ee80cd25723c247c386a51e463cf490c8e6313622ed49a59026a7fb3cdc9c58f41187e3c3490089bb1aa6353c6e38c611bee486450893fd280230fc90089bb199a332c6f987d5224241544d2834b1dee446c3528c11268a3bc2a00ce911d2a49e636f8f1588d241529feca1118c230fc90089bb1aa6353c6bc8d9f267d4e9674886df1d29338e5b78ce2a67b3a7c73e854d026e409c3528f871e5a33f464f53cd975e41f2851ccc91986428c79b8f0d1aa6353c6648cc3011a04246c88f3f1e123e1c3529027026e2f42851d2bd1e123e1c3529027026e3452788cea31a56422268acf371e1a354c6a78bd0a7f731142a6920e99c73f3c79b900f19c63c147958f9923b64fec786938b240205b46a98d4f1a2a34446668ccb1992330c89c8bc51c0246c440986670c0a2f7450580cd25723c447848e631f0e1a9481392ed270639248518e1b1c164dfc9e68f4126823c3c67e8a9523fa34d485453cd899234143c48d45279a42a2976cf371962480468b8d111bee486448b8f4125da1e246a2866299c7315c9fd8d151a2233346658b6f1c023b6450583931c863c428c3c1e125d935fe79190270a7235ea78bcf371e1a2ffc9008d531a9e409c77b87352029413e903841d23f94ace71c9088a4bb06249894f83a4022ce46a98d4f1f05))) (q (q (ReplayFast.packedGroup 6 0x4ae47848c431e0a4e2c9008b390d6e33246618e8725823cdc7e792b91e123c1478686b71992330c2a68d5523b21e9c97b92c3220d4b067a083ab12d64bdc8ec92c12425355679b8f0d1aa6353c60f4e899e6e332c6668f6117ba4ae47848ce31ee62dbc7828f2b1e1a4e2c35b8d531a9e377c6f28dad25ee3a2479b8ccd199644e430290f12716355473e854d18323d02744ce89199633345b791390c0a43c47958f991aaa3c0460c4e899e824f5c3d38c1f23b14f5e6668ccb227218148788d551a2a348c72393d69a2b24143728fea98330eac8448feb1c8e241469153a99e6e3c346a98d4f27524e0c60c8d151f9e338c795920110823c1435b8cc9198637ac7448f091f0e1a94806937f06e21ddc8ec90271ee6310c6c2500d999a332c5e48edd1ec13a266668ccb25722f2476e8f609a2b403c7878ccd25722f246658edd1ec1306660c8d15240205b461c920e9a2b403c6668ccb1e1e4ae45e48edd1ec130668078c191e6e354c6a78f051e563c349d493830d6e34548ec856d0eb6409c3528f871e123a2260ccf0f1d1134566718f731d123cdc8078d531a9e3c349d49383199a332c7848f0f1f0e1a947918f1d0eb6409c33a87770f563cf47948d151f9e480413d8cc9198630649bf8dc1201934565e48edd1ec13dce7b98ccd19962dbc97fd25b1ec13a2666692b91792332c76e8f60a753403c6718f73199a332c5b78f6117ba496c95c8f0f18863ef66f6920102da0d4c9074ce3999a332c6718f0925722f2476e8f60a7fb3e6416591daa14731140b68ded241d3dfe61f920113763184830533d905a35ea671cf3719c63c147958f0d27161adc6a98d4f1f0e1a9499e8f411efe3bdc63290a3026e409c9fe93830ada19d47de50a39e6e3c14795938b267a3d047c386a51efe338c78686b71aa6353c8518ff9272e47640e892f69f7b3ef48ec50a39e6e3c14795938b1e823bdc6328c3f1e1a48044dd86b71aa6353c830887b0daa409c8ec93fd0ada4e0a7bfcf371e0a3e1c3528f231efe428c79e8f2b27164cf47a08f0d1f3248046a98d4f18c237fc8ed8c87204e4ea46668ccb1d114ea690c923d27524e0c2a68b6f201e33346659139178a204c5ee92ff2571321e6ff8c61136204dc91e4f7f9e6e3c14795938b267a3d047c386a51e1a1adc6a98d4f070e15fc8ec9027026e2f42851cf371e0a3cac9c5933d1e823e1c3528ce31e1a1adc6a98d4f199a332c8518f7f1e6e428c9c5933d1e82338c73a8f0d24020fec4dd8d531a9e345c6888ccd19963fe46438f3727164cf47a08f870d4a338c33a9027026e3452643d38316de46c40668f750daa361c7488a11190e3a527bfd1d9104e117c9c190271efe0b645b791909eff480468b8d111eea078490c53a58faa4e92851cf371e0a3cac9c5933d1e823e1c3528f231e3a338c73a8f0d24022b0435b8d531a9e398c0bc902718c2486409b9383247a209c0ab8a691bf647647948e911ff2170474a81032146420299ecf371f0e1a946718f051e563c3435b8d531a9e33346658b6f2362033499e87891a8a3dfc7dc91d921ba209c9769382a1bb3cac78286b71f72476499e8cb10f12345c6658ccd16de46c40668d111a8a198c7bf91390cce3e1c3528f2319c6480479e8e631a0a31a49578e7d035a40c27dccf37199633345b791b1019a4cf43c48d451efe32c468b8d110cc62f145ee91390cce43c46828f870d4a3c8c6718e751e1a354c6a78fb91e6e3f3c6a28f870d4a3c8c73a8f2b1e1a3e646aa8cc919863a147809031207a3a1c5ff92f72582437479e807f09d6348a7dcd3831f724bb479e8e5721b94bb67318ce3271605e49769026a1bb3f3c9008ac11aa6353c6648cc30ad24e8499d8e911dae3a5496d91e2a67b3cdc7e78ccb199a2dbc5e28bdd1e0a44e443c8f870d4a3c8c78e8ce31cea3cac786920115821adc6a98d4f1992330c77b933d21ba35ec5f78f37267a332c6668b6f2272199c8788d051e1a3e0c7958f991aaa25ac780903121aa35042758d2297df47645f7863d1eda4e0c33a87770f563cf49bf8f290ad24d3c4e9907a97df3cdc7e78f870d4a409c7918ccd19962dbc89c8879267a43746bd8ef7178a2f7433388031a0a338c7958f0d1f3248046a98d4f1992330c5f784b71e3a39d49008ac11aa6353c7dc8d871d223a5446c904b203e3f3c25b8e7524022b044618cc91986056c46c90791f022c649a79064a097412c83c4befa7063c045f7815726fe4d3c9f692f71e2e38cc9fa4f6d9f9e18f473a92011582354c6a78cc919863ee46c38e911d2a23648409079269e15a49bf8a2f1e79412e2b48f3ca1bb02b46b8533d9e6e407c7e78f051f0e1a9477b8ccb199a2dbc5e28bdd1e463c746718e751e563c349008ac111861adc6a98d4f1992330c73688bd09ea1a448ec90271af64cf479b8fcf1e0a3e1c3528f230d2235ec27a90271e561adc45e91d91cda3bdc6658ccd16de2f145ee91390c0a3c746718e751e1a3e649008ac10e26354c6a78cc919863c045f7815714d239249bf8f29269e4fb44e9828721024bdc83d8e871c662c648458ed71d06478c4d690dca67b4e0c7dc8d871d223a540ad88d920f23e042b48b19269e3cf4832ced71f6e478c0cd80c120ca3ca25f7cf2b1f323c046828bef1e793c0678284c923b53e0e72b81d11f064bda671cce31e02) (ReplayFast.packedGroup 6 0x451a8cfd14717e62fe4793cfb721c732f48f1530f99e638a49874faf89c23eba860ceed1ece351467990d313c647f2607c33920f13c3e6f4920aa43b2d348b953d59b8e4f5294bc56920f14c060d990609f9f073491450efa3c63b5a5efcbdf17b6446a9c0cfb111d2219c9c053899c8a350c9794e8da6f23a3474d8d1d271243ba937d3791d1a43bc8f4926f1eed4eae9bc90eea7374de49cd4f37a7563cda95dcfcf257536de9bc8e671d1a1adc6db8c371a72339c79a8f771f6213ec6e38e9b2602078494b8df318da37ec74a923d1cfa245c3ad81371aea35dc31f8d45164a23a45b7921d1e1e303c4748b250c7e36dc71b930b1de63af46cd8365000e2ec477f90d51da643048718f27107a467a607cc0f21ce3c9c87193071c664bdc872530797d24c1a787d21d1d1a1adc69c8f35186e3ddc0f092971bf648f448b8d751f6231b474a81371aee23a474d8b250c7e1d6c73e8df32602371c6738db71e1e3a3435b8d391e6a30dc7bb81e1252e37ec91e89171aea3ec46368e95026e35dc4748d451d362c9431f875b1cfa4c0427d8ce71b6e2fd45f286fb22224484430849b0cf639b425b8f4521aa3c9c1bd930523422b648464f0fa1ce3c9c3ba91210c563c3c71b930b1de63af46cd800717623bfc8608ed29e1f2fa49838e3325ee439280fd3790efe3c9c8f591d89e833d0479b5267a4ce3cda8a4d01f2291363e80f8d8e999f4de466750f3a6f243ca8c0d3792301478e7e791e2a01f403c7874d57a6f2355a880d379220144169bc9104a2074de48815143a6f2450a87bd37921ed3f5680f8fd4a2774de489d4ccda6f23a327dbd01f1f6d3c367868f36a5733794620920e99c70a5c191926ca7b73cdc7bb93db1f512ffe79b8f0d17fe3d0477a8d74a66b37b499a5379a6f2338a814cbb52051338e67186a51f0e3c2495c8ccd1792332c76e8f6099c7338c7828f729ed73d9c7b54f059e6e3c147de8f2b1e1a1adc6a98d4f19923c2473591d9187a4e2c7fc8d5526b63ef46798e7d1e563e647828ccd19962dbc89c91db10264c2a9c5ce571e6e3c14795938b1e823ef46648f090d6e39ac8ec8c3d26fe3a1c9ad93a9144a4ff467f8f0d1f3248041fd92e725ee2ffc6618f051e561adc73591d9187a48044208be314fa4162661cef719863cdc6648f091e0a3cac9c58f411f7a1adc73591d9187a4dfc743935b27fa33fc6668ccb261e204c5b79138998736b46f18cc3204e1cd46fb89172159330e6a28f0502d640f427591daa5cf3cdc7828f2b27163d047de8cc91e121adc73591d9187a4dfc743935b27fa480459c92e7198636b29add2011672376471792f70b46484a9bfcf3724022ce47958f050d6e39ac8ec8cc91e124dfc97b85a3187a353c7868d5326b6484c6ec8ddd1b5a3ef49fe8cc2a6ff3c147958fbd27fa33fc61e86b71cd647647919201108238bc9d48bb1057628949038e5726fe2f8c53e90c91d9241448138d7b1c9e01d46b8537f9dee23946a290d29cd730f46668ccb1cd62dbc8d84e6b9e6e4e2c7358f4126fe3c349008d531a9e345c6898d11019a09bc9cb90271b0a3cdc9cb902704de4e2c7358f4126fe395c7918f0d240221046a98d4f1a2634440d98f8d219e15b49c18a111e6e3c346a98d4f1a2634447bf93a5270615b496190ce9b0b3bdc52190cf1eea15b4731921927053e365f18b771d9235ea9cbcf3705762ec49c58e6b1e82395c6648f091f7a3c349008841026e0ef47bf939725ee33ec7178fcb1f1a36145f190589b0b39fc7918d171a263bdc28e882d1af625dc8114f8d826e0ef490089bb10823bf46189058a74b354c6a793a49cd73cdc9bf8e5719923c247de8f051e563c349008b391aa6353c67f93fd1cd63c147958fbd27fa33fc9bf8e571c5e4ea45d88a251f963e3486490271666239486a4f8d9f1a3bda735d2f71cd638dc9d4826f144a36146898d11166615b48674d85a04e432477b93d99a8a4f62864c2bd240221045f19058a7533c147958fbd27fa33fc6668ccb1d7a327c8d8537f9e6e395c6648f091e1a480459c8d531a9e4dfc5ae896b27524bda9bfcf371d0e4e2c7a0937f1e6e4e2c7a08c4b1cae33247848fbd1e1a480459c8d531a9e432473e8a11270638dc3d392f725ce330c6d650c99e6e4e2c7a08c4b1d0e395c6648f091e463c3490089bb1672354c6a78f7f036602bc77b8d7b21920db46c28d531a9e3a1421d8f5a9b0b4e0c3d392f7242206e46309054a6ff409c09b83bd1efd330e7de8ccd199633cc987881316de44e2864cd171a2633346658f2f21923802664cccd25722f246658edd1ec13ef68078ccd1f7a3c3c95c8bc919963b747b053b598c64ed29d4cc471cd53ef679b8f0d1aa6353c7de8fcf2752338c7828f2b1f3248040b68ccd199633246618b6f1ec23dcc89c8bdd1886181495c8f0926fe3f3c6658ccd1ec22f7495c8f091f0e1a947828ce31ee6310c795920102da210435b8cc9198636146658ccd1ec22f7495c8f0916de38e47958ce31ee63a2496093d71b5a48040b68fa69b0b409c3ad8d85241e47646f28aa525ed4dfe9bf8deb2582483c8ed8e7d1fd624147d38dac9f7b4e0c61c8fbc98330ac49034da39872368a961cf371e0a3c8c7958f0d240226ec35b8d531a9e39b463090611dfa3fe48ec8b77105a35ea883ce471a824bca960cf371f9e)) (q (ReplayFast.packedGroup 6 0x3cac602816d1eee4a14933935b275611bc78e8f230d4a3e1c6618f0d1ef23c248f29107052e124c8ec832d185e393c7a38f411e6a18fc2648b251a2e3cac98a816d1eee3c347bc8cc326b6441c14b91d9065a124c6028bf119c64a1493393ab08de3c7479186a51f0e2f2478491e506ca199c5128ef31e3e3fac1b89147257a4bc464c90191e5a341464f4d179ae2339c86a88bd1a2e32629b7d36f02da3c346d58941234e3d1c631927524f54dbe7a08d131b0a47649af936f1ba637448928c31222d344e9ad8f7709923cd26c2d315180a05b47bb926726b64eac2378f1d1e461a947c38d85262a0cb4602816d1eee499c9ad93ab08de3c7479186a51f0e2f2461b8ce71b8e0bac79a863f1a2634446d5806902d239b445e8c9917c23eac48790509a2343541b28a251de63c7c9858feb1e5a0dc46884d859b0a3cd27c6d3cb1df5361698a832d17923c2431f8b251ae20d943338a251de63c7c7f58371228a4af477d90191e5a4e5e67f8c9e9a233bec8a24d139e12479468bd147144e4e126b8ccf921a5393e6d5894102da499c5208f9b187643248d38c67225143266e98c79241530be0b68c0924ce29047cd8df10f7e0edc2198bed1bf6469c6178168998730ec0b6926714823e6c7868dab128217148d381691be24e8c7ec92f91bd237d49f18bed241630549738c09181a30be8af8c2f22514b9e98a816d1eee499c9ad93ab08de3c7479186a51f0e3c249bf8a411aaa45da923cd45271a40c293acdd322514ea65b78ef1202e4afa5e4ce391c6e443e8a28f2d1df54a160b6926714823e6c9428dfb02da499c5208f9b221e36fc6f38dab128205a45208df127a64c4c5f68c7b22be30b488b510fa62a05b49bf8f7724ce4d6c9d5846f1e3a36ac4a091d31f26443a942d31502da4dfc7bb926726b64eac2378f1d23a6277456c910fa21e4a145e44d5597f23552885c4c91e09338e0b6937f24ce36ac4a08a4119c62f2472b910b1e564c546718b6f202e05b47bb926726b64eac2378f1d1e461a947c38f091de245bc88393a923b23c346d589411cae3a4c7bc8de524f63d0462092131d0e4e8c5208f9b18ce37ec79a863f099249d495e8bc9248d442e9e79176a4eb05b47bb926726b64eac2378f1d234e0dc46b58feb1e7620443ad8eed2482078493a53a9a62a338c7788b6f202e05b47bb926726b64eac2378f1d1e461a947c38f091bca31047868da126dd338e98a8f2b02da3ddc933935b275611bc78e8f230d4a3e1c7848de51882441c7868ce3262a3a840b68f7726b63cd493393ab08de3c7479186a51f0e3c248f28b6f1bca310478691d3148a36ac4a085c527522fc479f90190c0a442c63b8da71f522b648a3920127463f649058df706a6322c848510ba62a05b47bb8b6f1d42499c9ad93ab08de3c7479186a51f0e3c249d48bf11e7e40648f28f0d1ef2156c8858ad9144e451a885c16d26b63ddc79a8de518823c346d5894124f6484c9048f411d0e4e8c72f8b250c7e442a671d1d919c64dba900c2a31c8a38e41b88f10a7fb4d6c7bb8d191e694ea66d5894124da395c9e7537fa62a3ddc933935b275611bc78e94051e413bc66638cc51de1491e6f28c231b5625040b48df115b236fc9e9924722bd4d6e7868d4d1aa23ea26aad26d179135ae5998d6a9ff3352c7bc8f0ca7173b3c7744e6b98de361c7bb93aa99933a3499fcc6f18e24cfa6a7c4eb16f646ca6a9cc4306a637b490753678d564d9a970cd43032e340c818524d9c8a20446a18e3d1116422484587771a5e24148f890d721f6093465c924ca157282c18690aa9f333e6468e92e11aea4a0c9d54d77914a370c7aa4c9d862232728fbcfeb211214ec70d93bea1df2fdc5fe90eea49733d468e84eb2286350c0cb90d29b933e9c772537d96f60d448e24d7d97fa35f27e3ce611d023f1a9eecc6f27b94b7e63792dea007394474090029af330fc7408d78a5d733e41dc92ea9b1f35cc5b78d8e9b7737dc0f08dbaa4b330ec92c4c219c6a33f461050df9ae6437a600cc0126f948c66e4923097db2fb492552439972490a69ecd3d195a47da734cd3d195a39a2737cc531cdd476e7cc8d7723b53cd67cc8f3523b53ef66bb86b6a20f3cd435b526395be404a97acaf725e93dc67c38f709f1730ec7c55317988a4c5a7aece5b1eb94e264339388a6a733cc9a953439a064d0a990cc4726414c76681931ca59335249644e0d99f23832754ccfd1d513d0e3a58f42985730fc61550a386a6428a687ccf31a1d411e5f190469d932f8c7644c9199fe3242958cc6b25614a364f5928ca523108c948509f8926427a985ccf326154aa663192a89d8b33f476252f998764be29dcccfb2771337e5f28cde9a13219c684519fa33e498a96acc4125a949f6730927ca4e733ec939519fa33e2f2295bcf21256d405e79090169ad74c543bb88e91aa235ac6738d4105d643543338a2522823c7c7b94d6ba62a38e43bb88e91aa23c146b58fd119f2441a7b9c63f1fd535ae474824d03d6435c6b58fea9e0b23a4592863f21ae3bbc7f54edd8eb6461a871d0e921c63f529c2d3851d41332e65b8cb91b154c1666686b71d363a6468e8f3497d33f0499c8f871e593f065f88f871e5a3f0297dce8125f53e667cc8f2b9e564c5672b9314a1cb18bc90e530797623c7c84450e79bd206ec7454f279e4e) (ReplayFast.packedGroup 6 0x40644098f71049e484c8a3894115be36fc821529ba5ce368494d8ff91f72048473b8d5d0e5a4844975902d235230a431380a720b93ee698a92b508de3c7479186a51f0e3c246d092bf1e1a4d7c61d85c51ff204849088941235247440538fb91bd23dc47ec8d0910253ee698a8ff9256a11bc78e91df1a8a399c8768f230d4a3e1c7848f0d0b8a3ee46a28f0d0b8a44cc75d8d090cc63f64734873525de39f46fb90ac9f7318147dc8e7515be1cd431392bd1fb240b46898e4910ce4aca7dcd0ed256a11bc7dc92ef1f1230a4994529b9e1a4d7c2e28fa905d640f46898fd91bd2484c94d91d112814a6e78685c51f523a44175903d1cfa344c7ec873525353ee678685c51cfa344c7ec90219bee42b29d8d3151d3a3b7c9ba93b0a5db22f47bb8f0d271a33dc95a846f1e3a4d6c8ef8d4521b213ac79a529da62a3cac61d8f77256a11bc78e8f230d4a3e1c78491e521d24d6c8838f0d0b8a330465f8c05202e2f1489c8d911d42204c4f98efb253a3d047b8900d1cfa344c7ec93a32416058c4a091a923a2029c97693151e5617147bb8cc1197e44e44098f0d202e3a8477d92b508de3c7479186a5253a3d047b88c3b1f0e3c246028d9113e6403468993a324160e0c803902123be43b48d88a2526b6441c7dc897b068247647c4938d25d54bb692d92ed27ce29b46fb90aca7cf3cac7bb935b220e136c8ec52eda5da499c191873520ba42048568c7d27cd4bb626d91d8a53b4c5495a846f1e3a3c8c3528f871e1230146c88cc1178a32fc8f290e91e1a3d1c94e8f2b026e3ddc7868f4718764d6c88392ed0706475486e85c109b64762976d315256a11bc78e8f230d4a3e1c7848c051b2227cc61d8e5724214a7692d8517253a0ef47dc50dd98c241827dcd315256a11bc78e8f230d4a3e1c7848c051b2204fc28b9048a01b4c5479592b508de3c747bb902123be405c7508efb198232fc89c88131e461a947c38f09180a36448d88bc518764794874935b220e3c342e28f71201a39b44a4878923b2496c46f93b71f924da2806ca2526b63ddc7068f349e03330465f9190a7af4c546638cc523214f9643393e4a5833a04786809527b53a2642e88df1b794ae667192b8a56b4d6c7bb926727554dbe7968efb1d424dbc80b9338a33f47948a39145233e3bc495a4f5b9b2a4b0e8a39016a74b2fcc5fc8d909e4b4c548078d4d25fa2fa49d58f250d493dfe0e8856509b63c5477f8c7525ee3c2497e8f7f1e3a3d642374f7fa62a500a8d3cd4b1a9a1b9479a8fb11d2a320c2e78983234e4a9c0e893151a9a3cd4978846f1e3a500c77f8f158aca136c95f52a7a54e3caa8d3c6e51a9a3cd4978846f1e3a3ddc4dd89ed1cfa49d43728d4d1e6a352c7d88e951eee26ec6328e7d1af235343728f3503661b548d38c751a9635347bb89bb1d2e39f46668f591d2a3a6c44586e518d2345c7cc86df187e3c528d3c46f1e3a34443528e9b1e563e1c7848c9923b224b48d34d11a62a3c8a88bd385193149d698a8c652806365c6228efd03664a5464c51a7913e4e12978ce9b1d2e333268bcf411f7a3a5c6664d85998a32fc785cf0b270936c698a8f6f26f645ba93dcc771f523c32949d315129235146a68a650a2648d477691c3206234a49494db39e822f747de536f9e5a3f0477d8cc7198a3a849d84bc9a62a204c1fc913d1f6a32ac66591389b2349b480b8d911e7e4b9e6638cc527614a167a0928517bb31b46a68e98a50b4c546388fbd199a11bc78e8f22a5cb2dbc9368ef1202e4b92671ce571e564c540b68f7719c6171478692851b5625048738fd924ce4d6c9d5846f1e3a3c8c3528f8717ba4b9c7c98bc926de3d1c7a08d13220e29046d991d91d0e31dc7d48e451876369c93d93151e562f740b68f771e1a4a1463b8fa926de3d1c7a08d4326b6441c52092671b66476474385c51b5625048738fd91c8a4eac2378f1d1e461a9440886051ece491418f8f71267149ee8448371185d393e26d8c9897bb3cac98a816d0b8a3ddc78692851b5625048738fd926de3d1c7a08d1318ee3ea46a1935b220e29049338db323b23a1c72281211876338c8cb8e571b4e336c6ec8dd117ba2f8488a8e771a1a48d433386051ae2422c6978c5723852f7698a816d1a263ddc933935b275611bc78e8f230d4a3e1c7848cc3198e33145138f0923ca451c8a28c9917ba3bec68288bd178a3cb4943d287193d4dbe9428dab1282048461d8e572421330e6028fc1270a4af464c83711ed63082942c16d1eee499c6718f0d1b5625045208df11ef23e6c9428c3b19864dbc63d8e4f02da499c5208f9b26de31fc63d8c3b1e1a36ac4a081691be249ec6d5894102da499c5208f9b26de31ec72b9358a4f74b9c6068c11242249ec6e78db09c9f3d047278f2b02da344c9ad8f77220e303406b8d8523b1393e9738e5726b14dbe61d816d1eee499c5208f9b1e1a36ac4a091d326de4b9c4f990c91c9e395c9b793151e5605b49ad8f77220e290493392e71b5625049ac8db323b230ec4f9920919863c347bc9285275611bc78e8f230d4a3e1c61783711e6a4c5468988e91eee499c9ad93ab08de3c7479186a51e1a171431f8feb10223d9c7b88d9a9c9f3d047a38c63224930be78491e5233d4dbe7958cc318764a140b68f7724ce29047cd8f0d1ef2338c9ad91071b56474c6f8936f262a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x479495e914725cd403698a8de5256a11bc78e8f230d4a3e1c78493a523ca43a49bf93e321bd4ace98a93b1256a11bc78e929d1e76477c79186a51f0e3c248f290e921d64c3c9598cc1197e301465e9017201a2f1489c8d911f72058c4a08bb91dfe45948e492eb1dca496c64d9377169a3eb48a3500da62a3ddc786900d1e823d1c80b8ea11df63bfc95a846f1e3a3c8c3528f871e1230146c889f3198232fc89c881318764be49058ee51bca4c3c9b752b3a62a4ad42378f1d2762477c95983651f364a7479d90eb261e3c8c3528f871e124ca460392e7203236447508bb91df64bac77f8e411dca4be41c19315200e2f8464d92b508de3c7461d8f230d4a3e1c78493a523ca43a49bf90b70cae437a994d31527624ad42378f1d253a3cec8758cf31e461a947c38f09270a4ca453f930b1dd238d43ce92bd19321abc98a92b508de3c749d891df25660d947cd8f771e461a9494e8f3b21d64c3c7dc8eff1dca4be44a091c90706401c8ea816322ca33cc61d90ed1f0e3c2478685c514fe4c2c7748e371c6a1e747ec92bd1c823eb479b8d911c1a2f847a090b718c228442e69054a6533ddc9ad8f34a6ef43ac679935b1eee3ba453f8f34a5674c549d892b508de3c7494e8f3b21d64c3c61d91df1e461a947c38f09274a47948748f0d26fe3acc9eb92eb1866326c959930b1bb238dc71a93a32426058c4a0916523923ee477f8ee51e024af47d6937721bd4ace7bb935b1e693c0698a8f009f733bec95f8ea1202d485e77f92be99374c5495a846f1e3a3c8c3528f871e12145c639c4931b214bae679857f0f3a32c481d86251dd130ce98a93d7256a11bc78e8f230d4a3e1c7848c99222e36146609190a1d74d6c7bb929b837a3cd294ed3151e5630ec95a846f1e3a4ec48ef90ed1eee3c8c3528f871e124e948f290e926b6441c786937f0b8a4a7494d8e4121d6364499c851718660e0c803936921be25ec1de834123b23d047c4938d25d60d947798f7127c64dbc6168f2b262a4a6c9ad8f77220e4a7472092b508de3c7479186a51f0e3c248758d910a2e30ec9d293b123be4ce46198383200e4da44bd91d9077a3d0487683411f123c349c692eb06ca3bcc9bf91e521d2437c2e28f7127c64dbc4a091c902c6459477f930f1e6a3b949858fad1c6a3d6a616c2cb1e694f8e61d8ce325a530ce98a8517256a11bc78e8f230d4a3ddc78685c5276e4d647a38f9b1e820d947798f70a1d74c547958f77256a11bc78e8f230d4a4a7487592bf1dfe4a6c72084931f0e3c249d28c3b18664f4c7728be12762477c8f290e926b6441c786937f24ce171486f8657216e1ee44198b6d27c630b456c8c72985b3f648cf8e2d20123a1c9af8f471f3647647a08a2506e233e44a48d131e3e4e247f590439e6a485631f8fa8a0132db43dc8c3b1be2499c9099211242a4022619d3150706401c5f092b508de3c7479186a51f0e3c248f290e926fe30ca875d315253a4a6c720849317c230ec95a846f1e3a4ec48ef8f230d4a3e1c78493a523ca43a49bf90190cce3e6c8758383200e30ca875d3151eee4ad42378f1d1e461a949738ea11df63bfc9e98ee52032204c61d8f871e1a1714875921326de3dc49878f411cfa410a619d0b70cae437a7cdcf2b26b63ddc8838f0d1d0e4d7c9d18f4723b23d0467c8d451292344c8184e41a62a4ad42378f1d1e461a947c38f0923ca43a464c91171b0a3fa6663925b17894a6e7bb929b1e8204dc7f48f7725363d0409b8f0d1e8e394461d8df1070647547208f9b18c641541a58dc724ae30ca7cdcf7725363d0461d8f0d1e8e04dc1c191d502c6499c7cd846918c241527f4ce57208539067bb929b1e8230ec7868f47026e0e0c8ea816324ce39047cd846918c24152720c38323aa15ec7868f47187637c463190550696371c6fd8c3318224562821d3151e1a3d1c61d8df1256a11bc78e8f230d4a3e1c78485c524264d649088dd31b9e364409681b902423fe47488c6320aa2b6c8ac8c111f55392e1919358a5374c5495a846f1e3a4ec48ef8cb1253a399c7308f230d4a3c342e28d450f124a6c1b286671dda3bcc759918f27ae44c48998ebb226e366c7b88e4b20864c542e28f0d2762399c94e929b1dda0d94759918f27ae199c89891331d76366c95a846f1e3a3c8c3528ef31ee2392c74891df1be243b47c38f091c8239dc30e902d1bfa395c37a92bd11ce37047f4907f1b22130c547888522ae466461693d31935410e8218e691446198c2c6921699372fb48af4e41a62a3c349c693b11cce4a7494d8eed06ca3acc8c793d70cce44c48998ebb0b8a366c95a846f1e3a3c8c3528ef31ee2392c7d48e910d16477c3c48d451962206c3318e631cd228748678e751c82209c7ec93a31bee319c48b8c9b215939069fe8e409937492441f4e4b9e564ad42378f1d23be1e246a28cb126b63ddc8838f0d1ff2392c98a92b508de3c748ef87891a8a32c473090ed1e461a947c38f091e1a39ec9af8da11d1646a405390431f1230a473488d91936198a725d1d9271a144c91a881b1c9639347205043815a430c0a28ec2a5374c5479592b508de3c749d891df0f1235146588cf7253a399c61d90ed1eee3c8c3528f871e124d6c8838f0d25da47649af929b262a3c349af92b508de3c7479186a51f0e3c248f285c51d424b2c9c28efb052e) (q (ReplayFast.packedGroup 6 0x3fe42e790dd23aa0ce40478dab0b8a3c349f48fd91c8a1af495a846f1e3a4ec48ef8d491cae19a47dc8eff1c6233d48768f230d4a3e1c0068811246a481c73b872d05623d948168dc91cea189c9b7908913da3cea9e6cfa91d221cdc9848423001a43747b3933326de46049858f34a59b1ddc84451b59e1a171472283531fb1364e84a800ca64b239420e932521a533c678687370d7a3ea2999c6b3234a023c6d58c3d2452220c8245181a6b63ddc94eca951e694b3e79585c51eee3c349f48fd91db20b747208c3d26b6441c55291d91cae38c495a846f1e3a4ec48ef90ed1a8a4b046898fc31f523de47229095102248d484590891cee1cb44768e750eee40b46598f3b020625ec967907b18621d1494e89b124a542569608d4519ea4d6c7bb8eed21a613ac79a4fc399ea0bac9848fc321a54fa679593151db20b74720935b1eee441c55291d91cae19a47dc8eff1c6233d495a846f1e3a3c8c3528f0d0b8a4fa47738ee51bee3cd43e590951e564c547bb92b508de3c7479186a50cd23ee477f93e91dca4d6c79a87cb1bee3b9c76c82dd1c8230f48838aa523b2395c7c38e3119ea341c9d891df24ce31dc93d8a8b1a9246043e484691dc2318456d86b3266649248d28d531cc64dbc7088cf10f9600345d88f6720564c3c6c98d2b0fba42c2678d2071aba33c461e92cd236933c61678ccb21e632ac6568ca719e2225c12551818f963ddc3348e3119ea3c347a093db09d6481c0068bb107d246ec8158d891996460284acff91ef23a440ec8b83212a4c546338c3d256a11bc78e8f230d4a3e1c78487c920c22b6c3599159234a035c9b48d90a12b3d049609207001a2ec48dd902b1b12332c7004f5d9006346c976ccb5197244fa9f4d3151e563ddc9f48f4125824ad42378f1d2762477c6a28de326b6441c55291d91c6233d479186a51f0e37dc79a84eb25da2a2c5899091148a474c6d1936f0596401e9858ecf21a54bb679592b508de3c749d891df1eee4fa47a08d451bc63b6416e8e4126b6441c55291d91cae38c48768f0d0b8a3fe47bc8e911f8a2e0c736816b07723cec7c48735123a42b482491a50b014fa698a8f2b1bc63a1476c82dd1c8230f49ad8f77220e2a948ec93b121da4ad42378f1d1e461a947c38f0d275e1f2486e808f1b5647446d1936f1e6a37dc53f9091215a3a0c3a88b130e6a32cc7bc8f3b0a96076487593b921873bcc87f537798c237dc82a90911f37474404751b5a37e46d4125881b0e0a39a294ed2b508de3c342e28df71bfe3f640ab902ca56705ac706509d976240ac00691bb19ea0ac43e5909d1f453b6698a92b508de3c7479186a51f0e3b649b7900d202e4a5465e93b123be499c3b980d328113b6698a92b508de3c748069017252a330465f8ed90ed60fe4959935b1eee29fc79a52b3a7721dcc93980d31c05403698a92b508de3c7479186a51f0e40349b792b310264a746608cbf22714a7698a92b508de3c749d88f230d4a3e1c806936f25663d9c094881320324a7479d8e611f361e745a690b29f374c5495a846f1e3a4ec48ef8f771e461a947c3900d26de4acc77983651f3613a47b381291026406494e8f3b21d630ec73090ed1e123c349ad85c526ee4c5495a846f1e3a4ec48ef8f771e461a947c3900d26de4acc77983651f36204c6cd8eff1d7a00542748f67025225cc1fc8fb520323aec8998cf3253a3cec61d8e6121da3c2478685c50afe32c481d8e571952189428e80ad23023e247348cb921864c5465b8cb5256a11bc78e8f230d4a3c342e28e35199642847728e750eee2d845178ddd25f23f64659902d128237e444c91d120e1430e95e90c31bce4fa4976838312823d048ea91c923a220b48039315256a11bc78e8f3b21d643b479186a51eee4d6c71b856d19963d7484a8ee506223cd4816854b1b8232cc8f093cca00f3f645089055203630dc816831114454fa672a93e8a6ef390464d9377262a326c95a846f1e3a4ec48ef8f771e461a947c3900d26de4acc77983651f3613a494e8f3b21d643b478685c526260e0c4a091d5200e472479b92f5262a3ddc95a846f1e3a4ec48ef8f230d4a3e1c806936f25663bcc1b28f9b19364c4c1c1900721da4a7479d91d51e6e25048e48c3b25b20d9427490eb256a11bc78e91df21da4d6c7bb8311207e3cd47068a0f1e823e244168a1118c2415296cd02d0656370496c52f59fb24bd487592b526b63ddc6e092d91cea260484a8cb30a963cd297ad02d062219d484c5377a57a4ddc81692f520123e249238e750eee3f646f48df9242625048e890ad14223cd47068f40a48f4d6c7bb8f631e69402698a8f2b25ea3ddc95a846f1e3a3c8c3528f87201a4dbc9598ef306ca4ec494e8f3b21d633cc8ef935b220e3c348048af7015e47649238f40a01324748048c9b2091402698a8c9b256a11bc78e93b123be3c8c3528f87201a4dbc9598ef306ca3e6c784883323324d646c88be120114bd698a8f2b19364ad42378f1d2762477c7bb8f230d4a3e1c806936f25663bcc1b28f9b253a3cec876935b220e4dfc9338e6d02d616f45218f411f12476448e93290d661df479b8fa525ea1ee2994d315193630ec95a846f1e3a3c8c3528f871e1246948d4905126b22f846c85377862228bc8418a43213149068d59240a5d74c5495a846f1e3a3c8c3528f871e12) (ReplayFast.packedGroup 6 0x47642e28f0d259e3a449fe8ed927d24bac95a846f1e3a3c8c3528f87216a3cac7bf935b1eee441c9ed91d91e1a4b3c2e28e9127fa3b649f492eb230237ec7ec8def1706024c85691d1229630b47a050b5a6de37ac8da8dab23a6452c5228f411a263f646fa90b49f4b05a441f91b526de46046fd8fd91bde42d29e6d403252a3bfc810d2e7257d3dfe2e28f0d259e3a446fd8f7f0e622b6c98a8f2b27fa17147bb8f0d259e3a449ad910727b6476495a846f1e3a4ec48ef8fa91e461a947c3902126de38bc9e68f41229647249bf916b1f4a45b42118c631db24fa4975900d21da3c249d2926722b2035c6c892cb180e3d0c8cd8f89015a4c540848f77256a11bc78e8f230d4a3e1c78491e521d24dfc9ad8f3514fe3aa479d8adf17d6437a7bfcf2b262a17147bb8f0d259e3a449ad910727b6476495a846f1e3a4ec48ef8fa91e461a947c3902126de38bc9e68f410846318c61f93fd19ea3b6487690610b821f243a58f3b1c823e2479a879d196202b453f93c0a29730fc8a550219e564d6c7bb910727b647642e28f0d259e3a447d493fd1db24fa497592b508de3c749d891df187237ac8da81691b56474c5228dfb22963d049e68e331fb242d65c180932159452e6fd8c672492023c8a5842320c245642e0893124454f6e98a8f0d259e3ea42db8ed927d24bac67a900d256a11bc78e93b123be3c8c3528f871e12499c9ed93e903a242d29edd36f1c5e3f2c4019019270a07448cd52cfa62a3cac9fe8ed927d24bac80692b508de3c747bb8f230d4a3e1c9ad91070b8a3fe4967936f187237ac85a91b51b56474c0478a4527b64c547958f77256a11bc78e8f230d4a3e1c76c93e925d64ff4967936f236a474c5228deb1ff24d6c8838f0d0b8a38cc7ec9021262a4ad42378f1d27d23c8c3528f87259e4dbc85a900d0b8a3dfa810d1d901262a2c81053dba7b642547bf91d8a7b74c547958f77256a11bc78e8f230d4a3e1c76c93e925d64ff4967936f236a36ac0478a411bd630e49d891df1a923fe49ad91071e1a499c2e293db1006364c7a0846918c2306c82a92d70dbe47649de8fd8a7b73cac98a935b1eee441c95a846f1e3a4ec48ef93e91e461a947c392cf26de42d46588c391a92352c9fe8ed925d633d48768f091e1a05347dc8eff27b64c547958deb18723ddc7fc8cf5256a11bc78e8f230d4a4d6c883846918c2306c90381d11dce47646d185cf1eb94f6e7a093db240e395c7738da30f124b840e88a4123a64d447bb8ff919ea341c95a846f1e1a17147108d591c9a3914903902d1fb2171c9798c3f08d21b7c6308f9b20354bce8c98f4106ca4b829a8c66723b2459437092451f5a1cb46c8902d1b7e04349a850959eee3c342e293251fb2344c7a0846918c24b362e79054a64b024c5458df7215946d66f58c39241d4d466f59351241d3d766d5808f20a9306e7958c6126b63ddc8838f0d0b8a3a1c2d486bd20aa47647ec808f1bee024c60d4e139c263d7285ad3151db24bac80692b508de3c749d891df1e461a947c38f09274a4794874937f24ce3904a048c071b2242d486f52cfa7624ff476c93e925d63ddc9ad92cf1e6a38bc7bb8ff9256a11bc78e91df236a0b2c99251b5a6163d0461f846918c24ad42378f1d1e1a17148c081bd1fb23cec6f78df70dbe127c7cd90aca59f4c547178e11256a11bc78e93b123be352476c93e925d633d4683900d1e461a947c38f0924ce204c7b39019001a4e148cd8cb1227a32ac2e390f3240e32d465c8d5921f53e6e7cd9054a7fb4c5495a846f1e3a4ec48ef8f771e461a947c38f0d26b64ff498a8e7d1eee4ad42378f1d1e461a947c38f0d26b61714967936f1c5e4f347a08a111fb233c4984800d1ece47829fecfa927fa46d479a92cd26dd4ff698a8e7d27d233d476c900d256a11bc78e93b123be3ddc79186a51f0e4d6c78692670b8a352c6a493fd1e6a4b349b7854d0eb60d4c7a093db1e763f64949909509d648d40b58e3307a22044869872d25e64d0c926908b0cce09343d581a90a3a33a469991331d763adc81a94092006431c8b951e1a6163cd29e6cd4525823f0a967ce7d1eee3c342e2854d1e8235149608fc31c660d4c7ec5173834243067348a22a59b4c5473e8ed927d24bac67a900d256a11bc78e93b123be3ddc79186a51f0e3c2478692670b8a38bc992930b14fe3d044098f67026e284480c800d1e763f649c28cf12336481c28e8ea8a64b38bc6a48cf52582364c9929206a7d34c5467a92b508de3c749d891df1eee3c8c3528f871e1a38c49f48e7d259a39f47188cf5256a11bc78e91df1eee430473e8e3119ea4ad42378f1d1eee3c349ad85c5026e284479d8fd9169a1ddc8b98f67001a204479a8cf126123c447228fa8a1833d046a292c1264a481c860800ca59b4dbc2a68f411a8a4b047e18fa91b26481c47290d3144a3c7c8da8e7d256a11bc78e8f0d0b8a1d6c1a98f3b259a3f629f4d3151e563b6416e8e41187a4d6c7bb9107154a476472b8e31256a11bc78e8f230d4a3e1c78685c527d23f649678f410f924f3498a8f2b26b63ddc8838aa523b23b6416e8e41259e3d043e485c51e1a4fa47ec8c3d1cae38c495a846f1e3a3c8c3528f871ff2173c86e91e11ece4ccc9b7918126163cd28f0d3151e563b6416e8e41187a3ddc9678f4126b6441c55291d90f92))) (q (ReplayFast.packedGroup 6 0x3ddc9ad91070e6a476428f849f1ff2403495a846f1e3a48dc8a28efb1dfe4654a0190e7216a15ea91bccff1c223c349c68d431c6a48dc8769239962a289c7cf52379c7a4ad4237902d1c9a275c7059235246e48e47128cb9144e2c546678cab194e47026d7ca27162a4afa9e6ce67256a11bc78e8f23228a4e6477d93cd1fb54dde7bb935b220e1cd48ec849f2329467672689d72489465695a846f1e3a3c8c3528f871e1246529f4d2b508de3c7479186a51c62389c7c64fc79eee3fe4806935b220e3c342e28c6508d23f1c7898fd90dbe415404791d125ae47649f48e671ff217147868f131fb24b5c8068c6508d21b7c82a808f23a2473c56d8731233a4b3c9bb519d9ff24dfc8068c6508d217147868f131fb21b7c82a8731256a11bc78e8f230d4a3e1c7848d5524ce45dc5798e6725ae023c8e891cf233a2b6c6d78af3201a4ad42378f1d1e461a947c38f0923ca43a49bf8c890ee237dc92490ad176a42e486f835b03ba395c88c53e9a7d240346328ff908d21b7c82a86b3256a11bc78e8f23183a4ad42378f1d252e3cec5b793b0983b40147ed92951e76307424f8c990dea4e6294bd2b508de3c7479186a51f0e3c2424f9195954a227c49692bca16b37dc84dc1e124914fa636f93e8983b403443d91a517c63f7495b52cf989a371c80687711bee492485692cf176a36fc85c4daf9cce3fe436f900d18ca415404791d1239e47248ea8ff5212236bc8968df90912307460b90c521714b5e8068c651eee3fe423485c51e1a3c4c7ec86df20aa023c8e88adb0e624b5c71e92b508de3c7479186a51f0e3c249bf935b24ce426c80686d51ff217147868f131fb21b7c632846920aa023c8e88dc723aa0ce456d8731189a2c6485a8df7259d426e6aa917715e61c9c8228b130ee22fb479a8df724924c948568e6303c22ed473a8b6f1b62467c79d936f21da38d45a690eb196640b42a58e4d1c16426c8ca84e8a16b36bc6048c8920b53c4e7fc900d18ca3f1c95a846f1e3a3c4c6789403252a3bfc9d44f13a5ae3fe48068c651f8e32bc7898e45256a11bc78e8f230d4a3e1c78491e521d24dfc85a92d71ff240346328fc7212a39147fc92971c6e38848448c0f21da36c294bd2b508de3c7479186a51f0e2dbc9b750b59e5646049f99089211639d44768b6f1b624e948768f3b21be32cc43d85911af242d48375339a3024ce46de901715e61c9c7eb90451d0642a2979d37f24ce042497953f3a3023fe40038811236e3d9c8068c651eee4ad42378f1d1e461a947c38f0926b6441c5b78db1233e4aac6cd8f3b1dfe21eca018d7919f6023c8ff8e572392473470193f303a24762795d2b508de3c7479186a51f0e2dbc9b74cafa56a11bc78e8e331c6e500c6cb52f3811a45da710ce37256a11bc78e8811000e3d9c7c88d9b1dfe500c67d93b9083a481a7ebc8111ece4d6c7bb8fd71e69303e8068c65256a11bc9ad8f77220e39d42b686750f5647648168cb30b9e1b546158569020647546075095a6b63ddc84a4f139ff240346328fc725ae4ad42378f1d1e2646046cb8e2128053c4e96b8f131ff240346328fc725e638e47228f771ff240346328fc7256a11bc78e8f230d4a3e1c9ad8777211220447b38f3526163cb46cb8caf28054bce979900d18ca3ddc7fc92b508de3c749ad91071da6500c7b790ed1e7621ec6bc91d506723cac73a837100b6055c8ec8cb3205a173c0819296a5e73bfc77d8ea12751388695a846f1e3a3c8c3528f871e5a4d4672a86691fe13cae71c8e452112001c7c888111ece4ad42378f1d1e461a9467a8669240e1dcc20e91fd17d13f1e0908fc6995f39543348ff0a62b4c546574d7fa62a35fa760d3151d814f0698a93c0a3374c548cd5405a62a50127d6d3151f593e7e98a8f9ea52b4c5494a5403a62a500aa04d31528114f4698a93d0a6eb4c549ba4d67a62a359a7ffd3151ffd4d2698a9348a0334c5480c52aba62a4aaa819d3152065464698a9190a3634c548d84ef7a62a3bda8ecd1d91e553c8e98a8f22a1fb4c5487e4fd1a62a3f428a0d3152281470e98a91c29a474c5469150f1a62a43c2700d3151c01409e98a9026a2734c5489c53bda62a315462792711ded3dbe98a8f6ea00b4c548024f13a62a3fe4234900d18ca4ad42378f1d1d0e33c482a86b323523a2ca0192951dfe4ea28cace11232a32e478952d79e564c549ad8f77220e40346328ff908d24b5c77e86d523b23c3482a8f4703664ad42378f1d16de4ef4a0192951ebb3bfc9738fb8a77b227c0e88e40a5af023c6d5920e98374c5495a846f1e3a3c8c3528f871e1247948da92c3a5864baa6c9cd4924893f4e7e98f0ca01b2dbc8065243a48644fa84ac6e51e692fae9ad8f7711163cd27a1c9e520e14f3698a92b508de3c7479186a51f0e3cb49fe93cca2db3a848a283671931452e2e0906aa16b46740304fa58b3e3ba27bfd315256a11bc78e8f230d4a379c6ee8f8d9f1a45129edc16b1a8a0bac81e52cfa2be42445898beca7cb4f9478653fda62a4ad42378f1d1e461a947c38eff1e5a3b4c3ad8f3b1edd4fa66fb90aca79b338c6f2920e9db30a8c686500da62a4ad42378f1d201a3b649e693151e563b6495a846f1e3a3ddc79186a51f0e4d6c8838f0d0b8a4fa497593fd259e3a449ed91d91efe3e9498a8f2b1efe4d6c7bb910727b6) (q (ReplayFast.packedGroup 6 0x473c0b18de9223e0d4c6fb92cf212130ce6198ddb16de44945da8d771b86436a619cf77252e3d0493d900d17ca3014619851324723ddc94b8f4119f249ec6a18e3d1c4a447c61d8df1256a11bc78e935b1c223f041b286671de63cd41658a7f1b8e3ba47d58c25232647cc149879d1e764ec286bcf0d201a499c7fc91610df64a7a86ad0d519ce435a607ccff05d6435286ecde91876338c1a9920ea5d71c1c9a9538b99fe2ccc2cf938b20614fc68a891531eaa436e2e48e6f21b530ce6a18f0d271a491433392391f83350c7bb8f0d271a4d6c79a82cb09d635c291cd2b508de3c7479186a51f0e2dbc9b74c9b9eee4a5c7a0927b201a22947128b6f224b350c786938d256a11bc78e93b121da3cec8168beb166646743338cf92061444e2e28f0d1fb237a488f8c3b201a4dfc933911321ce484c4f9916122ba31ac6fa8c0d22b14a5e88f8c3b256a11bc78e8f230d4a3e1c7848f0d201a4dfc93385c518ca4a5c35991d52352449461d8ce3256a11bc78e8f230d4a3e1c64d8b6f24724dba892cfd92226439c4f991611bea449437d8d5522b9326e5b793b121da4604617900d18ca447c61d92b508de3c7479186a51f0e3c2478685c519363f0479d813718664ec495a846f1e3a447c8068c6521da460464d8fc11e7604dc94b86b323523c349f892b508de3c7479186a51f0e3c249d2911f201a4dfc93386fb22ba395c9ac53f1a2b2374c72b93f098673a447898de71866467a961d2b508de3c7479186a51f0e3c248f292c2a34746046178c33a42a20440038f67184230ca94bd00d18ca447c61d92b508de3c7479186a51f0e3c342e2929716de36c48768f3b1936468c9b792eb201a319488f8c3b24ce284486e927922c237ec8ac89a5181d4bae8758fd91f8336f472751a399c648e66f2854d244d326e9bf92b508de3c7479186a51f0e3c248f290e916de4e9486f8c3b1e1a40345f181b31936195c91c8c65234548e641990509b7b4ad42378f0d201a17146ed8e491c8a40b474884e122b13c5695a846f1e3a393c79d8f6f26ea3b4c64c8eff1e29393e71b8c2f0ada422440880071fae3d9c619879d19fa47fa601d2b508de3c7479186a51f0e3cb477d8ea11e2a3262607d00d18ca447c6fd9248a23f15ec7bb8f0d223e3d047a38c0f1cae4d62607d2b508de3c7479186a51f0e3c2460792e4985f3c3419682a31f5148569ad8f77242a3cd288fd11f27ca344c95a846f1e3a3c8c3528f871e12303c61789f325c930be6178de50af630ec72b9208a23f4ad42378f1d1e461a947c38f09181e15ec61d911313e64b927c6d2b508de3c7479186a51c7238b47c64c2fa56a11bc78e8f230d4a3e1c7848c0f0af630bc7c992e4985f4ad42378f1d1e461a947c38f09181e30bc4f992e4985f30bc88f935b1eee441c72b8c0323b2303c5b6857b18764ad42378f1d1e461a947c38f092412444c6ec8e4f1b7a36447968cff193e3d9c79a88112429393e1b8900d17c63c3498c8e6d057a393c95a846f1e3a35ac79d92389c9f3ea467c9388985f303c95a846f1e3a3c8c3528f87185d447e9ad8f77220e395c60191d9256a11bc78e8f230d4a3e1c7848c0f23ca447c6ca91471c9d447e88f8c07256a11bc78e8f230d4a3e1c7848f7f8dea2c5488b511fa56a11bc78e8f230d4a3e1c784926d25321bd464c4c03a56a11bc78e8f230d4a3e1c7848c0f1aaa15ec61d8f0d201a4dfc933935f1c96484c9088c031ba6048488f51139e1a17147ec93a31e1d303e2bd8c0f1cae4f4a607cc0f1876444c61d8ce31bca48345f992b508de3c7479186a51f0e3c248f290e926fe073486f51139cae3ddc78693a31e8e3d049ad910726be476474391131e6a344c67c8de71bb2301495a846f1e3a3c8c3528f871e123dfc95a846f1e3a3c8c352921510223d9c9858a271f813dfe7bf92eb257a4514224890500f23bec79691fd07f23d9c7da88111cba385c84551139eee3c349d18f471e82344c9ad910726be47647428e87201a3014361857b1be24ad42378f1d1e461a947c38da71b3a1bec63c8b6f1b624dbc8768e37222636fc6e192eb205a0dc4724908910223d9c8f05113a01a2f94889911517da371c6eb521586e23c3490092151fd54f367bb92b508de3c7479186a51f0e3c24786935b16de467c9b78f35279a4ad42378f1d1e461a947c38f09233e0dc45b7936f1a2618fc7f5924d10214f367d48d432402204477693cca49b3d9c60e4c0f8af6395c6074f9ba38e28fa607cc3b1e1a40342e2921324224ac40908ff91d213636806926716320a5c6c6529798763c34806887b026e3d1c86e4c1d9c6e4c2a85cce3326114efe89a8ead277d48de1e48cff2061389648b900d1eee38947a08c6524f242d456d4e25a4f6350c5b7900d03c237dc48b8c69249215ec873883f1eee4d6c79a927b256a11bc78e8f230d4a3e1c78491071eba47046408e250e6a127c28f8c3923b2467c91b936ea3834b0468192b508de3c7479186a51f0e3c246ec8ded1bde378c9b7919f05964d4477f8ee50b86333e8fe8daf9de60d949e65279987e49e29e6c2cb19fe13ac86950b598d242d29bbc8e521a53d7695a846f1e3a500c94a8f5c990342b464090729c4b3ddc7e38f411c4a3ddc9ad91070e6a476424f8ff9201a4ad42378f1d26ee4f346d78eff2806439c85a857a9c4b) (ReplayFast.packedGroup 6 0x39fc86a8a251e3e4724844512fa25e3a0c7f588111dda33e481853ada2c237ec9d65157a2ba2f9414b915719be37546df93ad233e36c48e48e9122c243b46a18e45205a055c84488111dda33e481890d31cda1c1c9b8905aa58f47547a08c650daa30ac830916118b64b1a6c6cf0d1ee24d7c88f8d5526fe499c7258d8d22b939ee89f93e51a263c347b8935f1cf6447c7308d55201a4dfc93385c51cee1dd44b38b191d2245848ae8d431c8a3ccc68481210e4e301c72583231afa14f4333860502c639d48448feb1c723a0c8228e7f21a63414842513f9ee24dfc6aa911f24ce44fc8ae83231e1a4d7c88981630b8a3f6495a846f1e3a3c8c3528f871e124794874900d21be0d6c9aa8db121da4ad42378f711e1a4d7c6aa911323524dfc88f9267227e45749fb902d1e3a3c8c3528f871e12479487490df06b62dbc19181630b8a3f648068e0b1ca61dd44b391611afa389486e4e539e1a3dc49af8d552226447c80692671ca636c487692b508de3dc4786935f1aaa444c8d4937f223e499c89f915d27ee40b47058f1d1e461a947c38f0923ca43a486f835b16de0c8c05381630b8a3f6471290dd25b54d568cf81dd01263e546be8ff922c2259c9aa4e539ff24d548b050dda1ba3e5479d8e7526de394c5f58b4d19fe38d47b490a0a7ef0c8c05385c51e1a3f649af900d0ad24fdc4f292db1ff144fe7868f7126be355488991a90b8a3f6488f92b508de3c7479186a51f0e3c248069267180a2f9458c829719be455c6ea8dc51b7e4eb48cf8b6f1b623a448b090ed1c7a350c71290dd205a3cec9b78e4d145e2fac5a68e1119fe38d48ff88131ece406489f8973197248c4850913b12b206046538bc89ee335549ad8f77220e3c348ec8f711e1a3d1c94b4f719e823dc49d190d69ee3447c9ad8f77220e47647b8929f185e338c6aa92b508de3c7479186a51f0e3c248f290e926fe36c486f91c921da4f346898c2f201a2f9495a846f1e1a171456c8dbf19be455c81686fb1c923a448448d431fc54f369e68de527c53f8e8ce8604a53f4ad42378f1d1e461a947c38f09201a0dc44138db1233e43b456c8cdf20593dc69ad8f77220e476488f8d551e1a4dfc933915d1ee23a1c9d18f471e824a7c9bf8d55223e499c8ae89f3256a11bc78e8f230d4a3e1c78491e521d240345f1813f21be3f8c9e68de527c53dc66aa935b1eee441c8ec8f7121ad4a7e6038f771e1a4e8c7a38f41253e3a1c4f9911f22a2454c6718d55256a11bc78e8f230d4a3e1c78491e521d240349bf926716de36c486f91c9233e43b41ad8f9313ba4e3c0ee816326de41346428f7922c245545b78d13256a11bc78e8f230d4a3e1c78491e521d2330465f8f011ec20d9492d88bd181d455688b88bd22aa447c8a992b51f5e4d228aad1551c9240b45da8dc127b94d262378f1d1cea15b4413896d1e763d4c8168cb3269237044d68de71f2627749b0529fa56a11bc78e8f230d4a3e1c7848b150dea445a8d1d2b508de3c7479186a51f0e4dbc8d192c29ee33ddc94b8f411a264f949bf8d55223e499c8ae8c0719c64ad42378f1d1e461a947c38f0923ca43a48068b6f1b62437c87691c91ee2338c8e48f771b6243b49bf8d55256a11bc78e8f230d4a3e1c78491e521d2437c5b792971e82344c9f2911f1e1a40342e2856d16664a7c599856d19c647246898cf927114a7e7d48e911ad631ac8cf8dbd271e42249b788111dda303a7b8cf3b1ee23fe46a18e45253e4fc41ad8f77252e3d0460392b508de3c7479186a51f0e3c24736883d117a3e2488b8a53265210e49e353f1a7e2445c68293891cea0dc48cf8f9326224faa7b8cce323923ddc6d890ed180e2dbc7dc92971e82344c9f2911f22a64ad42378f1d1e461a947c38f091e1a40342e28fa91d2231ac6de8faf211245544088e6d117a3d9c81991171ee22f8c9db8fc9266d4fc64f98c3b17c60af428b93371f9248427d7cdb121da4ad42378f1d1e461a947c38f09201a39d41b88827233e40b46e08faea2ab344c9f2935b1eee42244088eed21aa2c9479a51c9a6fe355495a846f1e3a3c8c3528f871e12479487490df16de38e471b919f271e4dba94fd033063e48d26aad2b508de3c7479186a51f0e3c245f98d54a1af40346349113235217147bb8f0d1fb24d6c88391d9201a435c94f8bf1128247246f48f771e1a4d6c88391d9252e3d049c6911f22aa4ad42378f1d1e461a947c38f0923ca43a49bf8c6d24f638946a190dd27e2487c5b78db121be4dbc79d8cff17d62ccc81883651de63c0490e8d9513ba07746e0832b20f94fc67bb935b220e476494b8e2524f63ddc7a0935b220e476488f8b6f26b63ddc6fb8f351a863c349c692b508de3c7479186a51f0e3c2480693b126de43b479d8cff05962ccc81883650cce3bcc8ce902d176a4fc46e0921d233d4a7e7fc8f79253e4fdc73b89f3233237a47bb92971e8230ec67192b508de3c7479186a51f0e3c248f290e926fe2dbc6d890df21da0d6c8168c9b223e403448b90b499373cec64d8cff17e23c349c692b508de3c7479186a51f0e3c248f28beb1666117c60783651dda3bcc780868b243a433c6ca8e7903ba395c88c4c9ba6de0d4c91350d7a22617147bb8f0d1fb24d6c88391d9252e3d0488f915122a640349bf926722ba435c93d8e25193630cc712894123a2)))) (q (q (ReplayFast.packedGroup 6 0x40149ba81d119313d4e95a846f25ba4d7c0b4911f26b63ddc73f882d1e6a18fc7a98811238e46fc7978a3f24823c748768f3b205a3e2450e8b77141e43349868d3ca4833e7c8024f53a23e4ad42378f1d1fd642547b88f531e7646d46d1902d200a4fa47248f10a3573fac893c63f1e6944a66f9935f15b630fc8068c6520c241546e38dfb22c644a489392550ff60d2c8d551639b8e319461f906122c6106c4d29240993b3ce464e535f9eee4d6c8838f0d0b8a4d7c8ec8f791c42456473e854d026e28447ec8dbd1fa64e1a6decfa91f3e17147868a111fb238cc7e9900d18ca43b46de8f19000e3e449845159a6b63ddc883935f23b238847bc8c3f201a3194933915922c211a482a808f1b5647348da9194a39b47342e28f771e1a4564748926722c24c1c7ec935b220e4d7c8ec8e211fa6325a7cfc92d113e3e7a64bcf25192d47367bc900d18ca30fc9338f7722b245842349055011e47346d585c51e1a3a449838fd926b6441c9af91d91c423f4c6aa92b508de3c7479186a51f0e3c248f290e926fe4d048c0916d1e5545666fd8f771e1a31d47d485c5260e3f649ad910726be47647108fd31ef2403463292b508de45642708fc7011e36ac92481e11b624b7487690b91b7a38cc7e98bb11e3e42247b891b523293f1e7bc8c3f201a319483089a524914c1e7bc8c3f201a3194933930726b63ddc883935f23b2388461f8f0d0b8a3f1c636935b1eee441c9af91d91c4237bc8ca4c6d9ef231b47bb8f0d18ea3ea48068df5011e4744710935b220e4d7c8ec92b508de3c7479186a51f0e42448568e830ea23cd485a8b6f1b624dbc8768f3b1f3a07642db8a7f1c5e32cc875854b22e23f2a7e3ce911f8e37bc8ca5307a0c249e48b08dfb2492269490dcdf522b145c67c890fe98db37d4636808f23a236ac39891711bda368c84890ad0ea2486a710d11f16de3d728b1cc3f18ca0d2c82a512da00a4ad42378f1d0a9a04dc8964f19985e4ad42378f1d1cfa04dc78c90889e2730fc88f8dd9195e15347894f79a6b63ddc883935f23b2447c95a846f1e3a3c342e28e871ef249ec36f8fd91c8a458c73e854d026e32bc9c39403200a365c79d856d1c4242228b1c5c51eee3c347bc86df1fb2320c93d8e8726b6441c9af91d9187e40346328d55256a11bc78e8f230d4a3e1c78491e521d24dfc8b1887b1dfa023c6d591cd260e4d048c0916d1e55458e7bc927b187e3f1c2e28f771e1a1b7c7ec8e8726b6441c9af91d9223e4ad42378f1d22c6325c792912d20094e1e88f8caf1c8a4ad42378f1d1e4a42242b68f3b1b6145b68b681cd21bd4606806887b187e3f1c6ec8e45256a11bc78e8f230d4a3e1c7849181242a42244138db1233e43b49c3902ca683399c93d8c3f1f8e376488f91951caa4d049f98f2aa60f447c5b78f5ca25b3f5c79d4c979ee249ec61f8fc71bb2391495a846f1e3a42242b68f3b1b613c9688f92b508de3c747bb889f125a3e7c7928e211e75458e6f59217a56a11bc78e8f23232a3f6c9cc8b15256a11bc78e9195144e500c90b4f799d0e4d6c7bb910726be476488f92b508de3c74786900d24ce17147bc91610faa3f648b18c9726b63ddc79a863f256a11bc78e8e7d0a9a36c479d856d225a3faa64bcc97176a2dbc6d88f5d21da3cec719902d212a3924983512d800e3f5c8eacf9121713f5e95a846f1e3a3d74a018fd71b2d4c1e95a846f1e3a2dbc6d88f5d1e7642e42b69306a1373dc495a846f1e3a3c8c3528f87201a2f8c5b78db126de393c79d4f71a56a11bc78e8f70a5bb15b441392dca2c7499c8b0900d026e078464b535fa4ce4d7c2e7842322c14d7e8068c3f18ca3c342e2935f0eea3a448b181371f8e374c84d5163987e403436a935f24ce1dd48b0937f1aaa2c648ae846918ca30ac39891630e4e4754579912d1d060ce48b885c51e1a3a442b4914f229a447c95a846f1e3a469408490811cea024c5bf8fd91c8a4b5c9bf8d5524ce403458c915d021230fc36a877522c211a46328c2b0e62458c6e78dcd0f263eac4878f94a5af4b5c73e854d195e4a8c8548c5d0bf24eec98f902d19663d1435a92c919e2500c94a90051dfe365c99c8f3aa77743b47a98f6f27623f5c9ef52a39d06264a8d2cc3f201a1b549bf8d5524ce4d7c58c915d18ca1dd48b08c2b0d664694234873122c64a8c6aa937f24ce4eec7d052a3980e447c951516d826e30fc91452a3a56a11bc78e8f230d4a3e1c78491e52546445c64c91470ee64a52951d2b508de3c7479192a3256a11bc78e8f230d4a3e1c78491e501a60b746ca52a3a8063f6c77f92a31df645b28b1d16315e6355495a846f1e3a3c8c3528f871e124794874937f184e437c1ad821517ae395c7ca535f9cae403436a8c6524ce4d7c8b08c2b23aa0ce435985c51e1a3a448a7914d187e35549bf905b0e4e23648ae8f4517ca16947ab8c5d1ba23f1a9afd00d18ca37ec8ac4f71a12a460479d8d971ede3b4a60bd05d182e41e288fcf771e1a40349338c3b223e3dc49af8d8d070646a49638e7b227e4f946898f0d1ee24d7c88f8ce31aaa4ad42378f1d1e461a947c38f09201a4dfc93385c52352029c8ab91a91cf63c347b8935f223e403493393ad1ee20c8c4f980a71cf644fc9f28d131e1a4d7c93d92db0e4e350c73a905b1cda44bc736913f24f639149f28d1319c6) (q (ReplayFast.packedGroup 6 0x4a1e7128353256a11bc78e8f230d4a3e1c9438e2f16de4dba943d11f16de3d72712d00d18d23ddc7fc8e2526be3d046a192b508de3c749ad9107250e340c9608db121da3cec5f5938d205a3cd42758ef91eee3fe494391c116de4ad42378f1d1e461a947c38f091c5e38c49b7919f183630d499251c195164d6c71292b508de3c746d88f3b1bee4d7c7a08d4316de3cd48e08beb2582340c27590d306ca3bcc7c88d9b1dfe3ddc9af8f412582340c95a846f1e3a3c8c3528f87240e4c2c773936f1626368c61a90909df3434c8ec919d0ccd38ae7268d4302d61cb4715538da71a40346fc8bb5249138ae97093e99dda48d2943d11f16de3d729c6cf771ff2447c95a846f1e3a3c8c9ad910702d220fc9c691d9264a4a1c9f494031fb64e647158e351df2368c6cb52879eee3fe441f935b220e4e348ec932516da05a47129287187237b490753e9a56a11bc78e8f230d4a3e1c9f48e2f1c62368c88752879eee4d7c7a092b508de3c748028f3b250e4b048bb52879eee4d7c7a08beb1a86447c95a846f1e3a3c8c3528f871e1247949438ea1252a451c77d93771e594a1e7bb935f1e822fac80290ed1a86447c95a846f1e3a40349438f7726be3d045f58d43256a11bc78e8f230d4a3e1c9ad8d03199e45149618efb1e5a327c6d78f34a50f500c9438eff1d1145de88f8b6f1eb9333e7bb935f1e822fac6a192b508de3c7479186a51f0e4ddc79693509d1313d403a8c991f123a2476453779a0648747b38ef3001a0d949bb9206a64b37bc99250059eee4d7c7a08d43223e4d6c7b793b1200a340c9608ccea71b05a47bb935f1e82350c88f8f0d26b64e348bb8f6f2762401468191b5199e05a461c8ded241d333e9ef8f3512fa0b2c66751b59ede3b4c88f90051c5e38c46cb91b5273145de41f81691ff2389488f92b508de3c7479190ed1e7645dc9c591b51b464fa47ed93f9273145de7bb935f1e823fe471292b508de3c7479d8b3317d643b4786938d110a350c8bb928725c2199c8ce934d20594e2e7bb935f1e822ccc5f58f0d271a350c88f92b508de3c749c58dd91e1a4e346a18ff9256a11bc78e8f230d4a3e1c9708e2f1c62199c796919d1df640b48a2832b1bf232029c5cf5d2806365c36b938aa69b465472b8def26994a1e7bb935f1e82447c95a846f1e3a3d74a018d9719fe4a1a8bbc169187237b4907535f9e1a40342e28c6526be2b6c8bb8ff921363ddc8bb8ff908d24d7c56d8169187e4034632911f256a11bc78e935b220e39147898f151af2415436a887b1d0e47649208f3b234e15b48448fd7236a485a7ebd11f1e4a3f5a920d35b1eee441c80691771ff231949af8adb1e2a35e436a91d90366447c920509b9fb2284493c4f15a2ee3c4c7228f771ff24d7c5b68c3f223e4d6c883854d026e3c542e7841923b2426c6178f19200a4dd40e88c991cae416278ac1370a9a39f48bb8f131c8a3ddc7fc846926be2b6c61f900d18ca4d6c883906326e606cc8ec8c2f1e323dbc78a93de985f30bc09b854d22ee447c792912ca2ef4d7c56d8c3f201a319488f8f77256a11bc78e8f230d4a3e1c784935b220e3c349bf85c51d2245dc2708dfd22461f545089128a2473f648918db124aa30bc7868fa926be2b6c61f900d18ca447c95a846f1e3a43b479d856d212a459c7368b771f1220b477e9127000e47548965167a56a11bc78e92551e7642542b690ed185e3c347d4935f15b630fc8068c65223e459c95a846f1e3a495479d90950ada30bc8bb8e711eee3c347d4935b22d63ddc7868fa9143a42542b68c2f201a4d6c4088605238e3ce489b8a3f219e33548fc90e11e6a283c849516b9fd618fc79a51679f1227f44168efd224e001c8968f912171448e8ec86d51ffa108c416912922463b8c79a8e7d0a9a04dc8b3916b08aa2b0c62e8caf1e8a4f749388dc116de36c48cf8f5d26de43b479d8b4d24be3e243bb85bd26c63d8a893cc2f26b63ddc8938feaa4ab17147868e9122ee37f480684e126be2b6c0b48c3f18ca4dfc43d8137156e3bf44169255247e414c5a9857322ce1c5c7a292df0b4a37446e08be316de489c8d151778b8a3ddc7868e911f524d7c56d8169187e403463292b508de4d6c883937f22ee3a1c2118c7918f61f548ec8fd91ea63a1c95a846f26b63ddc73e813725ba46ac88f854d195e001c8968f9126113d4e7a9887b1dfa20b479a81e124aa414c5a985730e2e3d149388db123923ebc876902d1f12392430e8a1d12ee3c447cd90ce9ea74d7c56d8c3f201a319488f8f531dfa06cc7b8900d187e4d7c56d8c651ea63bf44fe81b3256a11bc96e8169223e3c7472d91b51b463e3492090ed1e7640b47c490951c9228748448811238e46fc7978a3f261a465469e8f5d24ea269c056924e9ee33dc46018f9f256a11bc78e90ed1e7640b47248e4e9f3f3e7c80251778b8a3c347489129026e40349af8adb279217147bb8f0d1d223ea42968c65223e355495a846f1e3a4d6c883937f24ce39f45088fd922ee15342e28f0d14223f6465792b508de305c2e28f0d14223f6461792b508de3e7c876902d1c923c640038f912611305e802912d21da3c64724902ca2ef476436a87751e6a37ec62e863f22463b8c8b584551e8a49c42d28be522ee2dbc6d88c171eba43b479d8e750e6e40b47c485bd1fd6283c64e8810a483) (ReplayFast.packedGroup 6 0x4b829a3d1e91d2a467c74c932d0d4a3e646ff92b507f637bc6e08c81268e39f41a98e771a863e1c2758d7106ca199c77992451c3a4c2c5b7936e9ce7409c3528f871e123c346d48ccd1d363e646ff8dc71ce64ad41fd830304f62ed462e93e51eee406c5b78def1b8247a463d93a520e637cc83a8e6f223949464d88917255d39be73781e924a21cac85753a996de4ad47cc8dc11f0e3c246338b39255e4d1c73e835305c24dbc9728ea71f263f6c76d93a8a5c33c248cf4f779e1a36a46668e9b1a3a3ddc9d5932d1f623a547cc8dff256a0fec6408de31bde37b48cf84eb1e12403c7c38dad05961a949a989491ded4f964d890272512467a9afd2f11e693dde95a89bb1e1a345c6d48c6127563ec46ba8e95142249e26d4cda91b82479a811ccad1952408a75ccae112923f9475c90cea71b4ad46dd8f991d363c349418ccca7533bec75093a8a5ff2dbc6638cc525fd4e666668f5923d23a527aec5c10b9e3b826d8c6e525e23c3479a8d4d1aa233227efcf87223e05b477f8f2d1b463b929e9d11f16724f4a6eecddd04463f7a88fd11f1b622dbc7ae4db19b624e649c68e331eee4d7c7a08d0327ca3c3497080071f22481c85a90b91f514b869708e6d1e1a328c7d4935b1b623ddc9af8f41271a4f9468992b508de3c7479186a51f0e3c2490a919ea6b74d6c7bb910723b24e34719904326be3d046818d5523763bb49f28d131e1a40342e28d4b27623a448458c6b0eea3cd459290d319ca42e42db880307d2461473c8caf203212bc5bd86ba995f43b49c6900d256a11bc724902d176a376c73a8caf1cb636c478e8f230d4a3e1c7848e571fe241ec3a2925327fa1ddc8cf53999ede3b4c9cc8eff26a1328e6518d54a5c33ddc9af8f411aaa3bb49c693e51a263c3486a92e105d63ea26aacdb11eee4d7c7a0938d27ca3c340068d551a0638cc9038cdd1fe23bfc7698f6f216a42e47d44d55a23e2dbc7ae4cafa71a447c6578f7726be3d049f292b508de3c749ad8d55200a4e5c7bb935f1e824e349f28d03194600347fc5397a8064e5c6cb8daf1e69355688f8d551e1a353c7d44d5596de3d727fcd0b5240d328e7bb935f1e82340c9c68d4327ca344c9ad8eed21a613ac79a5397a71a447c6578f7726be3d0468992b508de3c747ae9403272e365a6a7cf7726be3d04681938d223e32bc9f28d13256a11bc78e8f230d4a3e1c9ad82eb21723f0c2db800d176233948dd8f3527623a9c9b78d4f16f6328c35d4db1a23e36c45b78f5c9b6336c47bb935f1e824e349f28f0d1a0638cc7fc938d1c663ddc9af8f411a064f94689935b001a2ec47768f1f1aaa350c72290d3211634bc79a4d55a71a38cc5d88f1f208639d40068eed07d23ddc9af8f411b6243b49f28d131d0a447c6aa92b508de4d6c786900d0b8a3ea493d8e9118d64ec48458ddb1c9240b479a84e11b822c945da90d51eaa39b427f8ac31f76468477188f70b6e42348c292f31cf241ea7fcd207216a42e47d450b5a71a38cc7bb935f1e824f94689935b1a96391479a90b51eee4d6c79a938d26be3d046a18ff91a96395c66e8e331a0643b49f28d13256a11bc78e8f230d4a441c8068d2f0a7624146998d3521a632cc1b28667049a3bb47799133226e342475b917f1ada47f473b80ab19aa40d473a8f4b0a3a476495f903717d234f460581031dfe19d4614907b1dca4ff43a291971b4542d684588110c0a3bb492553b19eee4e349ad863f1e69410e7bb935f1e824e349f28d131e1a4d6c8448feb1c8a410a6b6d38d1c663ddc9af8f411a064f946898f0d001a204490390891fd639146b68fa8a6ff3d9c0069206a71b2dbc2e28f771e1a3f649c68e911bea40346358fa926be3d0488f8d55256a11bc78e8f230d4a3e1c78491e521d24d6c9bf93b11eba42d47868fa925824d6c7bb8f3505963a9a85ad36f187237b41a98f35216a3cec5f5920f148205a46d591d3249201a486f8bb5039a457c9618dcb22ca3ddc9af8f41164a447c7ae92c11a06355495a846f1e3a3c8c352937f24ce36fc8ae8c0706b607748478fb922ea3bfc7328ee514e6389c57c9207001a1f2c8e252c3a58642f45f28e4118123eca8afc5c51eee3c349c68e911bea4d6c8838353201a31ac90781692492398c9bf8d55256a11bc78e8f230d4a3e1c78491e521d2437c8e986e114824d7c7a093b1187242d479d8beb1f523cd45928ded1846447c7ae92c121da37cc8af923b24364ec487692b508de4d6c7bb900d0b8a3c349c68e911bea0d4c635920f02d249245da902d26fe355478e8f230d4a3e1c78491e521d2437c0e68e631b5601a4520935f1e8230e485a8f3b17d63ea479a8b25223e3d749608a2f22d22f8c8238fdd1f1239b45078f1aa2d345a48b2911f1eba1714786938d1d2235549bf92671c8245741ad800b11f645d46c08899244a39547bb935b220e46548ec8e57263d486e96183e7266242bc9798e75042247646598b330a963c6e78d90d49c8340346358f7726b6441c60286fb1c82486c37a8b8323b1483e1a98ded1872483a85ac3531bda403485a8169244d4a1e5528e029d4f38bc9848ea7261536be6a18daea71b447c9c68f7726b63cd47bb935f1e824b0468192871c4a0d4c73e8d43256a11bc78e8f230d4a3e1c27590d306ca3bcc9858f2d1df63a849d4538d96de3d72803c4eb200d))) (q (ReplayFast.packedGroup 6 0x4afc61b854d188a37345239055058a48a26e6d11f186e153498b4c23a03e489c88f92bf184630dc6e68bdf21e6073491450f396de4adc6b9806d24d238045f98bf921e63e625edcbdb2396488a5edcbdb168e42fa8cad2bf188a15346f29226a0034afc8005225a23e1ddc0ab8e41a04e321c79e51919022001c8dd91891b12332c8c84d13a23e3a149fe8caf004a344a78dcc291bd230ec60a8e851f663c8c3528f871e123c6c6b38e409e37447c68992e49c834c149d58d4b27f9350669c8d412281410678e8d7b08de18f480f4c83a3a641846418efca6f7483c6e98dd11ea94f7e7ed93de9f7f24cc5218fbea1db43b48b74db3a4ee23bc7a05175a00a45d48834fbd9f7a35446d94eb198523ac26d9cf411b663a547d85209985248249088de922d247641e1862b25013dbe6909030a2df45bc7b7937a97d72fac78e8d7b08de33346288c55208145a66ba91691aea31d47209382a2d33e146a69106a4372fdc5fe926ca4774cb459990d49f6735346a88cc8981330a42d192149c83354488350bd9ada312c0d98c12a2eb35547d851dd9dea481a6aaccaf1d293ea66a28fa921a54236006908d0352355488052a1989a4a827e7cd1d09d635147e790d29f7333347c38f0925f9408e6608cbf22713f3e43388e9220145f609b8bd09d3b347488388111d3a34748838e751556209c1b8917d1f9e3dbc9bd916e9d3b42d474e8e372586440274ec811216a347474e82a322013a765b78811216a34747f58d2f1d3a34744088f2322023c74900902308dd3a76352922b1d3a48ac40890b51a3a1d6c7dc4e9da2023ee4900854d1e82397467c8d432756434c23786671e3a3cec74e53e5920a3e8a961ce4505464222811ce5d19993ee695f922b1022440472290891bb230e4913522b96de3bec7c38f2c9f9f34747e7922b08de33346b38f3d176a457a915d11f16de3bec8768f1d205a3c8c79d90290d4a1d6c7c38f2c9f9f447c95f90ed16de39749d5846f1e3a40b479191df1e761a946438f411b2e0d949eb8f0125562fa43ad8c391f9d397695f926523ce49ac9c7900ea2fb38dc1b8896d104e2aac73a8d1d220e204416786e7261629fc40983f91de645f475b8b6f203248bc74e8edf1e82499c8ae8e171c8a09e472e910103b243fc9158a1d1f7209d481191391ae6395c961915f19aa3c7479e846f199a4f948ee8dc126614b0e88f90ed1e76359c64392c29f7320445558e372616204c413837124ce457413c8d1d1c8a44040ec83f922fa25b47798a7f21fe48ac50e8ea720323adc0948a77204644e465f90b2a2bb38dc7088d1d211618fc48291431c7a490a933ccb51c1e330489c51659c8a422a76fce3726163bcc1b28aab09d629dc86a515f9e3a3cf48af846f1b82479c6664e9d9d3a3b7c89c52c3a05a4eac237515fa41e3c7479e846f1bfe33346278f54a4930fec88f51d39376447a6d5cac1223d483e181911e97d7230c88f52c189f6447a8cbc0f3223d30a659c911e98171e2c88f52bf82da447a66ac27b223d35b6420911e9a6b32d465b90a0a6cf15fc65893669f4b1b5c7d252f39c763344771508d8e6e4c22771cf67001a204c7228d550562490a8d0cdef0126042483e4fbb99fa38dc4f68ebf23fe32a489c8812a4f73d9c9dc4fe19cae3f826eecc471bb94c066258c6526014d5e4dd8841077a4d5a6a7cbcb13c6434a6cbccf927b13d865b78c9925fe361488b925b19823d82639cde9188e485460a8c729eff289c7bf4ff99dca500c24993d2a72f434c7a050f3925a43ca802cd4d1aa23a4674a8e90a6a311bc78e94029b270e7c6c953fda23e2ce47d88d7521ce3a5276cd01f25063b6498252539e461a927f8cd1d254d32be6a58e98a6d7447c4dd936a9e1b35143c49030a7534ea47864da99b523c3299fd33f1e1933266648f0c9a3f347c7864bd197a23c3260fcc1f1e194e0e9c18f0ca75f4ebc7864f859f0a3c32748ce911e194a069408f0c9fb33f6478653b1a40a1aea775c08d1dd540367228d490a2648d2879c89f21e5355635e8cf5240d410e7138c189e8737e47a152159bd2311c90952db8e4e4b6c4b390809a271bec9cacdf52729475e4da8427018a488c8eb9220a7d34fa48694f99a5ee3c2493652839e1a4a0c7cc8e9b199943e67088cfb21f14d6e9538d1d228540be5f1902ea5a730f49694c15982a484a651ce3902ae422260acc1524153ea643388e92285429e7478bc49e073ab489a93bf1e0616348534cdd99ba481a810c48f1b253bee77d8ea1202e408260cccf518313cc61588f309fbb2f8c15e8fdca16b18fc1968fea9f27447c59c8f929db7447c0b68c39241948b677f911f02da3e1c9164e6f9a723cd288ed11f167230ec6f38ad9222231ec909501b9c5a049c845536f998e331470052e19956329c89e53a99d0a2fdc5fe8da923c60cac6ca53479c5e4ee47bbc41d240d4a265fe8bf71d0a3c346d4851f0656409c94492989ce7324c64a90f2a56b3c742378e75075a25b41538f3d1e1a36a466692b51d363e64739938d122e49447bb8c6723d139ce78e846f1cea0eb44b682a71e7a3c346d48ccd1d3634749d58fb11f3216ac95a90270d4a3e1c7848e732432345c9a38f1d08de39d41d6896d054e3cf47868da9199a3a6c68e93ab256a3e642d58e732432345c99690270d4a3e1c63a8cc92752) (q (ReplayFast.packedGroup 6 0x222c95951f19a8a05ac6d890309c032dbc0368d731c0142f68cf911718962f8c0d990bd20b21cbc972511d9f264b945f28dbf2239357e6f5875b2785486e3ad900ea2df204474e856d1fd54c0e94193fd004a32ba907cfb326be403431f8cc8a1db0b2c8fe52498432260c8ba526da4da32626d5d2f725f236b295fc3531bda4f0a8e9cdf714221f5485651a199aa46827f0ccd51fc137766148ddca603474c9805335a57e4cd29abd357223d31ce6148c72a5b736ac96d52159852485260acc2918294b4e95f92d29e8749247a15163a3a6458a99bcd6d266d3c3e6148f0ea05f35b48174fdd9ada3f729cad395223d3bae775911ea5d335b49744f5da3a63d729e1d2bf278532069248c80a4f3474c93c52f998524be26e4d2bf1b9132ce65990ec9dbb3b7488f4d77a41e35da864cc2921914ed69da911ea7f74afc9fd50e79852439a7bdcc291c95354e95f8d52a7ab4f5488f4bdf97be447a9d0d3a1223d40a6814911ea147428c88f4dbb9b76447a90cd219223d4dce8e99372990f321c88f4c0ba57e4cd28fad2bf23e94976614925ca11f302c84752c1a5823dea6f0d11f0bf2378413d878b2606372c8474fad981633547d65187a30e447a6d1d2bf1b454f268e993c8a4b330a492c5365a57e4d929c9d2bf27254c9e6d59326a663335499853b798524eda823cd6d208d3b266b68ec8a79f30a49e74f8b9f16447a9c7d2bf271d336e6148cdaa54b302c95253b3a766447a808d011223d3fde9608ff6a6434c8488f4c2ba3a630aa946d28d223d42ee90790baa1eb474c87a4e9398523a4a98bd317223d4da66b69368a72330a49c8535998524d6276aced5223d4a46948911ea63335b498c4d879b0e447a995d32b223d427e84f911ea6774cec88f4ffb9b563fea989cc2926254e9e9d3911ea5ab4afc96a4fa7a57e3e9a957d2af223d48f691e911ea5534aa488f5111a222447a7a8cf5121d940b681690ec9d1730a47454da79852369a8efd1df22dd4096812916ea25744ac88f4f899f1243b279dcf3b22dd4ef696093bca55b4b049565121a242447a88dd11b223d304e6b68c129b0730a46c14ffda3a63ff26cfd1d31b3d407695f901c9b03302c6c04f659b563d92862ccd5218948a695f9228a44f4afc9134db5985236d2763cc291d8d4de69bc81aaa42730a490952119852484285bcd6d216d483695f920ca15f335485750ada49242b2905cc29241541be960829a9feb49247fa5091a49242427aad20f1ea942066d59080a0273354809507f99aa41fa83eccd520f941ee6d5907aa0f336ac83c50779b5641da83ad20f20e941ce9249072a0e349248385197a32e41ba836d19720d941ae8cb906aa0d3465c8345063a3a6418a830d1d320c141766d5905ca0b736ac82d50599ada416282bd19720ad3b868e98ee0a0ab474c82a4efda3a63bf2828cd6d20a141266b69048a32b4afc61f8c61232a08649829265201e15346f29226a32b465488f8c29187e403c9329305243630a461f8c0d25ca395c9ac521ba242374c72b9212981b30a488f8c11181a4844909812d2765390688f8f23216a15b44138e409847474c6148c23201e472c61f8c371cfa4994982821920aa06e472b9210a18718fc8618bcaa3972dbc8e992c12396407c6a48d431a72345c61f8c751a9630dc90d911f22de474c8e5901f1a724d7c6a18d171a92357c6ad8c7519ce30dc53f91f123a6472c80f8d491a8634e468b8c3f18ea30dc62e92cd223e474c62e8c5f1a724d7c53f91cb203e350c68b8c3f1abe356c6b08c751a96339c61b9029230e1b5461590611d2a4ebc7ac8a951796359c93288131ece3cf478491351d5a20447c391f70d4a19d481352cd9dee1a947c38f0924ca4b328f8d219250638dc54a8bcb10263d9c80c9023102245747888e75023247c433a914b204a409c36a86a5185645d47dc521ba4361b549388c2b18ba3a548308f5911de313c62a92651cba3dec7848e5524fa4bda90dcd431a72345c6a48c231dee1a949154c01a4363002938d1d325821b546158e951eb2313c62a9270a297465c09b914aa59b33348ba84692599472e8e98d431a72345c63a8d4b186e472c9418a1124f23a547ac8bf717fa2dbc6c88f091f0e1a946e68f99223e474c6148dcd1a92350c69c8d17187e357c6ad8c751a9630dc8798e951f623d6479a8d6724ca3c248078f870d4a3bdc8148f3d1ed64a0c08a8de920aa06e49054f99a01e2f3c8e992c11a923bdc6a18d391a2e31d46a58c3725064e3493c90271d2a3ec47ac8f35189e315453f8f7b2772204c80c902321de3e628e5cd3926be357c6ad8ce716de472c53f8f6b152a2f2c4098f6710224804933915ca39733545b78efb1b9a352c8e58fb11d2a3a5c69c935f1a86345c6a48d5f1ab633b4675922b201e3cb43528ef71b6e409c2b690bf000e18147c892ab24464c7c97b8ea3154a30648cf92431cae3714998531f985230fc09089831cae4842911cc291c5a488a85fcc291e223454911ce331b5a2f3c4c192f8a39734e49af8d5f1ab6339c9d591cb1b9a403c93251cb94fe38dc54a8bcb1ece204474e856d1e213e660e88c989ed72a5460e8e37104e3daa879d1d3187e11a44c190549b9b350c69c8c231a2d3a8e97b8dad1f0e389c60c89050d4a2ec48138f1f0ada3a8a611d2bf0a9a31148ca8c2323a6) (ReplayFast.packedGroup 6 0x379c56c8da69fcb485c8744fd79cae3f5a90bcf230d4a3e1c78491e49faf490460292bb21d22fdc9e98fd71d0e485c78e846f1f664eac666930323ca3ec47848f871b5a1a941da8ef71fca3bdc7d993ab26063a1c63b8e9313064a14746900f193e4dbc8064fe5a2ea3a5410c855b024e345c7f282eb230a093290bd0e923ca3c247c38f230d493f5e9208c0525764c4c5139148a4832fdc9208fd708de3ecc9d58ccd203e0a5c93b8c3b22213f5e87491e51e123e1c3528f1d1e45444690992111ba63744090917501ae44446189120a34f049c8585241a1d2490497b8f870d4a3c8c78e846f203e3ecc60292bb234e301495d8669229237bc6df808d012641fa8d3d2831c6642345b7936ea4833c248f24d7999ea38bc53f931a9c3335fc9c653f9a7f23c228c9cca71956384477991931c324c6a78acf0b1931342e6548ca71a15382669a90f121ee329470490a09e9f2d3490e8f4f27fd3c4e5459174a137352487c539ba78a470a771cd071dc64e6a9a6cbcf265d3bfe77f8efaa7f3494c7c34d9f9e7a3cea922cb5d1b4a3d0296dc10925b548d662591df08d231940d990629dfb45a47c285a923b130d62e78c34a3bb319436a8c2aa06f40dc6844cc58a9a368a77dcb6f1df5355e8e390b52402355a7fecffd22e9429e6348dfb0eea448296dcfb31cd6024c8ba8a8b25b5489637284f5270213ac86a536791fa4d9a760d3c51a454d9e36b8cb11d52386414986d719e64d9c7088bb9278a3b027d4c6d5275e357e63290609a4b02d475850679a4a419a887cccd1a2e443c80f4fc5a2ea4762928cfb327554dae4fe936aa23f36cc8ec92491f794ad67de8f4123b235d46c38e98a7bf37b46f493de9aff46d475091f724e23ecc9af8f119e2230727b2cea11c5e46d48fb92711f664d7c9858f119d4e204c8e0cef306ca492a750cfb31d42403c93293ab1f624bc48e08db7236a4e346e28e3324e2340c2758f111f86434c73a8cc91d2a199c6868e771cae02ac80f84b71ec947067d98ea1201e49949d58fb1199a47047968f870d4a3c8c78e91b51dee35fc6ec8e331c4e38c49418dad233e245c6fb849f215a41cc640889922ea3a547948c6717064ad4928911ea56b407c79e92b5048a187475c4d7fa36a47047508f2d1f0e1a9477b8d45201e35fc73a8f112506127c39a919f154a407a6bfd1b523823a847968f870d4a3bdc6a28fb3201e49949d592f109d6315c7d88b6f24e2340c7338d7f236a47047508f2d1f0e1a9477b8d451f66403c93293ab25e213ac7d88ccd24e2340c48b8df71f8a2dbc6f18def1b5a467c3e58c19056219a40068803176246ec819902b1b12332c89d4fc5a15a32048ba8e9517063f144a4901e9aff4a0c6e28fc321a6332474a83650cce28941268e45252634347c893d71e3e3adc8bf901f1cee481c8458e570a3a34cc29d8f65206a39b48638d7e9e2337147d9935f24e2340c2758fc321a633245128e451e3e3c42750cea11f0e1a948da92711a063ecc6af8dd31bb237b46ef92831b5a371460c800d10063bb49af8edd09d63ea477b4d5f8eb64f0a750cf091d42357c8cf4ea19e122dbc9d291e521d21d6c3348c392452073495b90df1d422fec79f51b59f66345c8da92251c66495a663cd35162a44ea83dd07b198e3314853507ba22e330465f90a6a44b48948f290e916de3ecc8da93ab1f62333483d8d17026e31849788c8724ae3bd48ee86a51ec2312c1de8efd20c2320c73f91751d2a108c85c85b70c7e407c5d883e9230a20b478f8a1d26ee3d428eecfb31a2e46d492b8c871e463cf472493ab1dea4bc483d91dca44b2dbc8da8fb3275641ec68b8f091f0e1a9479192f1190e3cf492b8ef51c9247768ee800d17623ad49b790331e3e14f491251dd9e463ecc68b8c871e7a46d49d592f119ea333483d8ef523ba42e40d48e8d239648d44eb910f203d48d67249235248a40cc32086052449495e6308ccd026e4a0c9c68c3f221e49e492b8d9f22e948969bb8f11244a421a6cfc3bd1b3d46d683d8fb31a2e46d472b889f125a43bc64c83bd1ff649aa9c5d265244e403a99fc5a909424cfa7fdc657209146d67d98d17203e17048da8e5724fa2b7c7fd51b58b8249ac32b8e5720913a26819936f21dd333e80c90eea0f73ecc68b907b199a443c0e8901ea6ef39244138f10a2ef3cb43528f86a21f04dc2e08c61264b30fc6159061186b108c8ba52218b824ebc83052579f664eac7d88ccd187e04dc6e38c61190e49e48ba8e950faa4ed482a834b24de304492b841124413b1664a8c931c5e05340698ec51e9a43da83dcc4f18a239440e88e5724fa407c56f85c120f5306e39b86bd267d384e7238e12a3832dbc77d4ef9a04e1a92712c6a51f0e3c229f1cde527c53c164a48d4512d637147828feb199218142898d089b8b3ecc264935e9d473d9c4088ef31f664b0c88190b526bd4c7e43388e91991327e67c8fb323ee38dc64f8f671de60d947e7935ea4473ecc5fe93ab24ee3dea7cccfb31c92055c788935ea06313246a2903121a61ac45928d09228537363ba92a8a3ef3ecc8fb4e559f66222c9af52719f6634840cb8095267e4eaa8a5cded06a64f0a8fbc2cb26bd35860cb809522854c6646f931898bf3ecc0de935ea59b38f47088e371c8a490a950cdf11fb64a825e6c59f17993dae7248f6aa567))))) (q (q (q (ReplayFast.packedGroup 6 0xd945f888131b5e40c46648b25200e36dc86a8e6d27792fee68b813710f6321c6248f3d20c23a047438db3022a407c7b5928297e32a5460e5287a1de32629b6ccff1c5e07449b6928723fd3f9e9819250a74b3bec9d28e751fce2fc45fd8f2d1c6e3c2481e92651b6e3ecc0f0900720d621ec68b53a59df62fc45fd8f2d1c6e3c248f290e916de4e9481e8bf521be3f7483d8cf724ca36dc7d9925714fe2a548038bcb1d46443a92bcfb326bd3f9e77d8bf117f63cb471b8f09207a49946db8fb3026e401c68b4bfb9e1247948748b6f274a2fd486f8c39039a1d6c9144f3f9d4647fa803ccff23ee3ecc9af931f200d2fc681e8dbb250545168f28f5b228e45145f892e71e7d2fd65fa8bfb25c940f67d9903d1a2e3f9c78492571dfe3bec7f38f091f6640f468b8c3f190e04dc63091b526be3b4c9329251221e3ec47c78bdf1a963a5487994031fb63cf477b8f6b201a3cb47b28e0097bf3bec7f38f0924ca49447d9903d221e3e3c5b793a523ca43a468b8c3f190e04dc630935f1b8e33249828df317be437c8008f2d152a38dc7b58f3d1f9d495e93292569fcf3ecc81e8d17026e31848da935f25ee4e4c9418fe7152a35fc81e91b525ee3ecc68b8c61026e4e4c9418ce71f0e1a9463b8db3203e43cc10c9175199a321c7918f3d26be3f9c54a8c23233a18149008e5c98ef40f48da92f71f664d7c68b8c61026e4e4c9418fe7152a308c6738c871f0e1a947918f3d187e36ac8308e2d0b8235fc80f919d0c0a4dda9c9cc3f1bd2045490581b920a93f9e7d9903d1a2e321c7c386a51e463cf477b91b525ee39247f3903d236a4bdc7d9935f1de630749c98c771afd4e4e7d9935f1de6307481e8d17190e3e1c3528f231e7a3bdc8da92f7026e4e4c6bf4fe7800e339c7f38f870d4a3ecc9af8e4120364eac80f4fe79992472c7f353aba4b236b2673cfb3207a345c61f813718c23a1c63b906119921704196901e9aff3ecc81e91951a2d4e4e7248fb31a2e31848798d4b18ea472c3968e951a1a3d643028ca31cb940f681e92831b8a3ecc9af931f09d633e49c98f870d4a3bdc6a290d306ca3bcc60e8a251e3e3bb46bf92f71cce2dbc9eb8f01250a403c93292511f62339c61d8d4b201a3a5480f8121078636849084ce7a60a319c6fd8fb326be3bcc60e91891f0e1a9497b8cc9260a18fc7f58e75185236b46d5925918f6407c90dc82706e23c8c8138f3d16de26c47aa93d71e0248f46e0921b257930a63e5901b1c5a1eec70b93e4a7273bec81e9283263e37147d9935f09d633e4784926516de4e4c6148efb1de630749428f2c98530d9400390d3186e350c66493050c7e37ec9428feb1e5a30a453f91cb1992339c69c8c0127564c1493b8219004a407c68b928317963d9c4088edf216930a68908edf203e30a406b8e4b25c94e4e77f8b6f207a4a0c98f8dc51afe3ecc9af84eb19f23b4c7ed8bcf1dee351486983651de64aac9eb8f01183a2fa43ad8c391ecb0734914503d9dfe3ecc9af8ed3207a35146a18ef719921a947b28f8723ee3c2460a8fdb24e23a9a81ec9171d0a3ecc9af903d05963a849c992f7187637a48cb900f203a4e2c78751979f664d7c81e82cb1d424e4c97b8c15a1ce37a461d8df71d0a49949288ccd260645d460a8c672242303497253939df64e4c796503d9df640f48cb8efb207a3a8448b8e85225a3cb497b8c3b1bd24c0c9c59250a32f465c75092f7187637a472b9212a32f4e4c796512d922e30e46f692269ecb3bfc77d8ea1122e3a1476986a51fb64f7c7c38c3b1e123cb480e92651e1f02d492893031e1d40f648b8df71f664d7c81e8ebd261e4c2c7b293751c6a44b48cb8e85260649446fe8fb318ae4d7c2758cf91d0e434c3338ebb1cce40f475e930b1c6a465c742930324a24a24291901f1c3a386c9878f6526ea29fc77489171bee3c8c77b8f3d2526252430e8cc9235a39d475c8f02a35b46b473390731d0646cc7328ca120da380c7318cb1103537f63528f871e124992896cdab215a3c248964eb9848a3ae28cbceff19f23ecc9af8a7f207a3af4774930b1c6a4c3c7b29375235a245c6fb84eb1cce3b4ca018fdb25ee2f3c78e8ef71e123b9489690ad20e63a1c741889921a646cc79486671cca32843ac91331d76465c8368e031cd239b47318cb1144544b624f919ea07b3ecc9af8a7f122e37dc2758cf9144a434c81e8e871cda0fcc80f8735215a3fd46ec8e8321da0fe48c18e65232d4dd677f8de91bc62f3c7724f199eaa37048cf4e8b93063a2a617c21918c64152792ceb1193f04848ba52c5904e3a8a7e7ceff24a218fc6bf94031e461a947d991df14fe3074679881307f23d9c779901910220d947e78d17221e08647c790b525f2422c1b88ee51c2e4b12942c75b257131de7d98e87263e0a8c68b901f1892318409b85c120c1344e6fb90ac9a5b47fc6969202a1ef324c64a90f69d2716dc67a8e271d693f962b690b49d6b2ec4815800d23763ad40ec87cb1b12332c87b52bb987a3f5c5fa8bf325d2437a920cfd7180a2fd45f98aa503a24af488b8c3d25d2437a7ebcfd72482301495d90e923ca3c2449692f69faf490460292bb1fae3f947498a2722913f9660292bb16de4dbc4088fe51e3a11bc7eb8fb317ee4eac689928318763334920930522ea31dc8a492011d353a4e56c93a698ef) (q (ReplayFast.packedGroup 6 0x463c86a8f0127ae42e459984f52105364e77d91831cb21f2c9d5922d1e5a4b545e750399f664d7c6d892bf1a8a05ac8858cc91c8a40e40b588110c0a3bb479c8d9321aa34c484950399fd634cc69790d50cce28946c990389f7f36c495f8f739f664d7c71b90072616350c7b38cc910223dca971c29726754eae9d592f6a4a73cf49294fff84324e8289ac72f1b214afe5ed92bf203d2f6e93882a3065a332260dd2711dea306c9284beba4e238dc7088e3d2396356497092ed22714afe7d9931f1a2e30fc74390a71d0e3ecc98f8d170daa319483192bf199a11a48ba52bf9f664c7c68b86d51d0e31446278e5720b54cd67698efea51b4a347d9846f1e3a3c8a946c6a51f0d3be68718f1d08de4a1477c8bf2a1c72fcc79186a497e72fe47c38f0897f32fe45f992e4978f2f1c7004fd79fae438a7eacfd71fa9369679086a5280a3c742379285204d3c865fa8f871e115016a028f20a4e349c46b38eff24e23ecc98f8d17250628449288ccd267e500c6d2901f18c24a32938d271199a49447d9931f1a2e4a0c99a8da5203e318494653359dfe4a0c93892511f664c7c68b8a11250a3b4c99f8fdb204e4bdc7d9931f1a2e318477d8ccd266a3ecc98f8d17187e49447d88a111d0e418482a92791d3639fc416834b22ea3a546e392191af64ed46b1926f257e283c6088f2d23ae317c6798a7f23a643fc6ec8beaa51b3ecc98f8d17187e2844743928520c249e43e49175276a4a3449880c517b6474a5f5cef323f94cd67d9931f1a2e28447438c6524f245d46fb8df322c64ed299fd3fd2726318c65752719f664c7c68b928324e2407c99f92651e124bdc5088c61272531c65d5921898df3bec5218c6f18e245d49418fb3266a2fac796813518be167c67986d71dd2204c77991351d5a13a47ff92e31f7e39d46d48f3ca4e34a0c9388fb3263e345c61f8c531d0e28446fb8c61215a418404985d90f92484c93e92f6a4e33c245b78c00a0eb319436a906098a73a1c7d9931f1a2e28446298bf7250a318461f8bdb1bf31f248304bdb98c2486461f906120aa1b541a58bdb2765314e6278c531bf2279483a8dd121594c7e98f928324e24e0497b8de91d0e30ec72b92129cd70d4c80e53819e12499477f8efb24e23a1c9428ed31f6649449c092831cd6347c78d92f71fb6409c77b8e5502d60c446ae8eff1df64a149388ed31d0e49449c08e6b19f2347c78d8fdb204e3bdc188816b1caa4bdc9418fb31aca358c65793db1bea199c12691331d764d7c63392bf22423cb473b8a7f1eea460c5078e689abb3a346ac8d5d26be38341b28eed1de642ac70d930b1e5a37b41a993c29e374a0c6f48c3b1cae484a68fd2512702347c80f92711d0e3c6c7848f8725ee1a949fe8f231a9632bc79e893118ce4e7a78dcefb1d0e49c468f901f24a24e047358f1b250633349428fb327be3c8c8138f3d1caa32249418f7b1b064b92644d2f7191237b49ba8f2d261e3bcc1b292b326bd322677d89e51bf205ac72a8cf9215a3a6c1a98e0d1e5a0d9453f8ef31f4a487477493d71e0245143ce911714ba370483f53df9dfe3b4c7ed8de91876395c9094f1b9dfe4a0c7698ef70d4a3f6c7c38f7b1b063c249724e6b9dfe49449c09283199a347c80f92711d0e4a147698fb31cd64c148ba91cb1ab23c6c9ef90e725ee500c7ed8f09204e3224942902723ee384467c8fb32506407c7359305239638f46668b6f25b6451490e8e351c16204c7b390fb25c232e489c4c899e7a15a44f28c8916de41e46f788d9228a4bec6bd52dba5b63bac6c84c898ad227947a18c8920f14f7e9288fb327024a0c68f901f1cd633348ba927127bd4e4642e88df1b214f7e77d90e7244e4bdc79652ef999a407c96d8eeb16de3642820ceeb25c9489e6f68c3906a6489a78dd1cb27024a0c68f901f24e23a1c736863d1e364a0c7d9901f1cd632bc7a590409e373c6c9778eff1df64a147698e7d23ee395481386a51fb64f7c7c393911e5a17646208ff519163ac278dceff250635ec78d9402a0833bfc126917f1d6e199c8998365203e29f473692851da634f487392f728063f6c7849041204e1c1c86681350ca24f5c780903527de445a866c24d1d6e0d9486690cb056e02b46708f01222d347e68f932d24a14a16942903d199a45d490093a51c323a8497b8c3b0242395c908503da40240f463593a51f0e1a947919201207a4e8479e928518ea3a347d98bfb1a2e40c46e2938d1b6e209c9af8b25216a3bbc6b84c6ba14e407a900d285207a49449d28e191d424bdc93b920118ea31ac63d8c791d1a49449d28e191d424bdc93b901f1f662fec68b90311b8a4e3481e8db7199a3e1c3528e671d362c946b88365144a3c7c85a8e752435480680f8fb317f6345c94290311b8a3a149c6903d1b6e333470c93a51f0e1a947918f1d260a3a6c0f084eb1ae2199c5128ed9233a3c7c73b8f3d2402402c6ff8f291dba06dc5b7900f1eaa37048a25031a07a36ec941538da4a23ecc5fd8d17207a4e046dd9282a50b4e9470c8ea125ee4994942900e97f73bec9d28e191d424bdc81e813718ca21ec8f68c8320c208648ba8ccd271649946f2900e9c334e947c386a51e4640f47d9935f1c3231a497b8bfb207a4e3471b8fb326be2a540f093a51f0e1a9467f931f206240f49c68fb326be2a547798c1ca063) (ReplayFast.packedGroup 6 0x313c62a8e6d09ea41bc5b78be3204640649434fe79df64a0c6c3931f16de3f9c9289305195e472c9fe90d306ca4aac78093d7242a3cb480792f7270a0b7464c8e5714fa2f8c61e90518cae41427f3d26b24ca403c90acc391bda073473552279df648ac823901f1f664d7c6529283263e4a1481390250d4a361c7c38f09244e3cb49bd8daf24ca4c12915cfb326be329494192850596222c81386a5244e48aa823cfb326be13ac652931f208e2ccc86a83651de64dec9419215201e30e46f68e6b039a4aaa90acefb2506489c7968e57154a2c547bf8a2725ee485497e8fe6a08f3bec7d9935f09d63294941931f250a3cec81390250d4a3e1c78492271e5a4dec779836521aa20f46bd90471efd4dee71a930a994b33e498f92851f663714652937b1c72315c9af84eb1f320dc46ab8eef18a6111c097863f216a35ac35288110c0a07ac79d90251c863e1c7768c691e12434c86a8ceb19da39b441e88bd1af64ab41b88e391c92382c92190a50f7610d48c252ad9e7a2ed495692cb208e32627cccfb326be13ac9bd8e39194a371467c931f1f32204400386051dda462489b90d319d633b46a18cc923f618fc8dc8e491c16055c92193bf0f961eec02290b0a3733bfc7cc80071f224c7c62b8fb326be13ac6e28cf910223bb48698d43199242e431f8ce521aa3d9c60e91bb237207ac80f937b194a4f943bb8d9300ea13d49be8c531a6e4dbc90286a517d21aec3dd8dc8a7cb3bfc76992851e76409c8128f3d0d4a3f6c7c3922325c64f927ccd01f1f664d7c275937b1c72371467c931f250a3e649938eff26f64c7c71c8f99203e3ecc9af8ca51b8a3b4c94283650cce46247c89037199218fc85c8c291fd61ddc81386a51fb649647725327a1a6435461b8d431cda332431f8feb0eee016c79d9027204a3c7479e86a51e5215a45da8f8716de4ab47848d911cae4c9a9f2cf0925c94dee942937b204e1a947c38f0923ca3cec78e902527ca407c6528dc51d0a4c7c7d9935f1ee60d943338a251dda46247798f1f1d3a30748058e971e52342477d8c292459342666491cb1a12467473b8f3d1bfe2ed478c89811b2a370c85d4f739dfe4a149bd902518d23ecc9af84eb204e1a947c38f0923ca3cec9f2901f194a371467c931f1da643548698e6d117a350c664863f1ee642e42db8bb107d2461478f89f51fd53dce7ed8f73104e3cf45da92ad2596365464c8be30d5e4c827b9cefb1dfe3ecc9af931f09d6371467c90d31a86332431f93e5203e4a149bd90270d4a3e1c6528f73216a3cb400381eb238e46248c691911dfe18fc1228d6f0ab643dc6e4922f1c5a1f2c8585191a30a1eec6e44f199bfe3c629bdd3e5203e371498f8fb316664dec9f2901f0ada46446e2931f1ee5464677d93e5203e15b498f8a251e3e3ecc62b935f18a63454352922ca6f74354275935ea7cb3ecc9f2935ea06f44dc81b53e59dfe4f946528fd51b8a33e498f8ed3250a13ac9bd8f2117e63e1c78491911dfe4dec7c38f0909d634649f28cf91da64a148af8fdb2806409c9f48c52a32340948ef8ef71fb649649118ee51c5a24143e591911e3a39d43d58f2921be467c972880115b236fc6f3907ca3233bbc68a87bb10224df48c8515fa4464106820919ea7d319d473a8f3d233e37fc9f48bb51b823d529bdc4eb1a324f9467c92850d4a2f3c79190271dee314c61d8e750cea3cf46ff93e9176a3b549bd8f2522bd4f966528dc519f24c7c9428fb31c66315c9af84eb1e224f943528f23204e3bdc6298f1d1cea1eac33a8f291e7a39746ff93e9176a49446bb937b1eaa372c6e08d951f6e467c77892b71e12403c8f181cd25a6101c64c908f244a30646d653e59df63bfc98f8dc51f664d7c7888e331f0e4f947964c1986ca3e4460c53e59f4e48b477387cb183249a45d88e1720564f92934ce33120a3064752cea5211532969428fb3194a407c9af92691f66315c9af84eb194a407c6028dc519f24c7c9a68bf11f0e1a947918ef718a639d433a8f3d16de37fc9f48bb51e02408c80b8f5506ca200c6e090d31e4e350c85c8cc897e34d347d98bf126bd49a68138eff0d4a3e1c7848c051da62fc497292230ee63f6a94cd22324ee497494c4bf19df63c2465f8b6f17e22fe45fa926897e3408c796881317e14fa66e2931f1cee313c4989305239639149f44ca5994a315c77d8dc5263e44c46298f7322ed329662b91311df6396c6e28cf9263e3ecc9af84eb18a61a949168e2d120a1f2c7778feb0f7620440039191238a462465290b098a74a148138c531ded44c677d92850ada409c35291311c6e38b491651319df64a142b690270d4a3e1c7d9935f1b8a44c42b68b15197e3efa898cf2d2616204c5b790229f7f4a1481386a51f0e3c2477c8da524d3467c9c79268a07330e42a6922918c20b1498b8a4720a94d3672a87771c723bbc3bb8e55263e3ecc175935f0c7e3fac408937d20653bbe67c931f1f664d7c66484eb239639148698eef21113c9e793914724464d32629cdb1257e3ecc9af84eb18a63bec7d9935f207213ac67c8fbf1b624afc8e58e4521a6199c51291311a123d2478f90891fd634546ec8e331a664834599901f27563cb461c922d1db634945e7520d9df6424c71f89d7245a407c5e793ab18763cb4692920c98a7332431f8feb1022001c776937d1f22))) (q (ReplayFast.packedGroup 6 0x38fc43a90989d4b38cc85c863f1d493a7685a900f24c9457677d90b522ba432460d8cf51a0e3ecc6528d171c5e317c74e8f091f0e1a9477b8c651be633346278c5525823a247b38ebd001a481c98485c72202472c87c8be719a63fdc8f786d503a2407a744ce2f19ea4c6c7d291ff083a1e749038c991d12003274ecc5f219238bc7d98e9d219238bc7d98ca51a2e284460d8cf51a0e3d9c75e800d22c6481c9848ef70352171c88086a518ea472c87c8cd31f7245d463092789d3b4c2c9af515d9e5a403c7c386a522c63bda864cfb3194a345c6308eff1da64a14864915d179e3a749418fb326be4a148ae86a5204e2f3c85a8ca51a2e36c495f8db32492407c666856d24ca403c71b8ea318394afe942915d0d4a409c6d88fb326be3c8c95f8ca51a2e4f246bd90c30be6283c6d589050f9638b48c190ff238a07ac84591891c8a30a488050c9a04a477c77b86a51fb63e1c78490c91df63bfc74e9283216a3e1c7968e3718be3c247d98ca51a2e492497c8ee5261e3b5480f925d21e61ddc8cf50f39f66329468b8e9d2506317c71b930f1daa407c87983f9057e492461f8f7b1d3639b4482906324164cf27bdcfb3194a345c9248c5f1c6e4c3c76a901f1ef63bcc2748f671022204c8f58cf31d36316c68a8f7d1b222fac9489304a19333345b78c00a1e7492461f90f320aa4c948ba81b921924aa43759210a41717cc50791829dab15b47514e9d9f66329468b8a112725457677f8efb257e42d47d98ca51a2e3b4c9428f871e123cb48ae937726be4a0c54a8e37183a3d9c4088d731d3a3ecc6528d170ada407c61a926519993a768138fdb1b66492480f8ccd1d2e3a7289ad07b03662f8c82c8c13226945767c38fb3194a345c94293c922ba3c8c81390c31af545767c38f0922ba3bfc7698fdb25f23b947c38fb3194a345c61f8df325063b547d98ca51a2e30fc1a593732416407a76aced51dfe3bec6f992831f66441c7d890b51e5a38a47698fdb194a345c9e492bf1be239fc2348e9b22ea3a547b58a95120a3ffc3dd8cf9221228747a84df19df63bfc7698fdb1be242d47968f091f66329468b8c3f250a418c82a8e7d24d63a8c9628c5d27aa39d42b6837108363cec78c8f3c9dab407c8ee907522ea316c76a515da4ca3332861cefb216a3cb462f8cf31e124afc7d9935f14fe283c2f99377250638dc5e590c310263d9c6648811239639146868d7322ba1ddc33a8cd71c1d4dde6f992651999482e77d8eff216a3e1c7968e37069604b47848fb3194a345c61f920b25f241546f38ee51cfa467c98783711d4537ce7d98ca51a2e284493c8df322e93cfe62f8e370ada3cfa851c47b20754ae653f8e9aa16b3bfc7d98ca51a2e3b4c942854d216a409c95c8efb21464a0c94290b51e7640947d98ca51a2e15348148f3d26be396c81386a51fbe38b495f904317623c7c9bb9039203d4ae695c8fdaa16b3ecc6528d1718c23ecc6528d170a9a30fc85a8fb3194a345c2a693171f664d7c9778dd921464a0c6d88ca51a2e153461f8a47203e15b495581cd245142d682a82c5245135ce7d9935f1fd6422431f8e4519914aae5b792ab00da35cc00391b1216a4b0c88252ef9f66329468b854d2785428e7d98ca52146345a67cd2bf1f223bcc679926b1c5e413a935ceff0d4a4c3c7728fb3194a345c7698fdb25f204549af8c1d25054d1e7c88ef3268d458e7d98ca51a2e284463292791be645d49328ccc9be73ecc6528d17142237cc6fa93b50faa458a9fed21d1f4a4512837d2ab06c93f9e77f8ed30d4a3f6c7c38ee51f263c249e9922b95b23642652cca525063ecc9af922b1fce41bc9fe8f091b5e4bdc93593fd1e123e1c3528ef7250a409c5b7922b1f664d7c2758ca525064c7c7798cf906ca361c97790d499f331a49158fb326be13ac67c931f10263bcc811901906ca434c86a8d431cda13d49828ff721de2f8c64c526ba61e36ac981925124d636048f352ef9666407a6c0d2f71bd24c3c6d68dab172e0f9c21992a51b02372c48190aea7fb3bfc7d9935f20de29fc7f3922b09d632949418cf91da64a145fa8bf923ca467c93290e924a2437c9fe92ef1b5e44745e78fdb204e48ec1b28ef31dd21e747b08be3187a4ba432b90b70c424b929feceff24ca4944837922b1f664d7c6529283263e3b4c77b8c1527fa3f6c7538cc8a23b499466690e7223a45d26d7d31f1d4e38bc6648daf26154ff677f8ef7250a4094837922b1f664d7c2758ca519f24c7c7698d4b23964ff48698fdb06ca3bcc6bc506f9df641bc7f38ca525063cb48078f870d4a3bdc9138efb20de3cb47c386a5250a409c791900f1fce48ac7d9935f09d63294941931f166643541b286671f222dbc8cf8e5d27ae37bc66690471f0e1a9477b91e9223a4bdc98492411c4e395c9728fad1b59411e66491cb233a3cf46e0832b1fc1489e80f8b6f233e397496d8ccca0df32948a592829fcf3bec65292831fce3bdc3528f2117e63e1c78491e521d241bc77f8fe71dee1a947c38f09244e48ac823901f1f664d7c2758ca5250633e498f8ed321ca3bcc1b290d321aa350c27a8cc91d4e3f6c91185231b063024936506f9e5a485486f4fe7a456411c80f8fb326be13ac6528cf91fce31a49159047203e32949418d87244e3ecc9af84eb19f24c7c87288131de636bc1b2930521aa) (q (ReplayFast.packedGroup 6 0x317c81386a51f0e3c246d78ed31fb63934652931f23ee33fc9ec83651de64c3c77293d316de4f5c7808fe726463dfc8a250078c42364262fcc5f1c9a32947d98cf3200e3e9490e9375250649c49b38d171a8a4f641b2866727ae3c04756935f14fe464c89c8cbb27523bfc6798ca51f66401c9ba93671a2e393462f935f14fe3ba43ce8fa524e24f641b28f0127ae4c3c6d792511d2e3c249fe9117257636447c98621179e3eb47724e97a5ee4c0c6d5537598be3ecc60e935ea6cf33cc62f90071f4a4c3c6d7928326ce317c803930f1b5e4a0c9ba8cf31f4a3a5c99f8ccd25ee2f3c7848bf323ca4ff48748c611b32284461f8ca51e9649e48ba93b51bea1f5495d923d215a475c8304d99a0f61e749788a7f1dd14d9e9288c011e124bdc08a8daaa00f32947268a431b5e3ecc4098f671de604a43458365200e345c9b38d991ace4d9c7d98ef306ca401c68b8cf31c9a36bc79f88131b5e49fc9c9859f199d3cfe64c8f3f23d62ff45fb8fb31de60d948038d171026317c7268daf0b3e2d3481190191802478c7dc8f091b2a2f3c35793d3262636b408a8e291daa4a0a79fcf3f18de4e4c97b4c6f994a3c246378c009b3349446668c611f623664941927127be284493c91751d2a4ed450e8e77219e2dbc4999023203242ca6cccc5f1c9a38dc76a533fa506284499f53939f663bcc1b290071a2e33cc7268f3f250628446309392a6cf3ecc7798365200e345c75e801510263ab46798ca51c9a290c6d78cb126ce1e7437a903b1a16408c80c8f3f015a44e49418cbb27be4ea694593a91e7a0c446cc53df9dfe4a0c5088c3f24a23334630933f24f2500c8ba8d7b0faa20b482a4e4d9b5e32949428fb3203e33cc72693df1e46409c64f92f71e12419c9288ccd1f624ae465892f30f3a15fc1fc8ef31d7a0d9400a90072076345c0568625187e31846bd874b21214ae65b78eff1b5e327c97b8f0923ca43a45e78bf31e424a149ef90271c9a33cc80f907b257230f46d78c9f25ee3c2483392511f62333494293df204e3c8c726901f1f660afc98783f91de60d948038d170f92318484852b99dca43bc9fe83f9187a36bc64f92f71e12419c9288fb1199a4a149ef90271e46393480f8fb31de60d948038d170f92318495c9090a1df47948748a5d21be378661e92e9172e37846c84ed794ba1f2492ecffb21bd424661a932520c630ac508882d1d2a4a0c74d8d7b0c7e482a64fd28527be409c726901f194a3ecc61d922324b2327c7848dad261e204c1fc8ef31d7a3ed41b280152122401c92e8d1716de408c80c91e31dae4064811925d1c520afc6798bf721de3d6c5a68f59189e31443e485a320b53d667ac8c989daf33346da8f5b1dae2d348c28c990f92168c90881b902423ff28c2ce29057e33cc7accea91a1614746659138993f407c911928527be409c6528fb3193e3bcc1b29091200e345c8338ccd1b6a2dbc6c84c9fa50a4f7c8138e4d19e6407c9fe8fa524ba300493b9250a00f329498f8c90a1233a1c6488db2a7bf3bfc80f8daf194a3b4c7d986a51fb63e1c91192591e123b9471493df250642449288ccd24ee2dbc6c88db51a2e35148034db5987636d414b8dd324224a4464f50918d4a3e1c7849066a7bf3bfc80f8daf1da63f6c29193de9c9b3bfc6d78ed3250a3ecc73e91f718be385c68b902725061a947ed933f1f0e49447849066a5e733cc7d9879d1dd229fc9af4ccfa046333a833cb6f1801337680c880319b937366fd8dcca26b2fe48f290e922694bb681192ec9b5f36bc70b8e2f19f638447d990671836341c7d988131ece003484690b92286472c72292f325d9419e60e935ea5db4b84976913a9c2f3ecc54a935e9b5f2dbc7d98daf1a2e385c8e58c751a963ecc9af92831bee38bc67d8c1b1a0e38445088c6120ce317c6bc8f3110263d9c97090192272408c4b992ed1c9a395c8488f3d24f23a547ac8c51189e4ea45a68aa51a6a407c73a89eb20ed424677f8a111e46359c3528ccd1dca45d46f18b130dbe42426d7cfb326be47dc6d75067a50631845088e1718ea4a1481386a51f0e3c246008ccd24f245d270bce1719923ecc9af8e2f19f6306c6838e1114fe4c242db81d9001a200c8dd92ed1b122dbc89c4e179dfe33247d9935f250637dc7178c1b250a385c53f93090b6e0764753880317620fa473e91f71a56317c833902b1a2e46147d18f3b204e3c743528ee51bc63b8490c8e63194a187444f855b048a3ee48d791e91cea474a770d01f13d6424444c8f29124a35ec3a5882d1dc132969428fb3194a345c8ae9027204a1a946328f871e124ddc77d90c9216a4a148ae90270d4a3e1c7968e2f1c223c247d98ca51a2e409460d8cf524ca4d7c9288a7f152a3ec48fe8f3119f23a9c74a8813000e450c8ee8d73259a4bcc80f8aa5104e383a9bbd377250545768648c1b19ea3ecc8ae92831b6238cc74e8e11268e3cc4003935f1ae635e475387770cea204c8a192cd25e6383a74ecefb16de3a749288fb1216a3cb47c386a51dee43248ae92831b62306c7d98ca51a2e315c97890bf1df63a7466690b51e5a3e1c3528ef71e4645749418db12192306c7d98ca51a2e39147248e8d260a3cf485c93a1176230d478f8fe5203d42fe7528e8d1d2a31d48e591dd203e15b485f88110c0a074455291b7237a3ce476c919d1c0a) (ReplayFast.packedGroup 6 0x35149388353242a320474a8b2520de35c27f0cefb22224a0c8fb8f2d201e3e1c3528f231e7a3f8460a92f69fc33ecc8838dd9125a227c95e8dc11fc1376677d8ca51a8a4444938928323ee37646f48de31bda37bc796900f228a4bdc6d68d031ede3b3477686cd113e39ca8dbd2f723e3410c6d64f13a2224a0c5c18f12a3eb44449418df724e247dc784900f1bda0d4c8fa90ad1b5a148c82192f6a2233bec88891f125ee47dc79691b7203e3ecc5e7931f2072345a5e7ceff1df647dc88891f125ee3cb45e78bf31e423c249428ed31fb6409c8cf8efb222247c497b91f71e5a46dc80f8fb318363bfc7d9935f250a444476991f11fb6409c6d88bcf194a4acc5128f1f1c5a35ca60dd0391a2d467e8f290e90eee467c9c790dea3e33bec6528fb323e2345c6a28c1b1c6637147e191f7250a3a9481386a526be33247229269245947c677d91f7250a3a9481386a51f0e3cb48db9039203d3a9660d8e331d4a200c67a920711ca147472f8fb30cce32948f88d171cae42e430288791e721eac3bb8e751b6246dc80f8cc918c231d4722908b1d0634cc6278ccd186a45d42348c2b0cb644aa699cfb326be46dc80f91f71a6639746668c3522ea41dc82e8e79020623647368f29218e3e22752cefb1e7219d43bb8db1183646dc80f91f71f664d7c7528ddb1c8a09e498e8cc91a2e42e40ec800d17624df48158f1f2046406462f930523ee3972982d305255224c479e8f230d4a2fa42a68fde9d4b32946d88fb326be3ce433a87771cea306c8db901f23ee3a946648c75239634348108e7724a63ecc6528db126be306c9348e331a0e3ce43bb86751d4a33248108e0f248633a48e58f4b1d7644cc3d591b702d64acc2758fcd06ca093477693431e3e3acc8c78eb722fe423428e908b206a34cc84390c722e63b0a929cd17187e31845b78e5d2032333461a917508d241542a68c5d201e2fa478c9252a183283c860531d98363ce46528d4502d64c741b28f911dda3ecc72290b922013ce67d98ca51b62306c7198d730c0a4d7c4088f39222e4ffc1a88cc5180249447d890231faa40640038f91178e3bb47f98d07236e407c67a92b32172481c68b8cc91d2a147463091cb1c8a30ac9768e6d0f9233a481d907a998b3ecc6528db1183638cc6b9935f1022001c7c88eed23ee3c2480792b32086345c6628daca22f36c460d8e331ae6001c7c891f7222e3c248078fa7208636b288bcca51b62306c7198d730c0a001c7c888111dda3ecc88b8d010d560e6c06991f12032300495e8d1724a233347d88efb236e407c61a8c61183647dc6528c3f208642e49168cc91d2a1a948e58d0d08d23c8c73b872d20aa3cf462e810d1e31445e6528db1183638cc6b986051f664d7c0038f9110223bb48db901f20ce49447d88cf5256642e49038d1719923a540d48c611c8a408461587c9222d46de77d8fb3236e3bec88891f71f1e3cb497b8c1b1b3e38cc9428f870d4a409c6d88d7310223bb46528d0323e146de68b911123ee3e3c79692f71c66306c6cf92851f0e1a948138db11ae607444088f39236e471c652935f1e46403c44f8aa51cae24b487b91171c0a4ffc5078d7b015e3fec9554f8f9dfe3bec6cf911123ee3b4c9428fb31f1e4a146ef8e331836367c6528fb31b6235cc408935f1c0249947848c391f4e07346d69229120a15346d2526596de49949fd8deb154a45126efd0270d4a3bfc6cf8ca51f663c845f98f871e12479493290e924a2437c9fd8ddf1dca4bc44828f051a2e31142a681cd24513e3e7ed92f7179e409c7848f2117e636c48f2926521d2494486f8f8f1c5a35cc4088eed27124bc46d88d9f194a3c14697923aa713345c8f6854d039a48a2716cefb23ee38b491653fba4a238cc6cf8ca51f664fec9788d171a8a340c6e289492712442c7464da59e0a345a6cfcefb23ee4a1473a837112da15b46cf8da51df23cec8138f1d0d4a3ca47c38f091e5a4794874919f21be37ac6e08801215d3b366a28d0312923b32888cefb23ee4a148888e810ada369477c90270d4a3e1c7848f2d23ca43a49f190de9d0344447d98e811a2e37146528d45263e4d7c782920f1a5e3bb46b84d9f904e15b46cf5111a222407c8fb900f1bca310475880b525a944465b7901f244730049289277199a30ec9118d91052e4442740d1f71d023a2c2a6900f17b6407c9118db316de30046c88db519992f6e74591f70a9a403c5ed924924ca33325edcefb17b64a148fb8e8b0a9a3cb47c386a5204e15b46308fb326be3c8c8078e7d1cc247b46d589050f9634540f5920b1af620b483180af16de3dfc8a293999f2648ac9894e8ba3ee3a2c807939924ca33329ccd1f7273211a48ba8c7523294e6677d8e6123ee47b49248c6120a93f9e28b8fe6985f06e46174e8b9df639848fb91ed1bca407474582c5271630bc9cc51f796de47da62fcfb318524d7a8fbceff1f6647dc68b928518be409c3528f871e1236bc7698fdb180249447268e17267d393677f928518be409c3528daf1da63f6c7d991f71a2e3e1c7848c01199a492497c8ee51c5249447268ca51f4a204c1fc8f671de640647da917b267e0afc7c78ea3201a0dc44b69103245e1eec8d34fa59dfe4a1462f90270d4a36bc7698fdb1f6647dc68b8f871e123004666924925f24c3c7724fe7892636428fbceff250a)))) (q (q (ReplayFast.packedGroup 6 0x312c1de906121ea320c9d78e9523b216dc8848a1d105a3e227aecc99187e48840e891d8a10f4c2472b8e95210e0b740e8914523b24ebc56f8f5d0b82323484051479ab635649764df9989637e277ed1691dfa451c8ec51e599ea40640d491e510063f2c8ec514798ea12849c15107a54e476468e91069fe34f5c8f28ff122052f4678e91df17a232d479d51e5a80a438c8f292e70cd205348a38ed720f5426e78e8cd516de33d47178cdd1e461a947c38f091fb235d48b48d071e6a3a9c98593831d2a204c7b38ef31d7a00341b2920724963d04630908703a247648ee91df262a171c84d53c19e3a1e748ef93150a3a4f02843cf1d1e461a947858e611932312c64187c9036647648ef8aa5257933566a68d512705498e86f83e719aa498a921cf1d1dfe3c8c3528ee69c0f3c7487194051faa3c8c3528f0b193239848a58aa5254e25ec7fd90de99df3ecc62b800d10064e6c8e18cef17ba4bb47a08e49190e40b28cdce11001a466c40150c5a6623b9a5ecd05717b2395c8624ee39c22392433a9089102218148cdcf6725da30748cd4ca39f6639d40868ca29b2b3c74871940519ea38cc8ef8fd51e461a9466e8f0b1932365467a8e331e62384466e8d07268e001c7718e11001a200c7b38e07278a307490e91c31fd6391c33a926724853b8e85c9207083a4c6c4098f6723e604a47718e2321121ddc2b690869b2b3cec7ee90dea73700349cd8802a28b3c7479186a51b2a451265accb11c2238cc67a879d23fe3eec65a8ee29797384420e85c7220a2f2a709ce11001a200c7098f67278a30748e14ca3a1123924816510590263af49e2913d1a924412709cd471c25382e7248e0b1946490c3024f4d93da38447198d07243a1ddc5a688131ece3d347a789731c122a949708cad112e30dc69c8d491d3235246a38d39169a080c6858cc10a7a45048a181bd1a6234dc90e83f91e0e36242db90829d33204c90e81bd13da149c19992a71e6a3a646ba8df51b0e2e0c7ba8e772241452e78e8f230d4a4af46cacf871e112f767d88d5117ba3a526bbcfb31cea1ddc33a8d771b2947de31f9142a22315345ff50279c92328a7f5d0891fd6391472391430c7e470a9bcd00526f135de6bb902ca33734e48e152bd9e3a3ecc79186a51e16466c95e50e39e3a438aa02d4051e3b3c747d9c46f250b3bec9428fb3204e1a947c39111250647dc8a58f2c9f67444494191f71f664d7c68b8b6f24e23004605900ea4e349c45b7911125063ecc9af8d17142247dc66692b326023294622900f17f2479496d90e901a641ea96dcb6f1faa49c488892831f664d7c68b8a11199a4acc9808bf920f60b748a292db03a2407a652cefb194a3ecc9af8d1722224a0c9388a11256631948fb91ed20c22eac90c4c459f664d7c68b927118ca44449418a11194a31146389060a4e32dbc88892831f664d7c68b8a1123ee30fc9388c01201e37b49c552719df63ecc9af8d17187e2dbc8889283142249c48fb9251199a4cfc959909317ea2fe48f28c1121d2301481190df1006407479692f7208648646308dad24f241846f18d1322ea475c9da4c119df63ecc9af8d1721262fe45fa8ccd25664444928933f1f6230fc5b79283142247dc7ea90df203a3cb497b8c11194a3ecc9af8d17199a354c888928314221f2463093249aa7407c5219093256649447d88c3f16de44449418a1123ee33d44968d5317d21a947918dc72432318493c905520c245d474a834b105a4ed42db926f1af639dc5f08a1d23ae31cc7188eca98e7474c6f791449823371c6fb921918c241ec93c905520c20b748ba8e95069645149da926f1bde30448eb90aca03b37b40e6901ca12733349598c3f22224a0c50891f7201e37b480e82c518c24152959d11125061f5436f9174a6bf32947a58fb326be32949598667212631cc5b7902298e73ecc9af8ca525663bb48fb8c73201e39cc97e8efb23ee31cc8078f2d2606488c77d91f718e63cb47c386a51e4632946a2816b1caa36a47d9935f2566199c8998ebb144a3d2465890c106223cf488892831bde0cac6e08e5720fd488e8a282dd25ee1bd4911901ea6073bec9288fb1199a3ecc9af8ca525660d947c891f718e63cb47c386a51e46403c72a8d45222249c4941930325ee410c6d68de31c0a38c45528fc3203e332474a8f131c562c4c7a18f3c9c0b3bec8fb8c731e5a3ecc9af8ca525660d947c8911124e2403c98192f7208636b48f290e917f241ec5128f4923163e1c3528f2317ea36a472a816b2506451470290ef2132407c1888dd8a1273ecc9af8ca52566199c5b79018a18343048494dd99bb20cac79e4c73a2224a0c1a98ded27854c0e8f290e917f244449418c0120f649449818c729b533bec73a8e55194a05ac888928323ee36a477d8fb326be39d472a911124e24a0c8fb8ca5256613ac1b2824d1f2247d48339111250637dc7d9935f1bda0d4c61c8e6b215a41cc6408e5917063a0c8ba9183199a0d4460050679e5a419c9288ccd253237a46f191b6a5333c4c7c386a51e463c7473a91f522224a0c6fb9271215a41c462c9299222249c494190e7162646da94cd175224224c406b8f3d145e1b0494c8f2925ee22648f84da9a03e24cc22f8dd9199a36a479e8f230d4a3e1c8a58f2c9bb33ecc8838dd91fc23ecc8838fb122224a0c6fb935f194a) (q (ReplayFast.packedGroup 6 0x19a43e58eb5001a200c5d89383237640ac66591391956362468d84eb0be635247a08f8926d6477a68dc803227232a465383e91c4e33d46838d1b227a3f4470a909c9d27410c749800d10063bb49255229a1362dbc7ea8f230d4a48a47438bff1f0e44443d38ef51e1231848838df920f637ac16e9144a453426c5b7922905ba2f4e7ea9145271e437a914cb6f213648a45e9909b1faa3c8c3528b6f1c6633d466e8f0b193248a49978c5b18ba3c7c6218d771f4d3c7e7198cf519ba39848ef8fb30eee3e9a5e9c75b1e75310e79186a518862f8c7c38f0926ca437c5e98f1f1ada3fba78fd007216d3e9e79186a519ea3e9c914854d18ae39f46e48f1f20861f2c4f1800d1dda470c69c8bdd272d48a69148deb05ba45126f5cdeb278548a67ea8f230d4a38cc67a8cdd1e1632646219229039a437a78fccf51c663b9c7729207001a200c5d891bb20563c7c6658feb227232a47cb5217987e3ea278ecf1d242d4fe678e93f9259541ee871907a9dff3bfc78e8ff8a5073bfc7c2928304324d427efcfdf1df5344678e8d109b93372477f4cb3a50a32ca98acf1d26294a5678e9294a8073c74a018efe9f673ecca044d679e3a359a816cfb32059363ea0290e31b1d477e78e91de9d1f438c7474f239e3a3c8a945cf1d25153e267d98f889e773c7479d50dfa80a438c86f4ee59dca3bfa773cee71dfd3cb678e8efb1e461a947c38f2ca1373bec78e8b6f1faa3c8c352909b1cfa3adc77d8f1d213639f467a8b6f1faa3c8c3528e3317d23a1c5ff8f870e6e1e9c77a86bd1e123cb47f88137220e3cec85e879d196a47fc8ef881323ba429c8029142a17b3c7479186a51e16326485e91df246a429c9bc4be99e3a38cc73e8cf51a0e3f5479186a519ba2fa47088c5718b631746ca8d4119ea38cc6838cb11c2642e45e592069a83350478e8fb323be33d47198f3119ba341c3ce8ee3268e47fc816800710263d9c00690b905ba07448a292671b824b349ad856919463d526a0cf3b026e3504921800d249a33ba6a0cd411e223ef40e891d89b2b3c7462e8c571cfa33d47198f311faa3c8c3528cdd1e1632646ca90bd1b2e3c747d990e3280a33d47198f311e461a9466e8d071e9a3b8c8a2902d1b82437c8c58f871e11365e79d8d971c8a381c7c38f089c0f3c7487194051f663f5479186a51c6633747858c9912f638446838e571c0e437c8248bd5047e41a482086271c1640b26cbcd971a3a3c4460e8ea71f7a204c7b391d9201a450a6cbd2a71b2e4db275bd1691aea3e1c66a8f091e5a38bc75b8e8717fe3bf48f28f0b1e6a316409b8a7f26163cec1fc8c1f1c923f6260fcc1f1932498c7d98e871d5202b47c4874b187e418a75bcf1d1c5e2dbc79186a51f0e3c2466a8fd91aea45a473e8cf519ba316479a8a7f26163a9c40983f91ece3bcc9c18e951d6e25cc0068365240e492c7a081371e7644cc0e893c123ba4762899cf1d1f66395c8998f230d4a3c2c67a8c991a7a3c7479186a51e1632646258e571c5e38447308d071a924b8497691391c4632dc8658aa5169a42848ec8e75275e1f248408c8d20c5432e78e8f230d4a3c2c64c8c4b228a44d495e4d3da3be34f4472851d1d9247747c491d916ee283c8654c1f98961f248314e499f6611a44168e951f12358c9055263a3be30fc9b952439e3a438ca028f3b19ea481c16e8e572486498c8a24d4183a24a9a722ce111c6633d466e8d071a3a30747538813228639146a492ec99df315c006880319de3bb48e18d411a76434a9b6cf4117ba476a8c5cf1d1dfe3c8c3528ee526621cbc80350bd9e3a3c8c3528e61026e3cec7a6914b1f0e3c2485e4d979b2e0d94779918b26d9426e77d8f1d16de3f5479186a521363a1c5ff8f871e123cb47088e2f1c923c747ea8f230d4a1cdc3d38ef50d7a3fc47859107183e32645e889ed22fa3cea5e8c7a71dea1cdc35e91071d0e2f4461f90749c9345a46ba8cd518c23cd453f91e51e163bf46fc8c991c923c745ff8f230d4a3e1c784916923ca33d46838813255e3c7477f83f91e0e204c77e8bff1e461a947c38f0922d2479467a8d4b1aca35a47c28d891cae0b746fd9139228a4a4465c8d911f5a4b42957d147270539266bc8f3b187e488284dcefb1e3a33d45b78f230d4a426c78e90e3280a33d46838fd51e461a947198cdd17d2384472489ed152a086c79d8cef240e395c92192af05ba07448a29263254d4abe78e90e3280a3f5479186a51e1632649578f1d21c650147ea8f230d4a3c2c64c8e0703c20af486f904917aa415a957d1df1fba437a724cfb31e3a438ca028eff18ae38447ea8f230d4a33d47198cdd1a0e3cc47248f1d19ea38cc7988d07255e3ecc62b8cf51c6633747308d071e9a3b8c8169029229638cc67a8ebf0f3a14749bf91fea55f3cec9578cb11c2642e45e59206a55f3c747d990e3280a38447ea8f230d4a38cc66e8f0b1a0e32649579029230e078415e902d1ba6375486f8e0b17b24512957cf1d1f66438ca028fd51e461a947198cdd1e1632647088e611a0e452c61e8e0b205a26c495790df1862195c72b90b69c93477c814902d1c92382c77191451e76461c86f8dd52336481c72b90c4a13745a46ba8fd91f0e3c247968e2f19ba3c2c66a909b185a3d046308f35037a34ac6948f3b210e31848b48f911eba3ecc6308fd922d2) (ReplayFast.packedGroup 6 0x4d6490992111b2204b40908be1213e4a0463f93b29fdb477c6588e8725f230ec6798e111e461a947c38ee51e120afc9cc91451fda204c1fc8fb51e0e395c9088e5f199644e46548d891f2e35948a18e3d1ab62f2297fd09b1e462dbc99a8f2d1fb64bfc8b48d751e46426c99a8fdb21a62f749d38e7d13da2a5410d8f3b23b63ec46248c6510f641846418d5ea74f3c8c35290d31f0e3c2467e8e5121364cd47ed93a71e461a945ee8fb11c6e308440983f91ece3ed44088c291ece204440990191e461a947c38f091c8e42249e98eff1b4245141b88d1923b14f4e61d93d320b23b9480d8e949853450472b8c3b27a641647728c291d29308679186a51f0e3c246108caf1dfe45129d3d3a7228a30847b388110dea409c8168e571e461a947c38f0921364cd47ed8d9d26763ef46c891d924ee4d626bacd7519aa3f6473e8c2d25364b9a7eccf230d4a3e1c7848fd91aea3cb467e8e511b4e3d046a3881307f23ed47838c3b274e451471a8f7f220e395c92c92091dca397c09082bf19963a5489c82eb1b11351e7968c21274e45128b4d2ff1e46426c5b793351fb63cb48b48bdd1aea351c54a821b27a2204c72b8caf23b5351e79186a51a8e3b9472b93d2a2d34bfc791909b16de4cd47ed8f2d0d4a45a479193351fb63cb47868f09251a4a749d54f0d9e5a3c3473e8a9504363cd47a08e57185d3c368ef8f2d19fa3c8c3528f0d1e461a94796930f1c6e477c67e8ebf0f3a189428e91ff1f760fe472b8cb719723ed49e98d8b1dc94c3e79d91df196233f4728930f1dfe45146108f671022409c643902ca61f3cb471b8e111e461a949e98ee51a8e4c3c69f8d391a9a35445fb8813227a45f49ad93592626406470f8cc31b213c367a08f0d06ca3bcc61093cb228a3bfc9e953cba61e4f2c6cd51699f0e33547849169185a3d0472b8c62a2d33c8c3528f871e1245a48ef8cfd21364cd47ed8dd327a6318c7728f41261e3b3c7864da79e461a947c38f091aea31246d391451cae1bd49049107275e4dcc6478dcd2501369e6248de72456369c9fc921299b748ac66d9331044636fa915c9dd245536fe6df8d90a74f3bfc9d34d5f84323552869cf2321364cd47ed90d31cfa27b454a821b1e763cd47a0887b17ee31246af50d3a1a63c2479186a51f0d434e67e8e511e46426c99a8fdb2542434c77f91451842204c80c8da10dea441a869d0d31e461a949e98ee5261e3d9c4088ec718763e4c66d8d91025a2f949ea4ec7a28a409c816933b1b2227cc76393590dea49248ec50d39e82367679186a521364cd47ed93d31dca4c3c77983651b3a34ec69c90d29b3b3c8c352909b266a3f6c9e98ee51e9636749878f6710220fe47da881318ae3dfc8139141206e30a48a14d9da28a4e9e6008c3b1bce3e4c9898da71b224e9c7758d9d22c21b0a657cfb118763c8c35293d320b23b9474a82bf195e3fb410c93132289374e77f91451842204c80c8da10dea4762631cc3b20b24a0410c8c6324264d646e98d91181a4482617cbf7187641649088c2f20093bfe7c9922aa5ff3c8c84d8b6f266a3f6c79686a519324bfc6ba8f8719aa3c2477f8c2d1e823f9c63a4eff9e461a9497f8f871aea426c5b78f2d1d923f5479186a51f0e3c247ec8d7521364cd47ed8c99188e477c6798eff261e204c779901906ca4c8c63a8f411a8a434c9ec82eb1ebe482263acc4720b24a0463a82191f0a4d645f08d909f0b3e149418c632426484409693b2a0b304844c19210a5ff2dbc97f8f2c9827311c15e8c13057a311c82c4c139826364264ccfd51e461a9464c8f0b1b0a3fa282cc49320b14bfe7ea8f2321361a9497f8e9b13da3cec7ee8f871e113a6e7ea8f23266a3f6c3528e9b17ba3e1c784907b1dfe3f7499b8f3b1cda06cc53e81251f124bac8ed8fbd0b8624148ec856d1a2a482c0f54e9b9e461a947c38ec8a5ff3f54791909b266a3f6c61d86a518ae4bfc73e89ed152a086c79d8e9b17ba3e1c87e91db1e124f5c83d9323077a3fec86f4e9b9e6a3d049468c6117ee3c2474d9060a5ff3f5479186a525fe2f747c38d471e123bfa97fccf31faa3c8c99a8fdb27563c2483d8eff25fe477c7ea8f23266a3f6c61d907b1dfe351c98788131de640641b2932319223d046308bf726b23644606909ea5ff351c9878f3b1a7634e44098ef320320d9499190d321be30747a04f159faa3c8c3528be325fe3c52764cfd51e464cd47ed8f0920f63bfc7ee8f3b261e204c779901906ca4c8c7648f8920a22f8c63281b3264141467a0870700ea435299bcbe318764cdc6c8849320a2437a7eed07b1fba437a60ec3bd1ff54eae8ef928d1a8e3cd49d58c1d220e204c7b3916f201a47da6a3ccf323be38dc708930f10260fe47b38fb51022351c8a08905185245926a3d0191c8e351c80d92ed1c7a450a74dc3bd20f53bfe79193351fb61a9483d8ee51dfe37746c84bf793062fda8b2d1652285346668c8e9aa5cf3d0479d8c6510f63124641906127f308649404bf78432401284dd09b25162fdc9fc8b6f25cd426e7ea8f230d4a2dbc84d92291f0e3c2472d8e8717fe444477e8deb228a31846fc82dd20f5396e9148cd51aea426c5b78f351cb639f42a68f411e461a945e986691d26372272dd22919aa35d479a8cf516de3c8c352909b1cb630e46d18deb1fbe3b9c8a290431c4e))) (q (q (ReplayFast.packedGroup 6 0x405c71780d31f6538be5b78f2d202e4bfc7179023102633cc8d88d791c0634b28d8ccbf19824bfc6798e2f2046204c8d88f01206649cc71d93b92406380e97f9023161a034c3b98e02a02f4bfc94a90169c7732fc97f8e3b1c5e384415f923119a2334c87d90f91a72349c87e5273a5fe408c4098b0d0db64ee493980d30ee6380a65eccbd25fd301660292fe997f32fc97f4e3b9c764bfa660ccc125ff4bfca018ded06a64f0aa01d2ff280630ec6aa80250376401479a81151e823cb46168fd50a46441c45e8e8716de33f453f84eb21aa4d4c1b28ef31dd21e747288f3a987730eca014fd59e5a4bfca018fd524564a2c7438523004a06ec6aa9107200a3cd46168b6f193239842758c4719fe3c8c3528949246e4d4c9bd914521be3e1c7728f0919b53986a0192ff1e5a48ac9458e871aaa06ec0129005185a2dbc7308f230d4a477c7c38ec8a457500c97f928b022a35547a0528ba516500a728cf230d4a3e1c7728f091ca24bfc7ea922b093e437c1f390129aab00940dd8d549ca345147288f7e987730ec97f8de91cae484a9dbd3b71b223f9c5f08f8aa46f25246a288131de60d9491b93d921b234a48a0528b98764bfc6f48e572425500e796940325163d2c78a92ff1b763cec7178cfb1a0e38447428ec5029a31a4922936d1a3a35e46b08812a517477c9458b6f26ae3a1c97f8df723b24bfc62b8a1118c230fc82a882d1f123aa479d901105ba45128ecd1d9180230f42bf879d1e461a94717814d1e1632c467d8d071c224bfc6fb8c571bde024c85690711cfa3a0c8ff881307f23af49e28fb5002a4a3c81d918514fe0ca477291831132152c6594c3d85ba4512600cf3b122e1cd48568def05ba45129abd28b16de32647438fd51e461a947c38f0926ae3c8c3528f871e124a2c5b791df1c5e33ec6838e1118ae4bfc7428c0125162dbc64c8c3d1d0e4bfc5088c6120aa37e421d8fb0980330043348b4d22f2351487288131ece3bcc8034c019faa326461e8c0121bd4d5e79d93571bc647626b0cd61228e4ad29b6c79d1c5e33ec9b68d210c5e13d47378f3523fe34ec9f04c699d0e36ec79d8c691422486461f9279242e41548308fb1134a4e547484f4b9e2a3a1c97f8dbb1e7638bc67d8d071c22315c7428fd51e964c6497f8fd51e461a945088f8726023c247b05319a3b24c6467d8d071c22324c64a8d0f10260fe48f993c5227645042578cd917994c6664c8a7d2632438ca028a5d24b94c668a291792632065c04a88131de6440c8f993c49e2b2dbc78a82dd228a4bfc6dd8f3b2086474c6dd8f3b19f64d1c274879d1d0a284490c8c3f26d63ea47318f8908f64a9c0de8a0f207d4a9e0e892a6a3a707448e98eeb25fe3f5479186a51f0e3b947848d910bf223ec8d08dcb254a437a90bce851422485a98ccb4d21ca34b49b64f159faa3c8c3528f1516de326461e8f871e124bfc6dd8f3b20863b9498c8f230d4a2dbc64c8c3d1f0e3c247178cfb19ba4bfc6dd8f3b226a481c8a25319a632437c61e8de0a633451472b8aa523a629f498c902f1b22243c62693d49d5302b46588e2f19f6341c708879d1d52428c53f8bb91d82080a8bccb4d0cd249147178cfb1a0e384462b936d14fe06f46bc881307f23d9c77991791e0e25cc1b692e119ca356c82f8d651ac635a490593b0a3b349148ec91071a423ef27d8d2a7220e29fc0de8d791f6239241fc528b9c5e33ec5b78cdd25fe37dc62b928b262a0b748a28def19ea3cec24f9221122e42b464081d123a62e0c8028d551e823a9c79a528b9faa3c8c3528f871e1238bc67d8b6f19ba4a2c8ef8c99229636e479d8de3183a3a9c55292a6983b36e479d8c1d1faa3c8c3528f871e122dbc7de8aa523b24e4486f4d559aaa3ec28e9d2a723b23a9c7de52219d0a28446308c3f24f248848e9917503a2476267ad1df1c5e33ec6838e110f3a15fc67a8d7927724e6c7bb4de3a722437a60ecfd521be395c60e4db99c5e33ec5b78cdd25fe3c8c35290431dca481c6dc8de323be38bc7b38ef3001a0d949848c91154a3ef47a091d91f622f7474a910115162c4c7688f43205936e66bc90e526d9481e5a68e2f19f6341c7088c571422318493c8df9240e00344018bb11ece36e46bc939b254e329c4998cc6a40f38bc9848aa51d2a3ec48834df993d637e267accb11a0e33d44098f671de63af49e2800d002a481c984903b22062a0c9ae500792e64b826f0cde125d2401a808d2ff1cae4042970d2e125da44e46ac8d35145e48ca600cc991802477c8a28c0725794e464bd93911ff54d5e9ab92fe980f301c9748d909d4f38bc67d82cb1d4e43b48e0904ea1db29fc876504f9c5e33ec4098803209d410e82182bf24f60032748c5a909423a429abcb0526ad4bfe7ea8f2325fe426c99a8fdb27c6437a97fd09b25fe2dbc97c92a11e464cd47ed8e8727314a8697c8fd51e46426c5b793351fb64bfc74392a119323c5479186a51f0e3c246238fe72426373c9089359266e364484f801d22354e6679186a51f0e3c249cc91451876395c37a921324224d646e881211b224ac49958fc4a23704b488d52f99e46426c5b793351fb63cb497f8e870d4a30ec97c8e291e464cd47ed8e371fda3a1c61d8f230d4a3e1c7848fe726b248446c88a8917c242da7f6cfed193138a67c38f091dca38a47f68c991fce) (ReplayFast.packedGroup 3 0x301467990230cce204c8788bc51c6a2f746888f3b243a06f40148d229e773cec8ef8cc1202e2f146888be31d1e304a8efd1df1c5e389480b8c4719e6145c4f9935924123a1c88f821b1a8a353a71accc1197e301480b92ff1e461a9471a8cf32046204c5e28f1d1f0e43a4784925b1b22311c7f38ddd1dca0afc98d8f3b26d225ec58a91069c4b3c8c7128d909d1f3c8c7124d11997e344474786a5265e43a2717cb1525fd447e88f9017a5fe2dbc80b877325fe2dbc80b80d31c5e30e465e90df1fae45249c793651b1e220c5f18621216d437e5b78e2f21be4e3c8a24cbda5fe2dbc80b8773197a4bfc6b391df16de)) (q (ReplayFast.packedGroup 1 0x2dbc80b92ff228a3e4c602cc051c494bfe1b392fe9e5b2dbc7968cc1180a405c79186a5197e2f1478e8d111f0e3d6c7848de7276d32fe65f8cc125fe) (ReplayFast.packedGroup 0 0x301472b8f2c980b2dbc6024f2d9e5a4f3c80b4f2d9e5a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000000000000040080060000000000040460000000040400800400000110 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000000000000040080060000000000040460000000040400800400000110 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have b2 : plus l z d 2 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 2 = true ↔ _s 1 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 1 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j14.mp) (eq.mp a))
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
  have b50 : plus l z d 50 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 50 = true ↔ _s 49 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 49 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j12.mpr trivial)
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
  have b57 : plus l z d 57 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 57 = true ↔ _s 56 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j13.mp) (eq.mp a))
  have b80 : plus l z d 80 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ _s 15 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j10.mpr trivial)
  have b81 : plus l z d 81 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 81 = true ↔ _s 16 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 16 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j11.mp) (eq.mp a))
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
  have b121 : plus l z d 121 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 121 = true ↔ _s 56 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j9.mp) (eq.mp a))
  exact peel_all [4,8,34,47,58,66,101,102,106,114,161,162,175,186,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b4,b17,b23,b29,b33,b50,b51,b53,b57,b80,b81,b87,b93,b121]) rfl
