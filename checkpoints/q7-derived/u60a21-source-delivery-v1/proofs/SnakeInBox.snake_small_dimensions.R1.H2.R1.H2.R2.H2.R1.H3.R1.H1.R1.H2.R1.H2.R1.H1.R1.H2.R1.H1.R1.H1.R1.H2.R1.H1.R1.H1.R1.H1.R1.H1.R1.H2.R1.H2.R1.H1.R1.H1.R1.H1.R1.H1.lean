import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 128108608643239)) (.fork (leaf 405386830573) (leaf 135805726941411))) (.fork (.fork (leaf 139104664330421) (leaf 49485699)) (leaf 141304224555201))) (.fork (.fork (.fork (leaf 4399639) (leaf 1183547452611514839356069363806)) (leaf 5014110)) (.fork (.fork (leaf 4391295) (leaf 128107668906181)) (leaf 55433817)))) (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 70925010083873)) (.fork (leaf 136905372803273) (leaf 58384767))) (.fork (.fork (leaf 53565813) (leaf 35738356146207)) (leaf 419212944143))) (.fork (.fork (.fork (leaf 4424193) (leaf 96210421899279)) (leaf 128106595147973)) (.fork (.fork (leaf 403507553001) (leaf 35736342732825)) (leaf 117110136316053))))) (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 136904835899593)) (.fork (leaf 123709085196433) (leaf 418944475919))) (.fork (.fork (leaf 4342109) (leaf 133605898084451)) (leaf 4596271))) (.fork (.fork (.fork (leaf 141302345490649) (leaf 70926889607277)) (leaf 464718308107)) (.fork (.fork (leaf 137997233119323) (leaf 139104664461493)) (leaf 136904835915977)))) (.fork (.fork (.fork (.fork (leaf 4276519) (leaf 55417431)) (leaf 4309265)) (.fork (.fork (leaf 4473317) (leaf 4243741)) (leaf 4456945))) (.fork (.fork (.fork (leaf 4407727) (leaf 88520417992841)) (leaf 4456961)) (.fork (.fork (leaf 123709085556881) (leaf 61029271330831)) (leaf 1005262323854377006304043515926))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩,⟨(incC false 14 29 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(monoC false 14 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(incC false 23 46 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide)) (by decide +kernel))⟩,⟨⟨(incC false 13 27 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)) (by decide +kernel)),(incC false 23 46 8 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 2 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [47, 55, 7] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 4571545)) (.fork (leaf 112711552868493) (leaf 1129071441495734758279226654792))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 441898509007)) (leaf 105015105904687))) (.fork (.fork (.fork (leaf 452503003883) (leaf 1134023806189564056888371396682)) (leaf 70926620696633)) (.fork (.fork (leaf 68725718556701) (leaf 53332287348821)) (leaf 4260225)))) (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 4342033)) (leaf 635)) (.fork (.fork (leaf 56548065) (leaf 55630449)) (leaf 74225826193411))) (.fork (.fork (.fork (leaf 4489723) (leaf 57596769)) (leaf 53554823278)) (.fork (.fork (leaf 439213826761) (leaf 403641787113)) (leaf 698225385127853240133640929290))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 134702322065461)) (.fork (leaf 4473315) (leaf 138003542139035))) (.fork (.fork (leaf 4424097) (leaf 55237185)) (leaf 95115071070253))) (.fork (.fork (.fork (leaf 53420589164) (leaf 141304358969585)) (leaf 98416693764227)) (.fork (.fork (leaf 53332689936415) (leaf 1247920940039705221737177874552)) (leaf 4489627)))) (.fork (.fork (.fork (.fork (leaf 827006209981051255051862458382) (leaf 1010224359954776731096469012504)) (leaf 4522421)) (.fork (.fork (leaf 4227437) (leaf 114912724066501)) (leaf 4522465))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 4260151)) (leaf 1158785629363639204299945443412)) (.fork (.fork (leaf 110511187435657) (leaf 4374849)) (leaf 18144022454295))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(monoC true 16 7 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(monoC true 27 6 (by decide))⟩,(carry (missingC h 54 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 5 11 5 (by decide +kernel)),(incC false 13 27 4 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 53 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 49393565744) (leaf 1228113899115955196763739390064)) (.fork (leaf 70927023611969) (leaf 1228113899115955198962762645616))) (.fork (.fork (leaf 4538779) (leaf 119311441666247)) (leaf 1188499817268446144018875940960))) (.fork (.fork (.fork (leaf 53332555800661) (leaf 472235418401)) (leaf 50796579)) (.fork (.fork (leaf 53795217) (leaf 445120127705)) (leaf 121510062301261)))) (.fork (.fork (.fork (.fork (leaf 65426780774423) (leaf 4276531)) (leaf 473846227747)) (.fork (.fork (leaf 4325683) (leaf 4489645)) (leaf 671))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 1084492905179650891422031331382)) (leaf 49239909)) (.fork (.fork (leaf 127007083520135) (leaf 68726792429613)) (leaf 53002939))))) (.fork (.fork (.fork (.fork (.fork (leaf 70927023824959) (leaf 926053502972490749277473914934)) (.fork (leaf 4555177) (leaf 30239724199943))) (.fork (.fork (leaf 51173457) (leaf 139105067032699)) (leaf 1109271653573455062324326301760))) (.fork (.fork (.fork (leaf 4506029) (leaf 4972590)) (leaf 48934106603603)) (.fork (.fork (leaf 4522451) (leaf 112706183602251)) (leaf 472369652513)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 4334095)) (leaf 103915460059181)) (.fork (.fork (leaf 53330676293661) (leaf 141303956299993)) (leaf 4227357))) (.fork (.fork (.fork (leaf 4456857) (leaf 52232641470487)) (leaf 46843117578)) (.fork (.fork (leaf 4588027) (leaf 426595820325)) (leaf 138005152948451))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 23 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩,(monoC false 21 9 (by decide))⟩,⟨⟨(monoC true 6 5 (by decide)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩,(incC true 28 56 10 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(monoC false 13 2 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 51, 27, 123] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 23 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 11] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(incC false 28 57 10 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276585) (leaf 127005875364007)) (.fork (leaf 101716972740661) (leaf 123709085573321))) (.fork (.fork (leaf 4292987) (leaf 78624276406403)) (leaf 4456927))) (.fork (.fork (.fork (leaf 467537224469) (leaf 4243755)) (leaf 569)) (.fork (.fork (leaf 464852542219) (leaf 4538775)) (leaf 49436541)))) (.fork (.fork (.fork (.fork (leaf 51501177) (leaf 1044890913106860332580175134758)) (leaf 4342105)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 22541666164743)) (leaf 135805190037671))) (.fork (.fork (.fork (leaf 42145980485) (leaf 4342045)) (leaf 439079592649)) (.fork (.fork (leaf 136904298930329) (leaf 54091759734)) (leaf 49272681))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 4424081)) (.fork (leaf 1223161534459014884902752075886) (leaf 4456849))) (.fork (.fork (leaf 53017886822) (leaf 57072417)) (leaf 103915996749877))) (.fork (.fork (.fork (leaf 88520954880137) (leaf 1143923699357457876775989264462)) (leaf 52822711)) (.fork (.fork (leaf 35737416622125) (leaf 125908377215173)) (leaf 4276563)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 141304358985967)) (leaf 1064700371365736244199323451438)) (.fork (.fork (leaf 141302345474209) (leaf 92919001325703)) (leaf 97318390243373))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 141303956250849)) (leaf 110512261111943)) (.fork (.fork (leaf 76425118900227) (leaf 58384705)) (leaf 54729219))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 4 (by decide)) (by decide +kernel))⟩,(monoC false 14 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC false 25 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (missingC h 58 (by decide)) (by decide +kernel))⟩,(monoC false 13 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 128, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(monoC true 11 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 53401953)) (.fork (leaf 11545476112387) (leaf 437468783299))) (.fork (.fork (leaf 52418793) (leaf 7147429601283)) (leaf 4342043))) (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 66528440148023)) (leaf 99517413531813)) (.fork (.fork (leaf 4473239) (leaf 461630923525)) (leaf 1178595087991454503742496538716)))) (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 470624609051)) (leaf 35738356211759)) (.fork (.fork (leaf 22541129293831) (leaf 140204444672215)) (leaf 56138415))) (.fork (.fork (.fork (leaf 132506789224649) (leaf 53689057392)) (leaf 69823350956063)) (.fork (.fork (leaf 97318524477487) (leaf 12644987756547)) (leaf 5021748))))) (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 871577492225609515379708264480)) (.fork (leaf 4497955) (leaf 871577492225609516479219892256))) (.fork (.fork (leaf 112706183635021) (leaf 4473337)) (leaf 131407143362735))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 116008879808643)) (leaf 4210987)) (.fork (.fork (leaf 44) (leaf 141303956119769)) (leaf 440690401997)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 767577834835439091427274178582)) (leaf 54532587)) (.fork (.fork (leaf 623) (leaf 792320313167227029817276104736)) (leaf 1267728283084220674327277207680))) (.fork (.fork (.fork (leaf 4325659) (leaf 137997233135739)) (leaf 136904835801289)) (.fork (.fork (leaf 4473255) (leaf 53332555702301)) (leaf 53746059))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩⟩,⟨⟨(monoC false 30 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 64] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(monoC true 6 2 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 133)) (.fork (leaf 473577759523) (leaf 1105924))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 57809787)) (leaf 136905372803301))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 59930430972003)) (leaf 138005018599603)) (.fork (.fork (leaf 34636696870935) (leaf 50960439)) (leaf 56351433)))) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 132506252353743)) (leaf 68727329169461)) (.fork (.fork (leaf 7194383321030331514884) (leaf 140202833862863)) (leaf 414514750211))) (.fork (.fork (.fork (leaf 51809779796) (leaf 4489729)) (leaf 1084509830362490931464203714614)) (.fork (.fork (leaf 22541129293829) (leaf 4211031)) (leaf 4342113))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 466194883345)) (.fork (leaf 593) (leaf 4489665))) (.fork (.fork (leaf 96210421899303) (leaf 109411541508227)) (leaf 49930502200))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 85218258280459)) (leaf 40669405231)) (.fork (.fork (leaf 57105189) (leaf 97318390292525)) (leaf 48185458718)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 1242968575345848894931856703606)) (leaf 35736342732817)) (.fork (.fork (leaf 106115691372719) (leaf 42334217674757)) (leaf 4301323))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 67627683438643)) (leaf 51944013910)) (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 132506252353737)) (leaf 4276579))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(monoC false 22 8 (by decide))⟩,(monoC true 20 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(incC false 20 40 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (missingC h 27 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 136903762043081)) (.fork (leaf 132506789388457) (leaf 99517815234611))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 55974555)) (leaf 931005867666333555936184696888))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 38521659407)) (leaf 668530540958600925356459376646)) (.fork (.fork (leaf 136905641205941) (leaf 127005338443943)) (leaf 1064700371882249584611865968782)))) (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 1129071441200555326253214793800)) (leaf 414380516099)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 50616333)) (leaf 53331750412365))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 53614971)) (leaf 4440573)) (.fork (.fork (leaf 4473319) (leaf 46173003905)) (leaf 8246941245443))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 57826173)) (.fork (leaf 47830836371463) (leaf 103916265447477))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 124807791796355)) (leaf 4456953))) (.fork (.fork (.fork (leaf 4538837) (leaf 130305886871629)) (leaf 4440531)) (.fork (.fork (leaf 117111747322053) (leaf 64328745918563)) (leaf 99513654550581)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 26941055115281)) (leaf 51138609226)) (.fork (.fork (leaf 851768033450251791294590943256) (leaf 48934106488855)) (leaf 14844816416771))) (.fork (.fork (.fork (leaf 54352341) (leaf 52078248024)) (leaf 4407719)) (.fork (.fork (leaf 52212482138) (leaf 464584073995)) (leaf 99513654485043))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(incC false 20 40 7 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(monoC false 20 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩,(carry (missingC h 36 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [44, 35, 11] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (missingC h 43 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 140204578693311)) (.fork (leaf 30238247673863) (leaf 7129))) (.fork (.fork (leaf 4506083) (leaf 466060649233)) (leaf 134705544077493))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 58384719)) (leaf 4587977)) (.fork (.fork (leaf 127008828317795) (leaf 30239724216359)) (leaf 141304358985919)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 50386929)) (leaf 51861669)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 4374835)) (leaf 5218380))) (.fork (.fork (.fork (leaf 114912723574861) (leaf 29139004497941)) (leaf 471027311387)) (.fork (.fork (leaf 120406926319643) (leaf 66524279119897)) (leaf 4235779))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 4522489)) (.fork (leaf 419078710031) (leaf 50042823))) (.fork (.fork (leaf 17043571204103) (leaf 136904835670185)) (leaf 18144022437905))) (.fork (.fork (.fork (leaf 4506097) (leaf 475188568873)) (leaf 105015105675311)) (.fork (.fork (leaf 56187573) (leaf 4440501)) (leaf 172)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 132506789404873)) (leaf 68726792233005)) (.fork (.fork (leaf 100617059377319) (leaf 48338679)) (leaf 50403315))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 461899391749)) (leaf 396124676821)) (.fork (.fork (leaf 1188499817268455153417153937504) (leaf 1158785629363652716749034913876)) (leaf 103915459813421))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(limitC h true)⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(monoC false 19 6 (by decide))⟩,(monoC false 27 8 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(incC true 26 52 11 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC false 23 46 9 (by decide +kernel)),(monoC false 17 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 19 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(monoC false 8 2 (by decide))⟩,(monoC false 19 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(incC true 20 41 9 (by decide +kernel))⟩,(incC false 8 17 3 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 42414448713)) (.fork (leaf 100617059360903) (leaf 633))) (.fork (.fork (leaf 861672762837928402911926779932) (leaf 127004935774343)) (leaf 4358529))) (.fork (.fork (.fork (leaf 95119231787051) (leaf 29140078338053)) (leaf 4407759)) (.fork (.fork (leaf 54762930304) (leaf 16084304263614980227)) (leaf 41877512257)))) (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 64328208916533)) (leaf 871577492225609516479488393248)) (.fork (.fork (leaf 397735486167) (leaf 727958917284696616160911966214)) (leaf 132506789159081))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 414783218435)) (leaf 4260193)) (.fork (.fork (leaf 58022805) (leaf 112707257475149)) (leaf 14844413698051))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522485) (leaf 55990941)) (.fork (leaf 935920755438411884356153589818) (leaf 136904835899561))) (.fork (.fork (leaf 138003407790235) (leaf 451026428647)) (leaf 52231030431771))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 124808731320451)) (leaf 4391267)) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 57678699)) (leaf 43488321625)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 4555189)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 42334217707533) (leaf 56564451)) (leaf 106114751766697))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 4309289)) (leaf 955748349207967563039883952259)) (.fork (.fork (leaf 408071512821) (leaf 57629541)) (leaf 43085619283))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38, 62, 14, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 63 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(incC false 9 18 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(incC false 20 40 10 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 3 (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(monoC true 27 11 (by decide))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(monoC true 21 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨⟨(incC false 16 33 4 (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 47781555) (leaf 4227345)) (.fork (leaf 4211023) (leaf 56515293))) (.fork (.fork (leaf 122) (leaf 49059663)) (leaf 50993211))) (.fork (.fork (.fork (leaf 69825498701911) (leaf 4407707)) (leaf 29140078370853)) (.fork (.fork (leaf 4530727) (leaf 96211495673871)) (leaf 114912455598217)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 4456929)) (leaf 123710025162959)) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 70925010329693)) (leaf 4473301))) (.fork (.fork (.fork (leaf 50419701) (leaf 132504104607917)) (leaf 55646835)) (.fork (.fork (leaf 4588017) (leaf 58039191)) (leaf 1010224360840251973481186525208))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 431025546033)) (.fork (leaf 101716973494325) (leaf 112705378295877))) (.fork (.fork (leaf 4424109) (leaf 40266702889)) (leaf 411158897403))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 136905775325399)) (leaf 134702322458677)) (.fork (.fork (leaf 53330676293663) (leaf 58384737)) (leaf 1109271653573446052925511303232)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 5014111)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 4555237)) (leaf 54680061))) (.fork (.fork (.fork (leaf 476933612333) (leaf 92919001391241)) (leaf 413038174977)) (.fork (.fork (leaf 121509793800269) (leaf 54843921)) (leaf 56711925))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC false 5 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC false 12 2 (by decide))⟩,(monoC false 22 10 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 68] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 64] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩,(monoC true 16 8 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(incC false 31 63 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(incC false 18 36 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(incC false 19 39 8 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(monoC true 22 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 141303956119745)) (.fork (leaf 85214097530891) (leaf 4276569))) (.fork (.fork (leaf 17044108140551) (leaf 16084238292916330507)) (leaf 445254361817))) (.fork (.fork (.fork (leaf 4391291) (leaf 4440499)) (leaf 136905372803303)) (.fork (.fork (leaf 4587981) (leaf 53331750395921)) (leaf 57269049)))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 51878055)) (leaf 4424149)) (.fork (.fork (leaf 107211712913411) (leaf 1257824460501553204927940493436)) (leaf 727958917284696619459446849542))) (.fork (.fork (.fork (leaf 4563499) (leaf 42951385169)) (leaf 58006419)) (.fork (.fork (leaf 53823291506) (leaf 106115557138605)) (leaf 48142047))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 4260175)) (.fork (leaf 140204713140347) (leaf 1030033818471898054197563752480))) (.fork (.fork (leaf 18143082831881) (leaf 4358523)) (leaf 55056939))) (.fork (.fork (.fork (leaf 4424189) (leaf 432904823479)) (leaf 98)) (.fork (.fork (leaf 411561599739) (leaf 56875785)) (leaf 68725718491165)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 851768033450251791294456725528)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 469013799703) (leaf 72019286745091)) (leaf 139104127393965))) (.fork (.fork (.fork (leaf 2832537685053138941085243776625896084418019386) (leaf 1158785629216065251710269030484)) (leaf 4588001)) (.fork (.fork (leaf 70927023825015) (leaf 140203907735783)) (leaf 68725987057741))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(monoC false 27 9 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(monoC false 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(incC false 18 36 8 (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (leavePort h 60 (sub (by decide)) [62, 63, 57, 53, 45, 29, 126, 127, 121, 117, 109, 93] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119307817394327) (leaf 37933755179011)) (.fork (leaf 4210975) (leaf 4555255))) (.fork (.fork (leaf 49796268086) (leaf 4506059)) (leaf 53942691))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 4211027)) (leaf 4497955)) (.fork (.fork (leaf 64328477483107) (leaf 649)) (leaf 96218610196615)))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 95119232573485)) (leaf 123709622493385)) (.fork (.fork (leaf 58384665) (leaf 67626072694811)) (leaf 25839664226311))) (.fork (.fork (.fork (leaf 435992208065) (leaf 906244044492249402425136169006)) (leaf 48699171)) (.fork (.fork (leaf 426461586213) (leaf 119311441272983)) (leaf 105015240155183))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 139105066262651)) (.fork (leaf 105015105871919) (leaf 95115071037483))) (.fork (.fork (leaf 135805190037703) (leaf 66526963769429)) (leaf 123709890928845))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 136905775440055)) (leaf 47978187)) (.fork (.fork (leaf 51353703) (leaf 452905706219)) (leaf 1049843277800734667185996234792)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 1124119076801887445271303995462)) (leaf 35737416605737)) (.fork (.fork (leaf 444985893593) (leaf 130306155323469)) (leaf 4309293))) (.fork (.fork (.fork (leaf 43756789853) (leaf 51697809)) (leaf 53330676293649)) (.fork (.fork (leaf 18143888236565) (leaf 141304224768237)) (leaf 408205746933))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 63, 23, 119] (by decide)) (by decide +kernel))⟩,(monoC false 10 2 (by decide))⟩,⟨⟨(incC false 28 57 9 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [88, 95, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(monoC false 6 2 (by decide))⟩,⟨⟨(monoC false 24 10 (by decide)),(incC true 14 28 8 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(monoC false 26 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(incC false 16 33 5 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 409950790391) (leaf 66528306044981)) (.fork (leaf 140204578824383) (leaf 66528305913909))) (.fork (.fork (leaf 4440523) (leaf 48934106603545)) (leaf 461765157637))) (.fork (.fork (.fork (leaf 128105521160359) (leaf 827006209981051255601953849358)) (leaf 4301323)) (.fork (.fork (leaf 70925010313297) (leaf 140200686117047)) (leaf 435857973953)))) (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 97318524526737)) (leaf 402165211875)) (.fork (.fork (leaf 67626206978075) (leaf 57990033)) (leaf 136901614280857))) (.fork (.fork (.fork (leaf 56679153) (leaf 455858856691)) (leaf 443509318355)) (.fork (.fork (leaf 50763807) (leaf 141304358904033)) (leaf 139103053717709))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 35738221977645)) (.fork (leaf 58384761) (leaf 33538661785629))) (.fork (.fork (leaf 57056031) (leaf 26)) (leaf 56892171))) (.fork (.fork (.fork (leaf 4522401) (leaf 134702322327605)) (leaf 137997233119347)) (.fork (.fork (leaf 140204578660475) (leaf 34636696870927)) (leaf 136905641074869)))) (.fork (.fork (.fork (.fork (leaf 415991325449) (leaf 53188935)) (leaf 49633173)) (.fork (.fork (leaf 92918464454791) (leaf 123709085556937)) (leaf 136903762026697))) (.fork (.fork (.fork (leaf 4309357) (leaf 72019286777859)) (leaf 4407743)) (.fork (.fork (leaf 130303739076653) (leaf 99509896421429)) (leaf 69827109511255))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(incC false 17 34 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 84 [83, 92, 116] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩,(incC false 12 24 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 22 5 (by decide)),(incC true 16 32 8 (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨⟨(monoC false 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC false 21 43 8 (by decide +kernel)),(monoC true 3 1 (by decide))⟩,(monoC false 15 4 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 51157071) (leaf 54483429)) (.fork (leaf 861672762837928402911926845516) (leaf 4407695))) (.fork (.fork (leaf 95111044505613) (leaf 39058595863)) (leaf 101717107974313))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 133606166782051)) (leaf 4407731)) (.fork (.fork (leaf 140203907735727) (leaf 15971647750865510403)) (leaf 54335955)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 49649559)) (leaf 1228113899115955198964373258352)) (.fork (.fork (leaf 4489697) (leaf 1138976170440675999679115264076)) (leaf 53152120936))) (.fork (.fork (.fork (leaf 55450203) (leaf 4407683)) (leaf 35737953542169)) (.fork (.fork (leaf 53332555767837) (leaf 4260223)) (leaf 4210983))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 4456897)) (.fork (leaf 138003407855771) (leaf 55531042086981))) (.fork (.fork (leaf 69827243728991) (leaf 35736342749209)) (leaf 4571537))) (.fork (.fork (.fork (leaf 42817151055) (leaf 679)) (leaf 139103322218701)) (.fork (.fork (leaf 66526426865689) (leaf 97318389293101)) (leaf 55024167)))) (.fork (.fork (.fork (.fork (leaf 38118957065) (leaf 476665144109)) (leaf 132507192074449)) (.fork (.fork (leaf 42686259806) (leaf 625)) (leaf 58384669))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 469416502039)) (leaf 454248047345)) (.fork (.fork (leaf 4227417) (leaf 408339981045)) (leaf 4358465))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC false 23 9 (by decide)),(monoC true 10 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(monoC false 15 5 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (missingC h 51 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(incC true 25 50 10 (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(incC false 16 33 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 51714195)) (.fork (leaf 136901614297269) (leaf 423642669853))) (.fork (.fork (leaf 4342099) (leaf 101717107974297)) (leaf 4407799))) (.fork (.fork (.fork (leaf 130307766132963) (leaf 4505987)) (leaf 70925010313305)) (.fork (.fork (leaf 57662313) (leaf 4366867)) (leaf 35737416605713)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 139104127590573)) (leaf 131407143526567)) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 53286355050)) (leaf 4456865))) (.fork (.fork (.fork (leaf 58384681) (leaf 48715557)) (leaf 69827243532351)) (.fork (.fork (leaf 31339638497305) (leaf 443777786579)) (leaf 141304358969537))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 4227421)) (.fork (leaf 49527799858) (leaf 585))) (.fork (.fork (leaf 35738356211743) (leaf 4588003)) (leaf 250))) (.fork (.fork (.fork (leaf 414648984323) (leaf 467671458581)) (leaf 124808194449539)) (.fork (.fork (leaf 14844279480323) (leaf 55040553)) (leaf 428072395559)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 51517563)) (leaf 55401045)) (.fork (.fork (leaf 4227457) (leaf 4358445)) (leaf 46440415236))) (.fork (.fork (.fork (leaf 66527500640313) (leaf 55466589)) (leaf 130304007577645)) (.fork (.fork (leaf 95117218521101) (leaf 4309347)) (leaf 4440451))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(monoC false 26 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(incC false 26 53 10 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 64] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 10 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(monoC false 10 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 24 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC false 20 40 9 (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(incC false 29 58 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(monoC false 25 9 (by decide))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [52, 44, 28] (by decide)) (by decide +kernel)),(monoC true 15 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 4407751)) (.fork (leaf 4227429) (leaf 53332287348761))) (.fork (.fork (leaf 55220799) (leaf 881482221023039860632889884708)) (leaf 103915996995637))) (.fork (.fork (.fork (leaf 460020114175) (leaf 4243797)) (leaf 132507192058031)) (.fork (.fork (leaf 54909465) (leaf 400688636641)) (leaf 891386950410734484999266435112)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 4440549)) (leaf 132507057627309)) (.fork (.fork (leaf 412769706753) (leaf 107212249784323)) (leaf 53582199))) (.fork (.fork (.fork (leaf 395990442709) (leaf 46977351692)) (leaf 106114751766673)) (.fork (.fork (leaf 29138736029701) (leaf 4440525)) (leaf 53957525620))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 58384765)) (.fork (leaf 4506055) (leaf 4555257))) (.fork (.fork (leaf 31339772813353) (leaf 56154801)) (leaf 96218475782191))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 846815668756404478836625522758)) (leaf 70926620958785)) (.fork (.fork (leaf 443643552467) (leaf 5021876)) (leaf 125907840344261)))) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 4473271)) (leaf 44533509398537)) (.fork (.fork (leaf 4334095) (leaf 141304224686305)) (leaf 4506085))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 1188499817268455151218130681952)) (leaf 469282267927)) (.fork (.fork (leaf 132505178595533) (leaf 414246281987)) (leaf 1158778375661147563935220793428))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 14 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 12 7 (by decide)),(incC false 11 23 4 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60, 36, 20, 116] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(incC false 19 39 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩⟩,⟨⟨⟨(incC false 8 17 2 (by decide +kernel)),(carry (missingC h 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (missingC h 57 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 8 16 5 (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 24, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(incC false 20 40 6 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 100615582834823)) (.fork (leaf 4473335) (leaf 118207768879239))) (.fork (.fork (leaf 123708011454609) (leaf 4456951)) (leaf 123709622509769))) (.fork (.fork (.fork (leaf 54860307) (leaf 440556167885)) (leaf 54303183)) (.fork (.fork (leaf 50812965) (leaf 4292973)) (leaf 24740957888517)))) (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 1138976170883411369896294056012)) (leaf 101716973658265)) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 443375084243)) (leaf 85218258313243))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 945862961526514563876414799934)) (leaf 56171187)) (.fork (.fork (leaf 136905775308983) (leaf 48158433)) (leaf 452771472107))))) (.fork (.fork (.fork (.fork (.fork (leaf 49092435) (leaf 88520954929289)) (.fork (leaf 55073325) (leaf 85218258296859))) (.fork (.fork (leaf 40132468775) (leaf 990405230067978467210733617168)) (leaf 52435179))) (.fork (.fork (.fork (leaf 727958917284660587363893002246) (leaf 688339999733882083300511727622)) (leaf 46732801122309)) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 123708011454617)) (leaf 55827081)))) (.fork (.fork (.fork (.fork (leaf 49289067) (leaf 24740957921293)) (leaf 80814775779332)) (.fork (.fork (leaf 453979579121) (leaf 4211019)) (leaf 470758843163))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 54712833)) (leaf 136904298930377)) (.fork (.fork (leaf 137997098901619) (leaf 138005287166179)) (leaf 55777923))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 12 4 (by decide)),(incC true 6 13 4 (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(monoC false 21 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(monoC false 7 2 (by decide))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC false 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(monoC false 30 10 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 3, 51, 83] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC false 13 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩,(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(monoC true 17 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 56498907)) (.fork (leaf 53959077) (leaf 132507057823917))) (.fork (.fork (leaf 58384741) (leaf 30239321546759)) (leaf 66526426882133))) (.fork (.fork (.fork (leaf 99516876496949) (leaf 112705109844037)) (leaf 53778831)) (.fork (.fork (leaf 575) (leaf 140204578889967)) (leaf 51533949)))) (.fork (.fork (.fork (.fork (leaf 141303419363561) (leaf 792339658304644129070137147424)) (leaf 35737953558581)) (.fork (.fork (leaf 4374801) (leaf 1084509830141125496230477217846)) (leaf 4440493))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 13745036271621)) (leaf 4407783)) (.fork (.fork (leaf 48731943) (leaf 53331750412305)) (leaf 1208304440598833875863278518376))))) (.fork (.fork (.fork (.fork (.fork (leaf 397467017943) (leaf 91818415939715)) (.fork (leaf 4506001) (leaf 114912724082765))) (.fork (.fork (leaf 57858945) (leaf 134702859460661)) (leaf 4325755))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 26941189365801)) (leaf 55253571)) (.fork (.fork (leaf 53008689) (leaf 1049843277800703140339202981928)) (leaf 56859399)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 56335047)) (leaf 615)) (.fork (.fork (leaf 4473321) (leaf 51675545682)) (leaf 4571535))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 4440541)) (leaf 4358525)) (.fork (.fork (leaf 437334549187) (leaf 125909316690019)) (leaf 4473289))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 102] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(monoC false 25 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 10 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC false 9 18 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 28 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨⟨(monoC true 2 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(monoC true 23 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (missingC h 40 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 470356140827)) (.fork (leaf 51124299) (leaf 4571567))) (.fork (.fork (leaf 465926415121) (leaf 891386950410734484999266664520)) (leaf 985462536780692576485103419406))) (.fork (.fork (.fork (leaf 4407763) (leaf 22541666230281)) (leaf 54494462076)) (.fork (.fork (leaf 55528894341157) (leaf 404984128237)) (leaf 48317141)))) (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 136904298930389)) (leaf 1059748007188411278803332268172)) (.fork (.fork (leaf 123709622493337) (leaf 846815668756377456688769843222)) (leaf 69823350956087))) (.fork (.fork (.fork (leaf 4227393) (leaf 70925010329689)) (leaf 4538785)) (.fork (.fork (leaf 66527500738601) (leaf 1010224360840251973481320742936)) (leaf 18143888220177))))) (.fork (.fork (.fork (.fork (.fork (leaf 50583561) (leaf 49076049)) (.fork (leaf 841863304062539150880236142612) (leaf 402030977763))) (.fork (.fork (leaf 136905372803241) (leaf 95110776004621)) (leaf 48588161060))) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 4407687)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 70926889607261) (leaf 4522395)) (leaf 4522419)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 57252663)) (leaf 4227373)) (.fork (.fork (leaf 48322293) (leaf 58384671)) (leaf 1129071441495734758279361364040))) (.fork (.fork (.fork (leaf 56367819) (leaf 4555259)) (leaf 4260161)) (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 4506057)) (leaf 40133315338245))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(incC true 26 52 6 (by decide +kernel))⟩,⟨(monoC false 23 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 23 47 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(incC false 14 29 3 (by decide +kernel))⟩,(incC false 8 17 1 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 64] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC false 20 7 (by decide)),(monoC false 12 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(incC false 12 24 3 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)) (by decide +kernel))⟩,(carry (missingC h 17 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(monoC true 25 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 8 1 (by decide)),(endC h 14 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 478410187567)) (.fork (leaf 52615425) (leaf 931005867666333557036501762104))) (.fork (.fork (leaf 4571585) (leaf 708149458509379421723259224078)) (leaf 111610833232003))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 132506252353681)) (leaf 99509627953173)) (.fork (.fork (leaf 99515801968661) (leaf 4571575)) (leaf 1242968575382764907674482425974)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 58384657)) (leaf 4243763)) (.fork (.fork (leaf 49665945) (leaf 97318390276241)) (leaf 455590388467))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 4424137)) (leaf 1138976170883411369896697167948)) (.fork (.fork (leaf 4432411) (leaf 4260167)) (leaf 475322802985))))) (.fork (.fork (.fork (.fork (.fork (leaf 15944730714125) (leaf 451160662759)) (.fork (leaf 57039645) (leaf 55089711))) (.fork (.fork (leaf 807196751205662003570263212038) (leaf 131403384938543)) (leaf 599))) (.fork (.fork (.fork (leaf 53598585) (leaf 49256295)) (leaf 35736342749201)) (.fork (.fork (leaf 4407767) (leaf 50870140998)) (leaf 1247920940039705221737177612408)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 122609976631495)) (leaf 141304358772929)) (.fork (.fork (leaf 113811198697607) (leaf 53221707)) (leaf 4407803))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 136904298930391)) (leaf 436126442177)) (.fork (.fork (leaf 423508435741) (leaf 130304812884013)) (leaf 132505178579089))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩,⟨(monoC false 31 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 15 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 6] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩,⟨(monoC true 24 5 (by decide)),(monoC true 13 7 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(monoC false 13 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 34 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨⟨(incC false 26 53 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 130305886822477)) (.fork (leaf 96218744217647) (leaf 112713163448397))) (.fork (.fork (leaf 52228882915343) (leaf 131403384971407)) (leaf 4473241))) (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 400420168417)) (leaf 58186665)) (.fork (.fork (leaf 4522423) (leaf 673482905652448238364382052364)) (leaf 110510650499207)))) (.fork (.fork (.fork (.fork (leaf 95119232770093) (leaf 13745036271623)) (leaf 4260215)) (.fork (.fork (leaf 132503030849709) (leaf 4489633)) (leaf 26939175854089))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 1005271996146404661023355322390)) (leaf 123710025179297)) (.fork (.fork (leaf 4489725) (leaf 1064700371882249584611597336622)) (leaf 65424633258007))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 44025258081)) (.fork (leaf 4424105) (leaf 657))) (.fork (.fork (leaf 4407791) (leaf 1049828770395719859609753681960)) (leaf 4571547))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 452637237995)) (leaf 132505178546321)) (.fork (.fork (leaf 4276565) (leaf 4563499)) (leaf 400554402529)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 84122371432583)) (leaf 4227449)) (.fork (.fork (leaf 767577834835412069279418597398) (leaf 4538849)) (leaf 4358451))) (.fork (.fork (.fork (leaf 119310502109321) (leaf 58384687)) (leaf 45631544647683)) (.fork (.fork (leaf 58384693) (leaf 4588033)) (leaf 4424141))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 119] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(incC false 11 23 2 (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 24] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 91, 107, 11] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 80] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(incC false 11 23 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide)) (by decide +kernel)),(endC h 22 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 25 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 131405532487823)) (.fork (leaf 99517816021045) (leaf 1188490447982663666200514658400))) (.fork (.fork (leaf 139105067229307) (leaf 99517816152117)) (leaf 55958169))) (.fork (.fork (.fork (leaf 52828443) (leaf 47782756376)) (leaf 57645927)) (.fork (.fork (leaf 47421063) (leaf 891386950410702958152473182248)) (leaf 5218911)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 4260217)) (leaf 397601252055)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 438945358537)) (leaf 118211393167559))) (.fork (.fork (.fork (leaf 4588005) (leaf 123709622395033)) (leaf 639)) (.fork (.fork (leaf 132503030833297) (leaf 4555261)) (leaf 681))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 47830433718279)) (.fork (leaf 4276533) (leaf 4276581))) (.fork (.fork (leaf 4440533) (leaf 52642485)) (leaf 4555235))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 460154348287)) (leaf 34638307680279)) (.fork (.fork (leaf 131403384741935) (leaf 138005018534011)) (leaf 990414902064898750246649135120)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 125906229502117)) (leaf 114912724033613)) (.fork (.fork (leaf 124802288099427) (leaf 105015642841255)) (leaf 831958574674898568059919368264))) (.fork (.fork (.fork (leaf 50976825) (leaf 53332555735117)) (leaf 131407277777123)) (.fork (.fork (leaf 4506031) (leaf 137997098901595)) (leaf 47245819920))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(monoC false 3 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 60, 36, 20, 116] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩,(incC false 9 18 3 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 11] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 56, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 22 9 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292957) (leaf 80823165411331)) (.fork (leaf 119307280507029) (leaf 119311441666201))) (.fork (.fork (leaf 49993665) (leaf 4260111)) (leaf 405252596461))) (.fork (.fork (.fork (leaf 50198970428) (leaf 99513654517813)) (leaf 4456887)) (.fork (.fork (leaf 106113677861009) (leaf 58219437)) (leaf 141304224751809)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 817101480593356630685620125706)) (leaf 52883652708)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 127007486189767)) (leaf 140204444672231))) (.fork (.fork (.fork (leaf 105015642808487) (leaf 1138976170883411369896697168012)) (leaf 4587989)) (.fork (.fork (leaf 641) (leaf 69823216607263)) (leaf 1064700371882245078263190896686))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 134702322573365)) (.fork (leaf 4555201) (leaf 4243805))) (.fork (.fork (leaf 44964896879) (leaf 50064736314)) (leaf 1049843277800734667185996464168))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 112706183602245)) (leaf 411427365627)) (.fork (.fork (leaf 50601672770) (leaf 990414902064898750246649167888)) (leaf 4538755)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 950815326183454880137596502112)) (leaf 4424165)) (.fork (.fork (leaf 141304224751841) (leaf 4440571)) (leaf 125909315919971))) (.fork (.fork (.fork (leaf 4587983) (leaf 135805324288227)) (leaf 58384685)) (.fork (.fork (leaf 128108608643271) (leaf 29139004465157)) (leaf 136903761928345))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 17 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)) (by decide +kernel))⟩,(incC false 14 29 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 29 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩,(incC false 18 36 7 (by decide +kernel))⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 51140685)) (.fork (leaf 4424129) (leaf 105015105872015))) (.fork (.fork (leaf 4538769) (leaf 1109252612881106658073752371264)) (leaf 473443525411))) (.fork (.fork (.fork (leaf 119310502125765) (leaf 226)) (leaf 47235773)) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 69826975031351)) (leaf 50944053)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 4260119)) (leaf 1129071441495703231432567619656)) (.fork (.fork (leaf 4292909) (leaf 119311307448473)) (leaf 31339772813337))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 4211043)) (leaf 40134925950983)) (.fork (.fork (leaf 464449839883) (leaf 53762445)) (leaf 415857091337))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 4456873)) (.fork (leaf 85214231748619) (leaf 841863304062557166928214392852))) (.fork (.fork (leaf 42682916941) (leaf 88520954912905)) (leaf 112707257376845))) (.fork (.fork (.fork (leaf 470893077275) (leaf 4571565)) (leaf 123710025179351)) (.fork (.fork (leaf 45636067449) (leaf 69825364418639)) (leaf 742796666782183246296282071052)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 55810695)) (leaf 1010224360840251973481320841240)) (.fork (.fork (leaf 58203051) (leaf 469148033815)) (leaf 51541311568))) (.fork (.fork (.fork (leaf 53926305) (leaf 2698708711537573147103288501221146424141955106)) (leaf 822024830477183337389646970892)) (.fork (.fork (leaf 445388595929) (leaf 70927023824991)) (leaf 141304224768245))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(monoC false 23 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(incC true 28 56 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(incC false 2 5 1 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)) (by decide +kernel))⟩,(monoC false 22 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 6 (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(incC false 21 43 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (missingC h 39 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (leavePort h 48 (sub (by decide)) [50, 51, 53, 57, 33, 17, 114, 115, 117, 121, 97, 81] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 9 19 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 110512261177481)) (.fork (leaf 58399683) (leaf 110512261243017))) (.fork (.fork (leaf 4571523) (leaf 478275953455)) (leaf 423374201629))) (.fork (.fork (.fork (leaf 123709085524113) (leaf 4538829)) (leaf 49305453)) (.fork (.fork (leaf 132506789404841) (leaf 4424089)) (leaf 767577834835439091427274276886)))) (.fork (.fork (.fork (.fork (leaf 49616787) (leaf 1228113899115955198964373520496)) (leaf 665)) (.fork (.fork (leaf 4424177) (leaf 1143928535577249675704961974350)) (leaf 119309428007063))) (.fork (.fork (.fork (leaf 4292893) (leaf 118210990497927)) (leaf 45501833335)) (.fork (.fork (leaf 4235779) (leaf 57219891)) (leaf 69825498701855))))) (.fork (.fork (.fork (.fork (.fork (leaf 1030024147065341137164166103072) (leaf 106115288703145)) (.fork (leaf 50026437) (leaf 106115288703129))) (.fork (.fork (leaf 52617515) (leaf 409682322167)) (leaf 47601309))) (.fork (.fork (.fork (leaf 402433680099) (leaf 50467438656)) (leaf 54876693)) (.fork (.fork (leaf 58384725) (leaf 577)) (leaf 85221614641283)))) (.fork (.fork (.fork (.fork (leaf 4260183) (leaf 41743278143)) (leaf 4424161)) (.fork (.fork (leaf 4571573) (leaf 46574649350)) (leaf 67626341195803))) (.fork (.fork (.fork (leaf 51681423) (leaf 132506252353741)) (leaf 4325661)) (.fork (.fork (leaf 4309329) (leaf 22541666164741)) (leaf 66524279119913))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(incC false 26 53 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩,(monoC false 13 6 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC false 15 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 92, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(monoC true 25 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩,⟨(monoC false 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 20 false (by decide)),(incC false 17 34 5 (by decide +kernel))⟩,(monoC false 4 1 (by decide))⟩⟩,⟨⟨⟨(incC false 12 24 6 (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(endC h 41 true (by decide)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 1 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59929625501773) (leaf 140200551833775)) (.fork (leaf 1030033819615609698666218127392) (leaf 4260113))) (.fork (.fork (leaf 4571561) (leaf 1238016210762704572061983604852)) (leaf 85214231765019))) (.fork (.fork (.fork (leaf 601) (leaf 56744697)) (leaf 4506061)) (.fork (.fork (leaf 52254933) (leaf 70927023808609)) (leaf 123709622067353)))) (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 54548973)) (leaf 437603017411)) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 66524279136309)) (leaf 69827243728959))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 68725987057749)) (leaf 43432789811215)) (.fork (.fork (leaf 57613155) (leaf 4268551)) (leaf 460288582399))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 390084141765)) (.fork (leaf 4325725) (leaf 56924943))) (.fork (.fork (leaf 846815668756404478286534066198) (leaf 4374837)) (leaf 4596271))) (.fork (.fork (.fork (leaf 455724622579) (leaf 51337317)) (leaf 53332690001951)) (.fork (.fork (leaf 112713566101581) (leaf 72018481422339)) (leaf 57731139264581)))) (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 54319569)) (leaf 434515632827)) (.fork (.fork (leaf 461496689413) (leaf 454113813233)) (leaf 132505178595473))) (.fork (.fork (.fork (leaf 118211661586583) (leaf 53385567)) (leaf 121510330736837)) (.fork (.fork (leaf 68727597867061) (leaf 737863646672391243276268879882)) (leaf 46732801155093))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(monoC true 22 9 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)) (by decide +kernel)),(monoC true 10 7 (by decide))⟩,(incC true 4 8 4 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 7 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(incC false 4 9 2 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(monoC false 24 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 75] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 757673105447744466510940487698)) (.fork (leaf 16079734143533146123) (leaf 141303419248833))) (.fork (.fork (leaf 48453926946) (leaf 132506789388489)) (leaf 114912858317001))) (.fork (.fork (.fork (leaf 50223069) (leaf 51132995575837)) (leaf 4407703)) (.fork (.fork (leaf 48895803) (leaf 1242968575382764907675556167798)) (leaf 39033669476355)))) (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 51129237069837)) (leaf 69827243729007)) (.fork (.fork (leaf 424985010975) (leaf 4522453)) (leaf 402299445987))) (.fork (.fork (.fork (leaf 54696447) (leaf 66524816023605)) (leaf 846815667870933741150711365654)) (.fork (.fork (leaf 52232641437767) (leaf 4366867)) (leaf 467805692693))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 1030033819615609698666218192928)) (.fork (leaf 4243835) (leaf 473711993635))) (.fork (.fork (leaf 136901614280873) (leaf 411293131515)) (leaf 50010051))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 53328528793617)) (leaf 140204578857083)) (.fork (.fork (leaf 688339998553290462583100424198) (leaf 1109271653573455062323789299776)) (leaf 38655893521)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 141304224751857)) (leaf 50370543)) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 103915728511021)) (leaf 463241732871))) (.fork (.fork (.fork (leaf 141302345441441) (leaf 4391293)) (leaf 114912724066449)) (.fork (.fork (leaf 413172409089) (leaf 120406926254107)) (leaf 4555265))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 18 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 11 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel))⟩,⟨⟨(incC false 27 54 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(incC false 12 24 5 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [35, 39, 43, 47] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(incC false 18 36 6 (by decide +kernel))⟩,(monoC false 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩,(monoC false 19 5 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 128, 80] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(incC false 19 39 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 66526963769431)) (.fork (leaf 56908557) (leaf 127005338427527))) (.fork (.fork (leaf 55531042021381) (leaf 47596229)) (leaf 53332689952847))) (.fork (.fork (.fork (leaf 51304545) (leaf 1247918824308831417896466317432)) (leaf 52229017165851)) (.fork (.fork (leaf 48051224604) (leaf 85221748859011)) (leaf 476799378221)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 4243757)) (leaf 80823433846787)) (.fork (.fork (leaf 130303739125805) (leaf 1267728283084220674327277469824)) (leaf 1084509830362490931463398277174))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 56695539)) (leaf 4530727)) (.fork (.fork (leaf 4456905) (leaf 643)) (leaf 4522493))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 409816556279)) (.fork (leaf 4432411) (leaf 140204577906811))) (.fork (.fork (leaf 55614063) (leaf 1163730740281207899548793618518)) (leaf 91819355463811))) (.fork (.fork (.fork (leaf 48682785) (leaf 4571553)) (leaf 57088803)) (.fork (.fork (leaf 128107132035271) (leaf 23641312026627)) (leaf 58384727)))) (.fork (.fork (.fork (.fork (leaf 4260207) (leaf 54628696190)) (leaf 421897626393)) (.fork (.fork (leaf 4489679) (leaf 67627817787491)) (leaf 4268551))) (.fork (.fork (.fork (leaf 4407775) (leaf 4522393)) (leaf 67627683438675)) (.fork (.fork (leaf 4538777) (leaf 34637770743847)) (leaf 58384695))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(incC false 4 9 1 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 24 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(incC false 17 34 6 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 10 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(endC h 42 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,(incC false 25 51 8 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(endC h 26 true (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 48502539)) (.fork (leaf 122609976533143) (leaf 48497367))) (.fork (.fork (leaf 140203773452463) (leaf 85214097530899)) (leaf 140200686117039))) (.fork (.fork (.fork (leaf 154) (leaf 139104933028021)) (leaf 141304358985975)) (.fork (.fork (leaf 647) (leaf 2163392811492445440261135065858036871672676356)) (leaf 35736342700049)))) (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 1267728283084220669928156954752)) (leaf 141302345244833)) (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 76424849481731)) (leaf 871577492225609516479488393296))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 43433863553039)) (leaf 1143928535060736335292688089166)) (.fork (.fork (leaf 693292364427837485998026178580) (leaf 51484791)) (leaf 4473223))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 442032743119)) (.fork (leaf 130) (leaf 53975463))) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 841863304062557166928214507588)) (leaf 30238650343447))) (.fork (.fork (.fork (leaf 475054334761) (leaf 69825498701903)) (leaf 408474215157)) (.fork (.fork (leaf 95115071037453) (leaf 4407755)) (leaf 123705863905425)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 53328528777233)) (leaf 72019286728707)) (.fork (.fork (leaf 53205321) (leaf 4325753)) (leaf 51894441))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 95118829920301)) (leaf 133605897429091)) (.fork (.fork (leaf 47834326425623) (leaf 4465183)) (leaf 61028197523471))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(monoC false 9 1 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 75] (by decide)) (by decide +kernel)),(incC false 9 18 1 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(monoC false 25 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 29 59 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩,(incC false 16 33 7 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(monoC false 27 10 (by decide))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 57, 113, 121] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [41, 35, 11] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [35, 55, 7] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 931005867666333557036501631032)) (.fork (leaf 583) (leaf 54499815))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 762606125262424593148619816980)) (leaf 653))) (.fork (.fork (.fork (leaf 47961801) (leaf 54893079)) (leaf 68725718556749)) (.fork (.fork (leaf 4440475) (leaf 136904835915945)) (leaf 4506063)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 136905775554793)) (leaf 106114751783085)) (.fork (.fork (leaf 54663675) (leaf 4489713)) (leaf 807196751205625974773244248070))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 52058301)) (leaf 114912455172233)) (.fork (.fork (leaf 4522497) (leaf 50780193)) (leaf 1143928535577249675705230868622))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 1193447346517305449837751713954)) (.fork (leaf 47797941) (leaf 4407779))) (.fork (.fork (leaf 50599947) (leaf 4489711)) (leaf 452368769771))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 96216999387271)) (leaf 965653078595662189055595044870)) (.fork (.fork (leaf 141304358969569) (leaf 68727732084829)) (leaf 4309291)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 96218744414351)) (leaf 39033266823171)) (.fork (.fork (leaf 70927023349823) (leaf 767577834835439091427274276902)) (leaf 72018749874179))) (.fork (.fork (.fork (leaf 4571543) (leaf 4489647)) (leaf 629)) (.fork (.fork (leaf 141303956250817) (leaf 836910939368709853920291733522)) (leaf 133606032564323))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 6 1 (by decide)),(monoC true 12 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 51, 3, 99] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(monoC false 28 9 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(monoC false 21 8 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,⟨(monoC false 5 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 20 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 2 (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 18143888236557)) (.fork (leaf 655) (leaf 51129505521691))) (.fork (.fork (leaf 4424185) (leaf 43891023967)) (leaf 58383297))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 52238547)) (leaf 645)) (.fork (.fork (leaf 4473267) (leaf 105015105904783)) (leaf 119311441764553)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 463107498759)) (leaf 455456154355)) (.fork (.fork (leaf 130307497500845) (leaf 127008828350631)) (leaf 473980461859))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 4555249)) (leaf 127008023060679)) (.fork (.fork (leaf 128106594902153) (leaf 4260135)) (leaf 26941189365777))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 39192829977)) (.fork (leaf 55530505150469) (leaf 4227381))) (.fork (.fork (leaf 4588021) (leaf 85222151577731)) (leaf 841863303177095435342177665044))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 131404458745903)) (leaf 134705812644067)) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 137996964618331)) (leaf 132507191861423)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 901291679798411096616602468428)) (leaf 24740152582149)) (.fork (.fork (leaf 422031860505) (leaf 412903940865)) (leaf 792339655980340863884071403552))) (.fork (.fork (.fork (leaf 405118362349) (leaf 42280214599)) (leaf 4522491)) (.fork (.fork (leaf 631) (leaf 47380054034)) (leaf 52074687))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(monoC false 29 9 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(incC false 25 51 9 (by decide +kernel)),(incC false 19 39 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC false 14 29 4 (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(monoC false 28 10 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 4227433)) (.fork (leaf 48856629288) (leaf 70926889590881))) (.fork (.fork (leaf 134702591025205) (leaf 48722395174)) (leaf 99513654485013))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 4473299)) (leaf 1015176725534081272640691126410)) (.fork (.fork (leaf 4292907) (leaf 827006209981051255601953849414)) (leaf 15976151900248694787)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 4440469)) (leaf 56531679)) (.fork (.fork (leaf 51407077454) (leaf 425119245087)) (leaf 1138976170883411369896696709196))) (.fork (.fork (.fork (leaf 57285435) (leaf 127008962797667)) (leaf 53332555767885)) (.fork (.fork (leaf 4325697) (leaf 69827109511223)) (leaf 4211015))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 437737251523)) (.fork (leaf 4358505) (leaf 4473257))) (.fork (.fork (leaf 140202833862871) (leaf 44531361898505)) (leaf 70926889394241))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 4465183)) (leaf 51320931)) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 53025075)) (leaf 50735906884)))) (.fork (.fork (.fork (.fork (leaf 47514288148) (leaf 43354087511)) (leaf 139100905971885)) (.fork (.fork (leaf 131403384971431) (leaf 136903762043093)) (leaf 4522389))) (.fork (.fork (.fork (leaf 400822870753) (leaf 123709085573325)) (leaf 4456879)) (.fork (.fork (leaf 931005867408065628105368862776) (leaf 52480950366)) (leaf 70927023825007))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (missingC h 18 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(incC false 27 54 10 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(monoC false 24 8 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (missingC h 33 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 9 (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC false 11 23 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (missingC h 46 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a2e54e87e50c9a39f46ee8ddb1bae1b0c2958e8b1c5e30e47198ddd1bb60bec0f28e7b10660f6471b8541072a10dc34f8577063a05ec7434e8b870a0124248831d072a05ec744cd151cab126c72a82709d0f17f41384e7d94e2376c73e4e85861e23fc6e28dc914ed3a0e39b85949d030b541384e7f94e239f657d82709cf738bc61c8d3b1a6e0bec0f288331c6939e65dd8e778d7a302273acc9d056139ce72e80dd109e1da2738c7150d8614ac68a804909220c741ca817b1bb239be2fe82709cdb2d1c3ab833a9cd72dfc7358c83190a2b1c2e8809d0ae139ae7168a6b0256255404e8ac719121742734ce2f18720bec0f288331c75399e72e863501ba399c65e83369ccf1f2451087689ccb121c01e8989033237f41f44e638f9239761408e6193ce0b3c5bf8e5f1cc232146448e5c9cc339841b188cd13ce0f8c1678bdf013a35942e84e61825615c45358e2d19062b1c6af8d610ba22f7c3c883e31199397e6438c8b1cbb30a47168ac71cb725545354e5999d62f9a72bc385092214aa72ac5fd12b9394e15589469c9f393c2914e5194e21c5457d895d1c8d393e62780410e9239363b48cbd066d392e27385d09c9306fc2bb87970bfa391e24d8dd304e13916168807c9c872df471f4e418f1238fe47285009c7b1da465e83369c77383c7098e398a2634cc47b4e379a6a34e471ac5131c1a23da719cba51c632c6c717cc39080d38b641486dc9c5720e432e4e29881a1972713cb230cb9389639c865c9c4723c432e4e218a1e197270fc04d0cb938765fa865c9c371fec32e4e198572197270bc65d16d6089270ac65d069a0892709c65d0aae0892708c65d14a20892707c65d04560892706c65d08aa0892705c65d0a5224ea704c65d01c624ea703c65d178624ea702c65d0fa224ea701c6d50ef1380614f87789bff22743bc4dfd897a1de26fdc0770ef137e661187789bef2a7c49d4df58d6224ea6f9c275127537c624e893a9bdf015c49d4ded980224ea6f5c801127537a61ed893a9bcf276c49d4de58bd624ea6f1c55f1275378608e893a9bbf21bc49d4ddd927629042aa4ddb92760ce42aa4dd9927624b42aa4dd792762f8c2aa4dd592761fbc2aa4dd3927626fc2aa4dd18cba09140874dcf8cba11b40874dcd8cba00840874dcb8cba31840874dc9927625142274dc7927615742274dc5927604642274dc3927629642274dc1972a1de26dfc3ab0ef136f64d287789b7716f43bc4db982fa1de26dbcab30ef136d636287789b670a2c3bc4db1911a1de26d7c4af0ef136b603587789b57124c3bc4da98ef2012c1a44da78ef22fcc1a44da58ef21fe41a44da38ef20f341a44da18ef2273c1a44d9f8ef217741a44d9d8ef2067c1a44d9b8ef22b5c1a44d998ef21bc41a44d978ef20adc1a44d958ef222d41a44d938ef213441a44d918ef2022c1a44d8f8ef22da41a44d8d8a7e043a6c5c10f17ae29326c4c10f077229326c3c10f1292113a6c2c10f0ac2113a6c1c10f023e113a6c0c10f14be113a6bfc4210ef135f62278633021d35ee22781f9021d35e62278b37021d35de2278747021d35d6094844e9ae729a42274d718cee113a6b7c023089d35b6431844e9ad728c42274d69889e2af40004d67889e0a540004d65889e12dc0004d63889e01c40004d61889e206c0004d5f889e0fc40004d5d8b3a08926adc15b0449356635382249aaf09b41124d55892e08926a9c051044935465fd82249a9f1ffc1124d4d87aa08926a5c08f044935265b782249a8f0d4c1124d45928208926a1c22518ee19726a0c22510ea197269fc445044934f61128b5f0cb934ee11283410cb934e6112854d0cb934de1128beb0cb934d611283c30cb934ce11289c90cb934c611289e90aa934be11285f70aa934b611281bb0aa934ae1128af70aa934a627c83489a4f02cc1a44d2597220d22691cb590aa934863b385549a3f0cd42aa4d1d9252155268dc5550b9e24ea68cc5550db624ea68bc2a70aa934562aa82eb1275344e112817f149934461128ab51499343e11286c714993436112828d1499342e62683489a131c741a44d0791b20d22682c4f50691340e3cf83489a030dc41a44cff92c60d2267ec349011a1de267dc34916da1de267cc77b069133de1a4834f0ef133d61a48a530ef133ce1a486610ef133c61a4822d0ef133be1a480090ef133b61a48c750ef133ae1a481050ef133a6292834899cf19145264ce584162932671cb4d149933861948a4c99bf14dc5264cdd81e6293266dc7e11499336644b8a4c99af01cc5264cd5983e2932669c81f149933461fa8a4c999f1e845264ccd949a25a40874ccb949a04e40874cc9949a1a0c0874cc7949a11ec0874cc5949a00bc0874cc3949a310c0874cc1949a10540874cbf949a283c0874cbd949a189c0874cbb949a172c0004cb9949a063c0004cb7949a1b640004cb586920f743bc4cb3835e0d22658cae9069132be3818348995b0b141a44cab91860d22654c4df0691329e0008b771499329600087851499328e000835d1499328638b8000993f13bc0004c9d814e000264dcb89000132663cc8000992f20d40004c9588120002649ca09000132460008a8f089d323e00086a1089d323600089cd089d322e0008ad5089d322600086ef089d321e00084cf089d32160008089089d320e0008b67089d) (ReplayFast.packedGroup 6 0x2dcc26c8bed06aa0032817c6c3153940b66eb902b86b6085c35988c11fc1409e80e866f14b540a668d8e8d0ea234544db8b55205226dc5aa824d1a363a343a88d1505aa409c54e5029953a09c48138dd311a604c424d50278d86222472889111fef193442c8bd90b2a0f647088e151fed409625c832717a20ed414b875d0b422ec46f68e2711d211c4201844914dd408e6418f390285408635c8d0b158222dc80fc299170a33e280ec76d17ca0abc41685031cc5406e6148ac6a0333da42c688e7185e1b940818b5d0242230413b86b30e02252c32a8547032e0204396837d109e2eec35e8fbb15e6397c5ef8c09059e3ed41ad50178c82089a80ac75f0289404e7e690119f223082807c97f076d40362628946a00336c46bf8dd11b964002805c4191bf23bb468c8c290be206643be83e9012a308460b8f2b1eaa01540d48ea3002616fc75f8c7aa0133f1c7f2500788922aba802c5b702f13ede6bf8fb6a0073ea436050018fe61afc7cc82189fff3b6c51e4ffd9dd608827fdc221087d3fe66ed82709fef144c47b8f6b0e6d3fd6462819502b13fce1748ff194b608d44a58a449fdf350426a4fed8fca193453888d311122f1462b85951fd623dc7b58f730e6e1c5428985771c2210dc2a083d89fd7383470a851307b238bc2a08385086e12442bb852b0d861c527f4ceed1bae10ec43683b3179e26b43518ee51aee35ec6d54fe790e608d27f2c067131135b632d8d6d06893f8e6858e9f17920a627f0ce670b1a239c61786e502062d740908a5a9fbf3df45ef4fdd977618d42c68fdb91ce296c61781210dca2d740814fd99abe17427ebc6bd12060cda7eacc2f0dca040c5ae8fd38242296a7e8c96f059a1cd46bf8eed08321fcc7e482209f173e2c63f4fcf9eae15b419b80551a163a7c46782989f9b3d441ac8abb1dce068a7e5c43f1dd63c4c0f683449f9311447d882189f8f3eb45574fc588ee112a7e1c45b1f8306545654fbf9dfa2a527decafd0ebe3042725cf191495397e6468e4b1cbd3eee21188090d7a2eec481884f1c793ee639a8a4a9f6f1fcc10c4fb59ac6359c7354fb39dd636aa7d8cb4b04753ebe6bf8e030ada0f044cd4fad889231fa7d5cdb11afe371c6e18b5b1f322ab27d4c97f17793e9e78f84e9119e251c3b2860100a93e9654a8f2101a13e8e0bc85b70dc13e864388f9f88ee14127cec6b91c7d3e6e5a5845a9f332ef44bf8c709f2f19043364f958fe6266a7c9c9511c7d3e461db8f8f92fe09aa7c6c7e31f17112400b4f898eca3e1e63f8f85889231a2739cd691ace2f7c6468cc51cbe174473984e71c7a2bcc4278f8110113e0e02d88c1042e3a1c2c688e7185e1b940818b5d0242296a73cccbd197e1da45ef884f1cf13e065dd86bc9eff397431a858d042d3df660482ce9cc7085c54181fb1cc53dee6eb8ddb093609c457d81309ef3144c1ca8e2f1eef0e142484f759ed623da72acdd71bb639527b9c2fb070a124429586c315393dc62ca87370a253dbe13b80d3143229f44718c2517b2193438a8e7d0aee10dc2a084bf0e52160c42288fb02ce0d6a7b6ccbf197a36246c5876917be39ac1678c090d7a2eec427837d042d3dae61c88329c5f38bc0f24e319c6203127b4ca211cc5397606e8e5c9cc32aac7304f6790522c3a71fc2ed1c7d3d9605e8b989ec71eac1bd4f6192da161a7afc69104b53d76243803c9eb7312c4254f59883e287a7abc62f03e93d5659a87449ea70c3c47f4f518a3e03627a7cbb70f893d361cd89949e9716ac0b64f49894201727a3cc0510093d161ef89de9e8717bc0d84f4195da1c1279fc2c9118d3cf6271809a9e77049c5324f398ce6090a79bc46900393cd662e885e9e6710bc5164f31968e1d5a797c32312313cb629880ec9e5718e47214f298402390a793cb411c853c963a68e429e470c647214f21921e390a78fce4309fe1de26e0cdc11c853c763468e429e37095c7214f198906390a78bc0391c853c566238e429e27211c7214f11883a390a787ca1d1c853c363168e429e1707c47214f0986be390a783ce43129a3902782ce430aca3902781ce4302463902780ce4314c6390277fce430ce2390277ece43047e390277dce4308ca390277cce430032390277bce4318b2390277ace4310b63902779ce4308563902778ce4314563902777ce430c7a3902776ce4311d61de2775ce430a121de2774c829012d3b9e3c08e429dcb20a42e2844e9dc722147204ee18952390276fc0611c813b766068e409db720347204ed987ce390276bce41007e0d22685cd0b1c813b56720884d06913b4e5dc8e409da31f1c7204ecf873a3902766c9971c813b2e2d68e409d9305bc7204ec7954e3902762c6bb1c813b0e13e8e409d83128c7204ebf9c8621847204ebd9c8610c47204ebb945e390275cce410c7e390a75bce410eb2390a75ace411236390a759ce430a663902758ce4101de390a757ce41179a390a756ce410fb2390a755ce411832390a754ce4106260d22753ce41120a0d22674cce91c813a9672083331c853a8e2a18e409d4303ec7204e9f97b6390274ec7e71c813a6e1de8e409d3326e47204e97976e1f140844e958f8618ac34482e7157606a2749c98d06b53a4600b8e8f8892182a746ce331c5e30e4024869f070a0e5417d81e5106638da743ce631cba18d451080dd1c79)) (q (ReplayFast.packedGroup 6 0x1dfc29d832b0c8e0094097879505a6018c2da874b10a63c043de8bd1112a0fcc058857f10762ca45d78f0515c61aa437c855b088e2fb4456905d023636ac30d8ef9174219a284dc989213636646cd8d9d1b3e36b46d78653023626f40b0843f128e14ec60e832b11ba191c4b38025025e1e540de84ab133a0c5c429897303be133482f8e6305ea30bc372810316ba08f41618cc30d66034c50c8a7d11c6309483082171d1a1d4481787150aee10dc07c82a103a60de401b8743131a17b48338a5aa0bf0d6c6e18dc51b8e37246ee82170efe2dcc26c8ae31d1a3f843fa88770ea22b9c2ad902f1ede1be41ec86a91b9a2ebc5ff84791651426e7318c0f02ee32146758be7067e14343f48ea7192a342c5e48917190624c45d388bb1e6632f464383571286024482d8d171a3233b464b8549070e10f47a980c70ee2330c74b897d07da3d5446a8edb147a3d747638f630ede0bf433187551a7e350c79e82470866190c193819316a23d5c796801109e2242c0e085ff13de28941d98bcf0a6a112c24a855908063c14571909b1dee3be477d8efd0236194c7fd80ff0f7a0f4c17a8a3717a206a46178025112a1b9409789f502061e5446e8b5d037a259c11e84ab005a13744ce81eb167a1444021815d0f62069430d88ad20620d6c24f87c30c561a241738c2520c23a341ca87330ea240bc38a8577042e417c46082c31fba394c7308f151255426e73189ef0a6a100c0e083b31366112c6428ceb17ce1dbc17e866319861d5469f8d43122e2f2479686690eea0e0421f82f5185e1b940818b5d2136418c612906120ca321c48b8c8519d62f9c19f850d0ee2330c74b85ff179e15647828ae3048e10cc32183270fbe1b3c40e872306ea1a040f5851102ba1cc404389ef0a6a100c3b782fd0cc61d5469f8d4316a22f246768d0b192e3cb48308e8d072a1ccc3a8902f0e2a15dc84e89ef0a6a100c74683950e661d445d8902f0eba1c544d78577112a0fcc058857f18821cec1c684991172417c1ad8dc31b8a371c3bf8b7309b20f1452b8a46a13b417c0b0835b1b4e256457a880b1b8a046c26c86fb0efe2dcc0ef85e5099a156c43b87f4a0cb3a341ca873317fe1d446e6902f07b21c545ec85770c9a417c832509b9182048452d50998c82208284bcd891b1638442898a9d1c5e0e14248891111120b541389095963230dc21f8e6b21120b3a849c05b0f8618ac3448dc31b92376c6ee8271153a3a341ca8751205e39f4326908d184a4246173906303520edc5e7826b211f2fe478387fca11b26dc5ec8b5507b2093470882d50a2622247178f771221422e6e28dc31bfa41a473e8a3900aa271c0338aaf0a6a1f8c14d50899cf2296c1be87830c2a110c2649087925e270a842cd0b0e022b9c7298f131e2a24ac841ce61210310fc83fcbbb0c6a1634588907d810241ee52d9079832e41de4a586550a8d41d665e876914b63da4839c94b0b1a195458890718a8e065c040506f88ee0702836cdfd11f621142c181990c1a019c0d48aaf20d70d6429a87e3184141a670885131caf2a747178e570d853f567ea82f4a0cf32f44a586550a8e065c0408769162216347b450659cfa0d6a831c05b0f8618ac34488e305ce29f40d48a1901a61acc1ad83591b8a12ea830cdd91c2e39a41ec838517b201243268751205e39fa82fc437136e2d5412681c1076626cc66186b301a6286453e905f13de14d41cc85ff179e1f746c48d8b1c22144c54e8e2f070a1244488888905aa09c46ed816307223b9282fc3d917b2150443484bf00aa2c240d48acd06b2308282ecf1f1b820a3a782cd871b92373c704822e9e033c047828daaa0b73d4c4988ba7018e15241c383ed18be34ac6978d311d7625f476390599eaa235281ac13116a940de6fe843701f20a840e98379006e1d0c6618dd71dda0d6c4c686b3035a034c50c8a7d11c630944db903714e2415c1ec8bd90a8221a481a4ff79a2a346c746831d208a392466189b720522d540988ff7136e2d540988dfd1b6610dc07c82a103a60de401b87431986263435981ad01a6286453e905707b22f642a0864d10d212fc4ae8055161217f44e381a904e214f46f58df71fca2abc1ac84b50a6a1f8c25d4ff786b6376c1388a9d0bfa2bec361895d1fee14aa82bcd891b16384470a8a5b0a2623dc54e87831ed6110c39b892f0b2a270c42c84c90a561b0c57d8271163230dc21f8e6b0c2a0b3c1be8e78a0ab3d74595505391c629f450c80d31fc22304359835b1ace35a48205051838211dc143504f997a1da452d8f6902421634826cb5d2097239c08186e5185d41263268bd8a08f2574326504582f62a72821c1c108ee10ea820ccbd0ed2406452d503f84ca36aa81eca010a0e28dc012812f0f2a06f4255899d167a1a5c0a380c303fe10041d1811b050a36942fc89bd170614ec2ba832b08de219a81dc71300c616d43a58d311a56342c7838ef31dfe1ef422e811b17a2123444a87b107e6186c05888ad0afe20ec5948baf04de40e4159840101861a5c59e899d095606f43ca812f004a191c195853b137a302c1b381b90efe136437d8bed0bca156c223503983321df437d877f0bca153c08b8c78a06f034c50c8a7d1dda37f43268a390fca40d602a84bf138e2c240d480931e56285c25a9033812a308480788bca063370c6e28dc70efe) (q (ReplayFast.packedGroup 6 0x3bac7898344a05b31bc4d68d891b163b9461b8ddea0ab2a5477e8344a0b70ea453f875513022d446428ceb17ce24c45d38b9f10aa1dbc17e866319063cbc65e8a1b0a323ccc45d89a3190e250c811835701223d4c7a5833f0a1a1fa43b880c70a920e1c21e83ed0326245c5e48f5719da342c66182550d161f4c64a8c971e5a3a9c82d83a914fe1d544c08c8519d62f9c4988ba7173e1dbc17e866319063cbc65e8a1b0a323ccc45d89a3190e250c81183571e9615241c3883f18be245c5e48d0b19861a2c3e98c951d4e2dec5e089d11a7e34546958d311d763b1c82a902d042e409410b8d151a363a3418e90451c923cb46f1903709363fdc61290529bc723047f05025931240a461288e31fc229f44608a1901a61acc1ad8d671ad24102816ca3f190a33ac5f3876f05fa198c66187551a7e320c4988ba711763ccc65e8c8706ae32546988ea71a1615241c38c5f1a563aec7638f3d048e10cc3218327179233b48168db31bfa00440b090251bc637f46d98c8519d62f9c3b782fd0cc6330c69f8d151a363a3418e90451c9226dc8148b55026240ec4698dfd1b6633ac7088e150a2623dc54e8f6b11121cdc5e28595145221644bc852b01a21b0c7288afb147209c402a853d0a2a271c27890511fc940ee1ec8bd90c9a21a44ae80550bfa271c138853d09e2070447c83b3050e3f926f1cc2520a6085a812cdfd1a3634c46958d1516a2342c64a8c9719263a9c24d8dd71dda194c81287df0d9e307405882df07e61ab444a8de317a21ef2812c57f10762ca45d7826f204a358468d8eed1bfa34c45a88d0b207603fc81c82b3207a117477780e91c5214b460583b3207d38a66b08eed1a62346c68a8ef501d214b41d984db142e0252812d03b207203fc159903d08ba361477780e90a5a1d4c1d9832504ca24746d58d771dc940b66418c8519d62f9c4988ba711763ccc65e8c8706ae32543b782fd0cc6330c3aa8d3f1a623a9c6858549070e317c6958ebb1d823af468d8d15128602447a98f3d048e10cc3218b51122e2f246768c9719263cb44c4902d064e1f7c3678d9d1b4236946d48c0b06ce06e40088653023605843bf84d90df61c4c60e806311ba16d44b3874b005a214c0f589730a22077c54c84cd07ae1fd41aa865718f2295c2a78adf0566014c200838d01861cec2098137171e181c81287bd1dea3c1c22e80ff0d2e28dc59e8025133a04bc25581bd0f2940b64de853b065640a461288e314fa2864069902d11c629f450c80d31906358c10b835b0d6623047ee8e611256409c26e82c3093e251c3e18e951b5e18ac34482e703523b9c05b8b070766254c0e0824b0ade0b5c27883911c5211c2816d02d093640ac7468751205e034c3238025025e1e5419387df0d9e2074391837504a218941818d0b192a325c57d813116aa40746858ea71e0e3bcc77f8f030f7a117408d8653204a06f40e384ab016226742bf83171076123459487b1175e186c13788ad034a40c41ad86b311823f8410b501d81fe219c237857517062be4255899d203a034c13b8dc9042e2b8c7f0898511822b9c02d89470f8637046d7862b023600443448b3d0172010c41187b1031a186c10988ad00aa40c456683d70df540761ad901d19861acc4608a610caa151c0cb80810e5a3db41ec83bb104602e4344862b0f86127c26e866f14b540ae1388ddb2055416e59f8f5f20b63a5c69f897d1ab6353c7aa8d1711aa34647b18edb1d8e28f45648f5d2136085c7f088c11e02085c7f088c1122e36cc6fe8d991bfa36cc10b8c8519d62f9c19f850d0fd2345c3b782fd0cc6330c3aa8d3f1a8615241c38193122e2f247ab89b71f7e37f46d98fe11182245c5e48f5719861acc0698a1914fa366c7028e091c2e39a454e83d9070a2f647388577086e21a42a08055097e271c584806703521b045e7826b06b22fe26cdcdb31fc2245c3aa8cc31d1a0e5418e9045037e0da46338d9b210a059c83682a101f20cc421b83d90aee41a438a4d9b9bfa36cc48b875519d6366c6d9905f037e0da46338db3198632f483483d906620a8483681670e02296c4a586550a8e065c0408b110b1a3da43b4505f8e2a15dc21b80f9054241b40b3870120e9366e21f8eeb068a21ec63f8bcf0a6a1a8c55789a900ce12b44e381b920ba36aa7dfc35b1bb637741388a9d1d1a0e5418e90450bfa15dc21b80f9054241b455081ad1f7e3ed41678d6921113efe21f8eeb21160f645ec864d10d239f402a86c3138e14ac03384910d822abc1c28bcf0a6a38bc2cc8c7f0a260d1478f8afd1f7d366661290630fc614d4557819900cd3c064c4909306b61acc0698a1914fa238c61289b720c22d547468395049a1d4481787150aee10dc07c82a103a60de401b8743131a06b484b83d917b215047b7864d10d212fc3808ae7210a39fc02a8b091ca62c646fb81a9087e41fc730892b06b212ec5a1853921322e4a84dcc8519d62f9c19f850d0fd23a9c64a8d0b1792245c6418931174e22ec7998cbd190e0d5c4a1809120b6345c68c8ced192e15241c3843d1ea6031c3b88cc31d2e25f41f68f5511aa3b6c51e8f5d1d8e3d8c3b782fd0cc61d5469f8d43048e10cc32183270fbe1b3c5a88c93147e426c6768ceb1b6637f400884f102c207042ff83b3179e099414381810ab2019c2568c63138e06e427584d9137a) (ReplayFast.packedGroup 6 0x423c0ac903d1cc940fe1ec8e29207d418e1ad86b301a6286453e88e3184a407470b8e6907b20e145ec8e710c9a15dc73f88690d8601542958e2910b23d944f887b301a23b6c417502599da37f40b08db3190a33ac5f3833f0a1a1fa468b8d190ede0bf43318cc30eaa34fc6a182171fc223046418931174e22ec4d18f33197a321c1ab894301223d4c79e82470866190c4f08549070e10f45a889171eae325c75385a1204a3d7451e8ead15de3cfc05481c10bfe27bc1d98bcf0a6a12542ac80150792100c7828ae320c6377470b8e69153a0d6c1ec83850d6639c40698577143210dc81c50639bd63a9c4748bb10eba26bc14b8607171e04dc209873b0f762ff426b90531bbd40966768dfd02c232146758be7048e10cc32183270fbe168455f83f31b660cfc28687e91a2e34643b782fd0cc6330c3aa8d3f1a860ea410b8fe1190624c45d388bb13463ccc65e8c8706ae250c0488f531e7a2eb44f08549070e20fc21e8c5f16a2245c5e48f571a161f4c64a8c9719263cb475390251bfa36cc79e8f3f0ad602a475d81c10bfe347c1d98bcf0d5a0a1c48a855909ee019c782813718c606e42758ae3082613644de877f0e7614ec3dd832b17fa191c26b80250cca04bc10d8795078a0b4c043880f0e6205dc4b9890b18a611746c28e0b01d140964c18aef1eca3ab42568a3d155e14d463f8a5b204a36cc66190631bb2377470b8a9d04e20d6c1ec8de30b722d1471982629bc727b46f18166a0c73f844608dfd1b6612b455785350fc6418c61289b7050e0ecc6618e8d072a0c748168dfd095a2abc29a8c7f0d822f3c2cc828707661bcc2ec8d631bb6422c4588e191dd63c7c82a502da08a0d6c81681bf02ce378c1ec50258e7a07a481250bba176428c7468395063a4114859835b0d6641247f088c10d66034c50c8a7d11c630944db8b55049a41a438a8577086e03e415081d306f200dc3a1898d035a425c4c4504987b242742bb8715153a1b0c3a88988a17732146758be7067e14343f48d171a321dbc17e8663198634fc6a182171fc2230479e8931174e27842a48387087a33b464b8f2d1d4e42ec7ae8deb147a09c47568eb513122bbc79f86932092230402d87c30c561a246758dc31b92377454e8e8d072a1d443618e7d0c9a423461288e305ce29f40d48a19211e034c24a827707662b9c0e0824b128e11c46d780a8a0930d6c35980d3143229f44718c2520c23a341ca8751212a40bc1ec8e7f209142ee7f088c1198642ec6ee8e171cd22a741ad83d9070a1acc85090b0a17734647f088c119863a341ca90bb1986424c4c450bb86b61acc84a83d9216215dc38a8a9d0d861d444c44ff7981216c449550379a2a346c746831d208a392469c8fe11182330c8148989206e3fdc24d50b99a72330c6b38d69217234546eb849b1b92370c69c8fe11182016c3e1862b0d123fdc61282e7035242dc84750b9931240a461288e314fa28640699040a16f09ac5e78199216b0edc14d50b3998635a46ed8fb51e022f7c13882cf07b217f46048577213a09dc38090a70b6224ac74a8c2517b221a44d58054a163034c50c8a7d11c630945ec843710d2150402a84bf159a01d44d983b707662f3c089826b1e0a40ea84acfe111821acc6c48d8b1b9e41a48168715076615dc24a843701f20a840e98379006e1d0c4c681ad207612fc3f2864d212a39fa81dc0d3143240ec53e50ad9eba1cf2832c7e514724192857ccc3042e3f8446090a31d1a0c7482283951b66346402d8c87215e37c454e82710bfa15dc8568cc31ad23ed47808bdf059e0f64604909d0d7a09dc380907f087e42945ec8c251d2a24ac85385b0a15b0d6c6ef86b30cd642745a583d90eb636246c590691dca39fc39a864d087e1f948569074a15f36cc68c82171fc223046618e8d063a41140df836918ce42bc6fe8dc303323efc44c50af86b61acc8578dfd1b6640b41d982870332019a857c3d906620a8484e85770bfa09c458c843f1cce1634588808114b6065c2a3865512961c040b388fb108a160c394860d097e06a42a084b5213d42b625f870121571ca40b385832153211447d50a78a46108c1be907da0fa1cb2852ceeb1bfa19344348e7d00aa1b0c4e3852b09220e1471785131e3e2bf41f486c1155e2f3c29a859918fe4152851cddd1c2e39a454e835b07b20e14359909d214339c42bb509f8052015284ec0d3143229f44718c2517b210dc434854120cb015425f8b09096a06a282fc845097e366e39485829f7f019c6ccd0070fc53c066b48d67208241a40698e7d213728643268a7d0fca238c25f8c25161226dc0d48a39096a01527b6cdcd20d201fc73f90319472015280ecfe111821acc0698a1914fa238c6128cc31d1a0e546ef831d18de41141d985fd136615dc80e8fe111821acc0698a1914fa238c61289b720d239fc51c8055138e01d280ec3d917b221a402a89c700e940ae2488e3101a140fe5ec886900a942466e48dc300b61f0c31590910d1138a66fe89c707d20a1c0bc83b3064a07dc3708eef81b601fa81ecb4b133d40e62a08a7d097e40ee58481a906b2423a829cdeb1ac6370c6e388b10efe1364775810d0cca194c334821b0e260f14407808702ee1cc448583811449378e1b4906d18ce0cc415050258e022b9c4a589470caa151c3b481971ed202042c68b11087e)))) (q (q (ReplayFast.packedGroup 6 0x1d0c4c681ad211210fc6d68033068a3bf404a509788ee0dca7f3ca5b0f06362c6c48fe7087e1cd417c8e6b046a0b3c4398e790a8e41261be819701021cb27f3ca5b0f0632f43b48f690b1a362c6c4908916220b3c0408e6b032e10147f38546a1073f3404a892b0066420a839cb19087e399c8398a5aa14b1f9402a84bf161240ec0d4826b01262f3c1db8fb3959a0a6a85bce8d1e7235747208fa2a147034c50c8a7d20c62c246c3822f0352044c1d989b30332428a7d1c9890ea240bc73f8f6f163220c4380843f046a158c4398e670a8e1634846c19701022c42849d03f19860f6419882a111821acc85c8541097e424a85cceef208a398c6fe8db31a1610dc014857700aa17f44e38271163237ac21f906d00ce0bd40b38287185e1c0457383b30dca070408180a91d0f3fcc80650939bfa36cc0698a1914fa3ce48318b091b0e06a40cc8359053626cc3f183b30a6a24942ec81c1155e02a4033819b1bd61a144588d5f1b19390679e8e40a12b385c84a8394a1230ea46418f2f197a32144c08ceb17ce24c45d38a1b0a32325412a8c931a1615241c386d105322d4448b87551eae3f8c3b782fd0cc60cfc28687e90ee203dc063885517662784265843d07da064c6768a7f0d16268c3e98dc520723a348228a9d1e5a085c7198e7d0d861d446ee8ddb1bae330c64382710bfa257424d8d151d2e34fc1ca906907b23a2c25f8a5b212241146eb8ddb04e217f479682171c66257424d8d15190e35a45ef8fb5059e302435e90931ebe3a1c2c688e7185e1b940818ddd1b8a3ce44da90b91ab635541ca908d1b8a35a46b3904120d23e8c85b508d9d1612fc85b82770e0241fc21f82f91c8208d4522894b14b5424e7468ddb04e2321c6b48bdf1f6a0b3c60486bd153a37746eb8dc91b8a370c10b8fe11182016c3e1862b0d12342c6618c971e5a3a9c69f8d17072a356c6a7898921261d447ae902f147a39f475a864d211a309447182e714fa06a450c908f01a609ac3528277179e14d43808ae7076e2a4483f8e53053610fc6e08daf15ea06e47d95091931241146ee8d15072a376c13885fd0aee085c7da82cf1d0e16344738c2f0dca040c6438d6917be302435e8dc51fc2230479c8f4b190636cc85b82770e0241fc4a5843f148a0be411a902d167e09cc7a98b3b1c82054c6a988d51ec63b6c7638c331eba4244852908aa0ab3d4c0a9508b97b23092816cd571aba3902719cd691ace4104818c64d0fca12fc6e48dc51b86034c81d8a1904d629f45e788e3076e309414d89b7159a40c2721c72d06f9390627288c91c82060c7214de39ea6099a7d1ce7d097e19343f250399e72320c7978cbd190a26046758be712622e9c50d85191e96325412a8c931a1615241c386d1053222ec53f868b1346321c799894320b60e5c56c83cf0f9e42ea81fcc671ddf0da4829c1bf208b411418e8e8d80923a3473483849edb3b0436f4eada16215dc38a8a9d0d861d444c44f019a1636b46d7843f20ea17b44a38ec10d261b7a831c0d3207628641358a7d179e066458483b70352428e1ac829aa04b1c542bb8dfd1b661254143903b097e1f9432688691cfe015429e89c700cd3fde6c58d89135a254c2b78ee4a16f37246e190b7207542ee4d18c87122e2f243aa8f5707521f4c79682171fc2230402d90bb206e30944718a7d1432034c13b86b30e020d6c8538d691f6a42e45ef82cf1d2a3fda85dc3a9042e3f84460805b190632146758be712622e9c45d89a31e6632f46438357128602447a9833f0a1a1fa448b8bc90eaa3d5c66187d31a2e42ec6428ceb17ce0cfc28687e91a2e34646418931174e22ec4d18f33197a321c1ab8549070e20fc21e891717921d547ab8ced07521f4c64b8ea71b66004481283a9042e3f844608cc313461f4c7968c8721463a341ca831d208a42bc6f582710bfa15dc8318cc31ad23ed47808bdf059e0f64604909d0d7a09dc380907f0d0a10fa831c35b0d66034c84e8a1907b229f483488e31cfe30943269065136d40968128eb51d8e42b451e502599da37f40b08c8519d62f9c19f850d0fd2345c68c876f05fa198c66187551a7e350c10b8fe11182320c4988ba71176268c7998cbd190e0d5c4a180911ea63cf45d689e10a920e1c265843d18be2d44123891717923d5c6858c971d4e27648128df1153a09c48318f5d014613b451e86fb1d5a3b6c5778d53060a2194104891f135e22541f980b10afe20ec59480cd1eda370c6e38dc90efe13645718499057a414c33285d904360ecc1e287cb010e266c6d08da50ca6046c3898b13101e16440bb8a2512153db61ad86b301a6286453e88e3184a3db470b8e6907b22f643268e7f0d8614ac42c87b3090203427b6c9b71d1a0e546ef831d18de005482283b3179e17f426386310aee3db41ec8bd910d23bbc02a506384e22a746d98d191a86085c7f088c119861f4c79690631a86342c66187d3192a325c7968ea71bba424c7468395063a41142fe8577212230944db8b55049a0b544448bc518ae40fc2b58ebb1db640e46fe8dcd1c2241a42898e7d1c5e28e43d9805501a2271c4f883e91f4601fa81cc3d917b219344348e7d00aa1b0c714852b13e240aa81fcd191a863cf46768cc313062bbc7b28ead147a40fc6e48dc31ad2359c820906901a639f450c864d14fa1f9425f8b090352) (q (ReplayFast.packedGroup 6 0x2e7c0a18f2f197a286c28c8f4b16a23d5c7f18855176627840c98a7f0d161f4c79681c1049613c416b84711bca3cfc10b8fe11d5a3d4c139905b167e26246ab8d51218239047b7870115ce1da47b4858d11ce30bc3728e870205418e83189889aa73bb47958a172065410e0698a1914fa238c61289b71b12362c6e68dcf1c22385428988f7153a3dac39b859510b214ac3618e510c9a28e43f28055097e2c2481d81a9092a09ac1d98bcf135a074434e88a5159a01fc615848f008e3b9c05b8d731dc942e635990b89ca725fc45250859cce0d6c3948583108a23ec0b387011b6634646858c971e5a3a9c10b90bf1fc216347ae8ae711ce28f46178eb50dca2b248428e53020637047f98c1705ae410c3284df1913e167c2f44e6f9e963d4c5bd82671aaa2cfa812cdb30a7a37a4278906f204942f60698a1914fa238c7088e170a260e5454e8e2f070a085c24890bd122222244698a710c9a1f9444f89870bd142e64608fe1042d41e6380872d20f20202816cdcf205a0ecc24a903b097e1f9473f864ca05b31bc4d68e171b9e362c6c48ddf1dca261c3be8a170bd21b5c81d8a9703323084817c32517a5424e7b586c31f471cdc295859510b13ece0698a1914fa238c6128bd9086e21a42a08055097e2c247d981a8a107034c50c8a7d11c630944db864d14721f9402a84bf161240ec0d4826b179e0edc7d9c3591f6540e644488d2a12b41141ad8cc31e5a36cc85280d3143229f484a8d151a5e34e472484372072373c7088e1520c6144c47b8a9d097e3dac3f287370c9a16547288859216d40e61ec81990a8212fc58481a906b20a6c4d983b3038213c47af832d207142566618c871d2e34fc68b8d431bfa36cc6618c971e5a3a9c0698a1914fa425468c8db31b9e384470b90630a260e5454e84bf1c5e41a43f2864d14e239fc469853d111213c45e281c118ae0ecc3d99083204942561ec819920ae15dc21b90390a823d7c25f84f120c62c240e08d8703520ecc84a87cb1aee35f41ac899aa16f14ac36150a58d6623047f08216a06f36246c59036a0af411468c8dfd1b6617f4138853d153a13c473881c11c620ecc143908300cd40e67a58c83086e150425f903920c63d647048b3f21463d4c13950839eba145451e8edb01a140de82082169fa73f4c5ae5095886e150425f80d30332286453e8b0903520d6414d89b3076624946c64d759e3e2a52725ceeb1c9540e606990631432382453e819911c62c2461281a917b20d64434829b00aa26cc3f183b30a6a1bcc156807f15fa3862848d045190a26046758be7192a09546498d0b0a920e1c3688299122e1d547ab8fe3067e14343f48cc307523cb410b8fe1118242441ad86b301a6286453e88e3184a40e46fb8d75217a0f645ec864d14e209c42fe8afb0aee10dc434854100aa12fc566909506b61ca42c1884511f6059c38087d30752085c7f088c10d66034c50c8a7d1cce16344718c251e5a40dc68b8d19217e1a1421f8b110102065c2a386551296296a84ad0c1131140e68488981192a09546498d0b190a33ac5f38549070e1b4414c8b51122e1d547f19039208a0ea410b8fe111820d6c35980d3143229f44718c25192a09546498d0b190a33ac4c08be70a920e1c36882991eae330c4d187d31e5a425468a8d391c9210dc07c82a103a60de401b8743131a06b484180d3143229f44718c25136e2d546e7905714e204c43268a39214a126a841c3d917b215043268869097e01543948b090b0606a442288fb02ce1c04566835905360edc5e7826b117a41cc13885fd12ba126c7768e011e56420a84ace8d0752085c7f088c106b61acc0698a1914fa238c6128c831e5e32f4642898119d62f9c4988ba7143614647a58c9504aa324c6858549070e1b4414c8f570ede0bf4331833f0a1a1fa43b88891018e21545d989e1099610f41f6819318be33b46618a7f0d16268c3e98f2d190e3a5c69f8d171a3242541ec8bd90c9a42dc7468fe111821acc0698a1914fa238c6128cc307b22f643268f391e5e3d7c6ad8d551a9e39048498fa2a16f42dc81f8cc3042e0d6c68c909507b20cc41508fe111821acc7a58f2d190640bc6a68d571ab22cfc1398f53167640b48228437217215dc6f88e6ea05b150425f90631c12428a817ccc3042e0d6c68c909507b23f8479c8f4b1a16325464b8f2d1d4e321c641902f207e41146fe8db306620a8446086b31e96320c79e902d1c822cfc79f8d530d2609cc7a9815311aa3d8c76d8ec718663d7485885770bfa09c429e8a9d015241b473881c102ce0e141d98ae71c5e0a1c4a38513038612b2817d02f208a3f8446086b301a6286453e88e3184a330c84a83d917b23d646ae8d51212637c413885fd0aee10dc434854100aa12fc4e390631c1240746ef80a30cd63f0403f502f967e09cc7a9815311aa3b6c51e81dd1d763aac40b50b7a16e355c59f898904e61d447a9902f1d5a37ac73f50b79d1a034c50c8a7d11c630945ec864d1a32085c7a58ced192e3cb47538c83216e2cfc1398f531d5a054c7ae8fff11a943067468751205d42fe0698a1914fa2c240d48359184226cc1db83b3179e31bc135903b1c12377a85ed0bd158a40fc49350bd9b12362c6e78e171dca39ac4d6875b059e0ecc5a5844b092a136c3358ddf0efa34647768e01211e06a44fc8379006e) (ReplayFast.packedGroup 6 0x1cdc2ca8c57178a22244698a710c9a420c3f284bf113e40ec2f48495076626b44c38ee4a0a341446b38d69042e41048229051153a376c6eb9091192a09546498d0b190a33ac4c08be70a920e1c3688299122e1d547f18cc301a6286453e88e3184a26dc5aa90b31a2a34e424d8e4904e204c484e8afb07b21b0c7088e150a56144c47b88591ed63a0a859d04520a2085c7f088c100b637748488c9504aa324c6858c8519d626045f38549070e1b4414c89170eaa3f8c4d18c8721660e52828d0452122325412a8c931a163214675898117ce15241c386d10532245c3aa8fe319860d6c85c80d3143229f44718c25136e414468a8d391c9242741ec8e111c2a144c47b8a9d1ed61cdc2ca88590a561b0c728864d20c941468228f2d1e5e0ea44d1868b04aa33ac4c08c8517ce15241c3819306b642e48488f55190632f44988ba7143614647a58c951926342c3688299122e1d547ab8fe30ede0bf4331833f0a1a1fa43b880c7173e22ec21e8ced198629fc3e98c871d2e34fc8288c8519d626045f3876f05fa198c6618c9504aa324c6858549070e1b4414c87551a7e321c48b833f0a1a1dc474b909116a2320c7978cbd12622e9c50d85191fc6031c42a8a7f1e8a39bc85285770e2a410c77780d3143229f44718ead207e0cc436b8a110bd142960698a1914fa238c852843701f21b5c50885e8a0a341447a9902316f642f43e78d171ab642ec0a98217167637c42bb87150bfa43041388deb215e26226f8ccc3086e427407c83d905423f9c0e98df10359356e68b8f2d06b642e46618c971d4e356c860906907b242742bb89890332415a6adccc320a2034c50c8a7d06b632f438a8577213a0f64708876914b6144c7178d5b19861c542bb909d07b2296c1ad843701f20a840e98379006e1d0c4c681ad0f06110c49789c30992385c1ca8a9d197a1da45bd8f531eaa321c641864d10d229c402a88d315f6085c4448bc518ae1ecc4d585c31256034473087cd1776054c4278f3306fa09c47fb83570c2a0ecc780843f08963bac0f68ffa9ab71f9425f87291612160c0d4884511f6059c3808abb129624ac32a8e610a8e2eec0cb8e43042d37c61bc898d006e1d0a816c60d035142f64c08c9504aa324c6858c8519d62f9c2a483870da20a645a88c831e5e32f44988ba714361464063885514fe39ba721c84f0102390a82dc37d109d414677780d3143229f447190510aee1c5483483d91d5a40fc7778331097e1b5c2a085e90052416a828c0d3143229f447190a5086e03e425f86d70fca17a4434905b8c060152737d05b1cdd410e1ec90699c2e41a41ca4ead961206a438f84b50bd2015444f80290a81429658481a90e3e12d42f48055113e418e43487e49d1318342c15091a08a260464a82551926342c6428ceb17ce15241c386d10532245c3aa8f571fc61f4c79690911bae376c10b8e331d12085c7198e7d218235a46ee8dc91b8a359c65e839520d23a2c25f8a5b20c640643b45091a08a42446428ceb13022f9c6418f2f197a24c45d38a1b0a32325412a8c931a1615241c386d105322d4448b87551eae3f8c3b782fd0cc60cfc28687e90ee2031c42a89e1173e10f40c98c5f19da330c53f868b13461f4c7988f2d1d4e0d6c8528f4520b642e40698a1914fa238c6128ead1a2a34ac6988d392052392475d84371d7a410c1ec8bd90a82193443484bf00aa2c240d48acd131241141ac8db31bfa354c24d895d0bfa09c429e8de909e241440334ead8752268c1ad90b91e8a330c3e98c8719063a5c69f8e6f0286345c1ad8cc31e5a034c50c8a7d11c6309475680d3143229f44718e111c2e144c1ca8a9d1c5e41a41c28491217a1c542bb843701f2373c812902ca17b262485e89111112234c538864d0fca37c2756c3d917b2193475680d3143229f44718c2519860f645ec8f451e96325c753819920ae15dc21b88690a82015425f889f0bd2167c6ad8d571aba354472090849ab72cfc6ad8d551a9e39048424ead9312430438a8e7f0aee10dc2a08df0a14b0d6c8488c8519d626045f38c831e5e32f44988ba71436146464a82551926342c2a483870da20a645a889170eaa3d5c7f1876f05fa198c19f850d0fd21dc442a8bb3087a33b46618a7f0fa6425485280d31d5a286469c8a7d11c6309481489889d5b3214675898117ce0cfc28687e919da15241c38931174e21543b8876f05fa198c64982550da23f8c6418f2f197a286c28c8c951a160a647ab8755122e2d448488cc30fa60ea44d18a7f087a2ecc84a8f2d1d5a373c7088e170a260e5454e8e2f070a12448418a7111a6222448889889d5b0f647568dad087e26240698a1914fa238c6128bd90c9a29c44698cc32182418438a8f6f072a15dc3808217086e3ecc83f8a9d0a820edc7308889097e2f3c4958911161209ac24881a9070a38bc2898f291f993ab666183d9190a33ac4c08be7192a09546498d0b0a920e1c36882992122245c7978fe30fa63cb47568f5f09e226240e090c107661c544d985771f653ab666183d9190a33ac4c08be7192a09546498d0b0a920e1c3688299122e3f8c3e98f2d1d5a0ecc4d98fb30aee1c5486089889d5b3a3466183d9190a33ac4c08be70ede0bf43318c9504aa324c6858549070e1b4414c87551a7e350c19f850d190e245c3b88e97075242446418931174e))) (q (ReplayFast.packedGroup 6 0x3c064448a9ca03b40747808f551d4e324c64a868b04aa41448488d0b1986268c64b8217204e13748528d2b203e391c6128fc11ea2245c74a50a59d4e324c64a90a5070e26ec7aa8d0b192e41b47538c93192a42941c389bb2082349c68b50419d4e324c661821720820f6481384dd1f8230945ec864d1a1633e42ed861f1ee642e41ad4fff8386403284fd08b1f813a5663d829906961ba40c3501f9a16407a7b9cddd1cfa3dcc1ca4fc184ee1c048538c871f821acc24f88c11d2a427a7e0c35b1ad23ed47f08bdf059e2304604805b0b623a54495509f9fba398449550419b12362c8204df1a07e3bbc19882a103a6160c3d38729057e12fc6f8909f0a81426e84d80d2a03b034c50c8a7d11c630947808ea719263254345825520a242446858cc3203a391c80fc6ed0bb6407a80ecea719263254852838713763d546858c9720da3a9c6498c95214a0e1c4dd90911a1640746618c930dea176c17e861f0b8e0bec7f183851a2e3f040698a1914fa238c61289b71c22385c2898395153a1cdc2ca8c57178a22244698a710c9a28e43f28055097e2c2425a81a89f830f6484e85771ce22a7280eccf91a4e345a836cf51122e0a640c3850d069631ec7718d16a16323dc743ca0711d93c067538c93192a1a2c12a90511a16325c7808f51122e0a6436881870b8e0e1c28682fd13760d2c37a8cf91a4e345c6a7cd2b1a5e0012720c0f5210b06542284ffb8c8214e2780cf0121720d6c6b38d692082085a84acf9f136541ce78f88e3161230940d48bd9211e3ca443486a500aa14d457e838b152942d63e1862b0d1202e441183bb0c9a28e45ec8055184a238c173813d03520afc85a908ea04b150425f4e6f9e9e3c127eacfd51cc540c62b4872b04f53c067538c93192a1a2c12a90512122342c66180d3143229f44718c251e02391c37685db05322e1467c4f019d4e324c64a868b04aa41448488f011bba0e548188a9d01a6286453e88e3184a26dc5aa8dd71a4e126c09888d311122f1462b85951bb6342c6618b8505321bb430f87371cde144c70883d8a08711243f150939a72384470a851311ee424c54e4e47936e2d5468a8e471a72420c3268bd907b2384470a851311ee2a745038889214723b45e28a8d1451391e12688d305aa04c47235083a0ca165442c852b1a2a3944756c6c31539419630f850b0e6e281c71b50b584d62f3c61890b4a063325412a8c931a163a9c3458cf90dea0bf42e382991eae3f8c2ed861f0fa63cb47b98e7d206142466858d290eaa365667c82990dea23442e34f01a0a2342c12a868b19263a9c7808fe30da2171c1c382fd13761bd467c8d271a2d3c0678085690e5609ea780d0511a16330c65e825514fe1a2c1d487d31e5e32546498f2d1d4e321c6428c8312a238fc8108ba71436215428c90a5070e24d44dd800b1d2e34fc7808d7b1b1e36546cb8a9d21223d4c5bd906501a6286453e88e3184a342c6618f57170a2d4467c85db0c3e3ab40698a1914fa238c61289b716aa093405280691e96373c7088e170a260e5439b859518ae2f14072888911a60b54538864d210628e43f28f4500aa12fc59f903b1ebe09ac4c48271179e271c6f486c11fc93ab61ec8bd90c9a29c446988891d5a2f140698a1914fa238c6128bd90c9a29c417d83850e2a2bec2bb843710d2150402a84bf04e237641ca84912145419614c85c705fa1bd467c8d271a2d42467538c93192a42941c389bb1a163cb48488a9d1a16330c7ab8b8516a233e42ed861f20ca0f647569042a1230a642e382fd0dea33e46938d169e033a9c6498c951a163c047538c93192a254471f9021174e21545d98d0b19863cb46438f57170a2d4467c84d30576176c1c3850d0c3e24d44dd800b18d63a5c8488f5316f63e8c17d838501a6286453e88e3184a1c542bb8437204a0f645ec85410c9a21a425f8a7100aa234c57d82711bb22a741ca88890922428c5e2509185f60e146618f2d21220f6474180d3143229f44718c2517b2193453888d30e2a15dc21b8f6f0a821c0444f85e915f6085c1388dd90b3e2a741ca888909222444839909513113c0614c86d10b8e0e1c17e89bb0dea33e46938d16a0af165471ac50b0e6e281c71a50af8e5a0df44c488a91fca2abc29a8c7f0ed23da4427858d17762c44730843f12563bac78c83449be322a46d98dd5072a12441c28e2f0a263c7c7de8afd1e4e42ee0bc8a951ab70c943db50339dda40ca85ecf491135354e5b88d52a04740fc777905306620a840698a1912d61ca425f8541086e00a43cb80550936034c50c896b0c1a06a45b88be91aa53ab67b986c3072a14ac7078f7110b1410e0698a1914fa238c6128bd90c9a29c47a5871515f615dc21b88690a82015425f889f161217a40d48359159a09c42cf8fb313660edc1d98bcf169e2ef4490899aa14b342c36884d3203d39be74180d3143229f44718c2517b239fc32650659b9642427d1cf73072a383c7d18a9ca147244462b85950e6e144c8518d431e9637a44c48db315fa38a2851d0a3131140960698a1914fa238c61289b716aa09340528dcf1c22385c2898395153a1cdc034859518ae2f14072888911a60b545389083131209c46fb90249d073dcc1ca8a9d1c1e3e8e3618fa30a2542ce4888988a123034c50c8a7d11c636246c58dcf1c22385c2898395153a) (q (ReplayFast.packedGroup 6 0x44247f250ff99860f640698a1921fe066430b82bf12d61ca425f8541086e15dc38a90c1131143fe0698a1914fa238c6128cc307b22f643268e9f195e342c37682991eae2fc467e910b12d60afc87f910b0b06211447d80d3143229f44718c2517b219346858db30ebe3efc73f82711f46439c7b58577086e150425f8b09220e06a429a835901be2abc82288831822019c6e38da11b4a3d9405a868506b62a7421f81670d863f54380852b15ce41fc730892b1ffe3b9c42c83850f66124406883951c0a382c70990d311ee05648628b4b1e2a443287fc98921821c5473f8577153610dc2a084bf1612441c0d4853506b21d8406f829b076e2f3c13590fe9fff38bc7ff8512a21b23147844fbf953623e47df8074a21740fc15087290c1a12fc0d4854106b210dc2bb871521ce430413889890a7a23e46d9806722133664610510781a6286453e8b0903520d643f1893f0d4a0a6c81d86ab1cdd4416821829aa207150421b90532172126c1c2877d1c5e144c7939033142e2622880c6df128d43fe822908f1afa361c6c650bb9e3e36cc57e90bb1f7943f65738fd4a1f7059c1ad8dc31b8a41144b890f99f3e1f2a7e2ca5b197a1da46e88dcd1b16362483a894b087e19546d685471f8943de0698a1914fa2c2481d81a90d4a0d6429a80df20893f160cb80810e5a0df473c884f059e2eec7358e6102be1cd449589711c963f1428250f58efa38547088dd11b9a2b348228bbd179e0edc45285c1184230ac03f8841142e123c83650f39eca403284ac067050e2abc1d98535135a1f8c77290cf872201d2835c6a50892037a83bc08102ce065c3809076a02b3d547ab842d03523d6c811c71f0d9a17a40688125164e3122874cf5721d234cc69a80eb0642352471d852b0c3e0bec1c28cc31d4e408c0698a1914fa238c61289b716aa09340528dcd1b9e374470a8e1711ee0e5454e8a0700d2142c2ca8c57178a039444488d314e2193451c87e500aa12fc394903b12d6125415f83b313fe26242829014a0470f6481182bf1a2e346451e8f5d20d61b0c54e506b81a6286453e88e3184a2f643268a7111a61c5473f85770c9210dc4348a9d0a82015444484bf13fe24445848989035236cc6fe806720d62aba874c61f01a6286453e88e3184a330c7238cc321da12fc39480d3143225ac15f8fa30e2a15dc7ab82fb070a29f44718c251d4e43a41d68617219e034c50c8cc321da12fc394896b057e185c53e88e3184a26dc5aa824d1d4e37346e8901f05aa345c68c8ee304e228f43248a9b1eba0dfc84a8074a19f0f645ec864d10d229c402a88d315f6345c68c8ee304e228f46ec864915363d7454e839500ea222424889b3076e1f8c5e98bc512220ecc5e78535064a315c49285050b322a2c1568aaf13ee16542c787371afa144c78f8e03219e363454a86111b02360c77e80b7008e36bc73250e99f461c542bb843701a6286453e88e3184a330c87483d917b23dbc2a0864d0e0212fc53887291612234c57d896b03520afc1ac861721d610fc83f8e61125609c46ec8a9b153a0e5414d8889076e2f145e78c5704d616547e687371e52144a877c57721de42e2852ce151c2e23dc1ca8a9d140e222428590a4a1e3165447b8a070a1538ee30f82fb070a21642488595072a142c39b8a071c7542e62bb90530e2a126c6ea90b8a047034c50c896b0e5212fc2a084370aee1c5486089891bfa408c877ce71153943b67d187150aee10dc3f285410c9a0f64538901f11a543ae30b8eeb1b5a09c454d81ed163201d47208220a1a30d6424d8e011e564342874c0d3143229f46e78dd1203e234c538864d0fca12fc3948b09207625ac0d486a5057e14d406f83590c2e41162d98da902e9353e7a88d4e9ddf3bbc0144e8d9d1a1d42731c2f51cc539268228e48a07f40fc1985053a0a61e5a873d0450bf943962488910a1c70fa4870cfc70689429e13b8701214e321c73085b11fba2304359835b1ad23f7c7da4e358c3e38d286fc6c3153942c68588a8c9ef734547bd4e55a08a345472a50dd978a315c1ca4e7384ee1c042b18443125e270c26486151faa41fc1be88c10d7a1acc1ad8fb51efa39ca86dd0411841436600185b710f1435e1ad90d58d662302869ce051c120f4a868c0332065433e57e8988a19b3c7c7018f29152a3f341c590cb88921a92864c5b70005431e7ad88491aa20962721d09b01a6286453e8cbd20d21da452d87151cfa15dc10b835b086e03e415090c300aa21a43f284bf0e522c242c181a9108a23ec0b387011576390a862c94703d21312861d02d02ce1c044d58e43929624ac32a8e610a8e2eec0cb8e42a05b23ec4228583096a40b2808d011207542e61ca8f73953a124485b50bd9986325c6498c851fc62f2436885c7070e0bf45618065217a17ea820c539202e2d8a836cf650d913f0621b88e3184a372c1ec8bd90a8221a425f8055161219d40d4501f9c22385c2898395153a1cdc44490a58b2a424662b8bc49f67411468a8e49086e150425f8acd01a6286453e8b0903520d6472890931a5e346c8398d53093625742fe827111f230844d987e3076614d43798aaf1c322e345ea8886a15712fc855507381a6286453e84370a8212fc58481a906b22b3478f907315fa3ca454a81550b320ecc5e78113076e22947828fb311e601fa828cc172019) (ReplayFast.packedGroup 6 0x2a7446987830e6e01a45388443074e28e44978429138625e426481d9173a393c80a83ad00aa26ac4958e610b622eec604884f059e0df47da872d20ee0d6a870c3d917b23dbc32688690e0229c44698afb21c20eb402a89ab1256398483f843f1dd636b48138d191dc628f41388f5d0c922a6c58c8a9d044222242258c7f12220ecc29a8505155e2a1c0a08e64a04f134c1c389bb1a2d43863e98f551d3e09546578d0b0dea0bf42e382991eae119c45b8ba70b0a134c1c38ba9126a1efc80e86b91c7e25444c78a7f1986321c641842d1d2e06a47ad871f0bd204946248d4d12fa3d143575037a06e0f648708d35204e34d46578e9f1a1634946a582990da20e1c4dd8d16a04f33e437a85db05fa45442e382991eae03ac1908217204e13747c18e730d660d6c6e18dc51b9239f485a864d213d39ce4608fe0a1c3330c81b83d9195e3a7c68590e11ce6085c7c187c30c561a2405c882307762d5485386b306b639547bd8a9d0c9a1b0c5ec852b184a2164471859522b641947ab915ca1c3330c81b83d9195e342c7538cf90bb64384832859510b214ac86f82171f061f0c31586890172208c1dd8b551ef60d6c35988c11fc143868708216a2bb1bb414c50a7842e23047f0515b9f061f0c315813d22b60afa739c21719fa39cc853843f12563c648ae915722aa376c1ad86b311823f828aaccc3206e0f647c187c30c561a2405c882307762d541269155195e3a7c68586ed05323d5c8ad51559c7624448aa82d504e145767c187c30c56330c81b83d9057e04f44718c2517b219348ae8e73087e3c646d68eeb03321a141a28451169603d48ac835b0d6623047f0515d9312430473e835b0d6623047f04fa59e3e40348628f651f49456e739843f214e24ac78c86b91c7e36b477589510c2e456c6e18dc51b8e41143e58bbd07662f3c282887b0b1e29cc525515b86b61acc4608fe0a2b3370c6e28898a2af454c4c450e1998640dc1ec8f830f8618ac34480b910460eec5aa824d014a429c495861f1c76438454e80691bfa262448880e522aa0b541388dd9072a315c7018f70a1c31f0c31586890172208c1dd8b55049a39cc21f8f191c76330c87082bf22a62624488915505aa09c46ed835b0d6623047f0515591122a72870c7c30c5636b4775861f1f4604f44718c2517b2450432689891cfe0664342853d21c1454e041912ca1c343847f251519c7614ac3618a9ca247185c6e59122a29f1f942a0864d07b229c485288d2a29b3d442294e3785f638bc7b58e36a2971df481951439a2a392421b87e50a8219341ec90931ca13efe4c4875f1b663efc13890e712ba450c24d51499a2a034c50c8a7d11c630944db8b5519863dec728835b0c9a1f945ec84bf07b21ca42c1896b108a0afc47d81670e023f128a3cf5118f544d63808db31a16414402a83ad2269451630b8a1914fa238c6128cc3131244448a28dcb07b22f6473f864ca28b185c50c8a7d11c6309466191110ebe44e43808fc507b22f6473f864ca2871df488451418c3e38ec4db8b55049a029448891411c22385c2898395153a1cdc0348595227d45061ec8bd90c9a3c065388f0111a544fe62b80e4a27b1904119511f8b861b3488f513b8bda251a89cc84511f6059c1ad8dc31b8a371c82290f90b1d44de3d3896b108a1ca447d84bf02ce3a2c1ad513583522aec4958e611fba41fc5739133887e440489651319ed21da2897c3b3179e2d3c5de90451afa3d2449050518e02342c4d5892b1cc23f7483f8ae7087e3bac8808685068a31fc29a8aaf20a20fa2820ceeb15362c640f69041113144b66d68eeb0ebe1a148708066a257448c4c450239c5e0e1424888e3184a26dc5aa824d014a01a47ad8f5501ca244462b88890b2a1ecc469873714e23dac32688f70fca12fc44f8b09204606a2894ce7d0c99449e38a857719fa034c50c8a7d11c630946858cc3224e286453e88e3184a26dc5aa8fc51c2e0e5470885131c5e0e142488701153a33f412691231312244444488d305aa29c4138864d1bb61f94855512787b22f6484e8f6f0c9a21a43808055135624ac7308fdd20fe2b9c21f9101224e36b4775875f0d0a438487e51279312342c8808dad1dd6170c5388afb11a63d546618e511dc6347413890610c922a6c58c81ed072a2a745b18889089631fc48883b30a6a124428285a318d20e147188a8702c60bec71780d10282162c5548f611ed6144c1ff88f71e3e3b343b290c4a2033af47899100a24b1c542bb886914721f9473e90aba1560d6a828cf6520a1448e6e88dcd1b661d7c0a2850507661f2c14390451602019a890c7150aee074c65e87a712d62114394860d11f612fc3f2864d10d239f41ad876914b6059c380894b0caa151c0cb80810e5a0df44278bbb1cc224ac55d89ab223f06a41d68054a23b03e481f843707b215dc8348714a2373d84474511981a628644b58729097e15045668eef00a9445e394896b057d3dce71887b31cd23dcc1ca50b7a16e2a7288acc1716861842889c6111f873f0c3b251118c9236cc7df510f94b6252c32a510d81a2144c71787b29d5b21642958eac9fff01fc2478c2aa1fb342c60880671eca305c34284c521fa10fa6d2cdb31a16037c55790451822019c6e38f65182e1a141ad84c5087e059c87ed0fd128d40ce7918841206544266d98a170ebe))))) (q (q (q (ReplayFast.packedGroup 6 0x3d0478c861f0e6e38d4289813f218a40340688f651e421f6c53c810aa177085c85d91012032296a740ce810499406665e90190ed142ee6b390baa20335a485dd0d71fc1403e8078bbc9be316542858737140e38e289cca9d1bba376c12688590a561b0c89c4d958a7a377a8a2c94f121a39667a4829ca0433cc46578e9f1a163a9c64289511c7e1ae48108e590a920e1c41286d12289408635c8f311a1640845d38c271616092433d8d94a2733dec1ca8c5704e22f14828c88905a94486471813c9edb3db44a3511d9ca21932893c387001634fa87fca710c9944d611a880322693db62448f6ca26b264411a51498d723cc468588b30dda4516585824905313e4e35c8f92a1d3055c67c50379e822d0c51d501da03a1ae471f89511302263c12a868b1e5e268c1d487d31e5a32bc74f8d0b19863a9c81b901d0d7238fc4a88b25131e095453f868b1e5e268c1d487d3192e3cb46578e9f1a1643a48a28d351a4a352c14c86d1070e26ec68b514599fa451410b80d31432330c53e88e31d3e342c6128e47195e1bb414c8d151c9210dc66180d3143229f44718c251c8e2fc469c9029131206648a4909307b22f642a0864d10d212fc72a872916120d6c2c1896b108a0afc47d8167226a3efa8a2c21701a6286453e88e3184a330c8a28caf1d3e342c3768bf116ca113414c90ff224e4474860819913114476661911d0542034c50c91210c2e0afa893c0d3224e2864661906907b23ab47b990c11eae447415081d306f200dc3a18cfd131236cc8288a9d0d8614ac89b82bf0ebe44e42c187290c1a12fc2a08e8b086e3a4c2bb90e71be20eb40d481a704e22a6c47c88991b323f926f8c5830e5212fc2a084370aee439c8298eef1986447436b89890ebe36cc7aa8cfd1be2015424d89ab0c06170c6918d1d1ce224ac2f480d104e20e147308dd9153623e471783951fca144c7f6828702f23c7c85d8afd0f9a0ecc1928efd010a1414007912d03d22a1c21f858b20fe1d9489d5051a18226246d98a19198641a488e82a119fa414488090c113121c0467e8d0b197a3f845738a5b129619542a38197010244c42c68b11226544063808db319860f647ab8d0b057e25ac394860d097e15047458eef00aa0eb40d481a7157624ac7308fdd20fe2b9c21f8eeb22021a141a2844b225e21ea893cf57198644741508cfd01a6286453e88e3184a342c38a8577086e448415f9127075a410450c8a7d1c22385470b8513072a2a74811912aa0830f645ec85411ede193425f8701161206a40d38abb125639847ee907f15ce10fc88090411cfd43fe87f8e9f195e342c37682991eae034c50c8dcd1ba243ec8348e17072a38442898e2f070a124454e8a711cfa234c57d88891222362c6c48cfd04e2262429e8db311f2066484a50fb8c9a1f9425f87290b0625ac42282bf11f6185c7e290fb0e0143fe66183d91d3e32bc68586ed053243fc1d68fc12232185c15f4fc19d3e32bc68586ed053243fc1d680d3143229f44718c2519860f645ec8f5717e233f47e08feb1c52430475689891b661d7c888827121ce15dc21b88690a82015425f87290b06211447d90af0d0a120421f8f7301a243f40b3835b1b8637148828da4a1fb3f54685870121fa2b9c83f81791cc20c9449586e1222a40344a385210dbd42be86089890ebe36cc65e8067155e14d43f180751b8a0d6c0b38701215e02040cb85470caa252c52d4e298c9a32f47b78e7f0e02296c4a586550a8e065c0408e2903da419c21f4e29953601d407a8b4b08a21da47b4858d162210fc7758dad163208827f5ccc307b240fc15081d301a6286415f87a712d6211439488fb097e3a2c2a0835b086e3bbc0b3857700aa1c5487390c104e226246ec853d11f236cc54e839521fa39c47f58aaf02f20e1429a83251c5e1f8c370851300ea2bf42cf807f1eb238a27e0ccfd11be0b841c389bb1a2d451630f9141228a3d540698a19198643b425f872912d60afc30b8fa30e2a15dc67e8a7d195e3a7c6858fc11432330c87684bf0e5225ac15f89890ebe160c30b8a7d16123e8c38a857711c6227c17d8cfd184a3d5c895913907b21c045ec864d10d229c44698afb226a064c2e987ed070e2e9c58e800b18b61ea469f82711bb22a741ca8889178a315c2ca87b30e6e405428983ad00aa26ac85d892b1dfa398489690809f830a643688ac1030e171c1c38ba70a1a0bf400585d30b0a22ac1a581cd1a7e237c8638d23224e451c7e051459986034c50c8a7d11c630948a0861f21da12fc394896b057e160c7d18cfd228943a610b8caf1d4e342c345901d0d7238fc4a8898119f2176c30f82fb070a3a7c12a86f505fa171c14c82bb0a1a31ac26983871376263c79789a307521f4c64b8f2d1e62330c87490e11a6634d40758321213629c446990a507b243bc84e50e19e623cb464b87d30752268c797868b14fe095480e86b91c7e25444c78caf1d4e342c4c08cf90bb6134c1c389bb057614346358e9f0dea0bf42e3829921d2187c00580d3143229f44718c25136e330c7238fa31a7e43b471d8715097e227c2bb8729161225ac15f861721c2330c2ed861f21da12fc3948583108a23ec55081ad09a60e1c0058d3f1d3e32bc68586f505fa171c14c8467116e2e9c2c28b55049a029465e8c871b12384470b901f0ed22f7c52d8513072a) (q (ReplayFast.packedGroup 6 0x3d41ac8c20a1d729c40698a1914fa1c5457d8577086e150425f8729161225ac0d482bf157643aa8aec2172176034c50c8a7d11c630944db8b5513460ea47968cc30c9a1f945ec84bf07b21ca47088e15209e160c42288fb20d210fc849915d1fd63d6c89a864d0fca12fc3948583108a23ec85d80d3042e330c50c8a7d11c630945ec83d9209e38547088dd11b9626dc5aa901d1e6232bc7ad84270d3a2f3c5de826b22561b4456086ed070e2e9c30f8e470016309c2e98d951a6623dc503850b0b2a44e41ad81670e022b9c4a38d0920323f145858d9d1b3e3d3435f5135a26a1b4456086ed070e2e9c30f8e470016174c6ca8d3311ee281c285859522720d6c0b3870115ce251c6848dad1f8944d67ad864d0fca12fc0698a1914fa2c246578e9f1a160a6489583ad04d606a45e781d121f53fae3e990bb0c9a1f9425f87290b06211447d80d31986286453e88e3184a2f641ec8dcb136e28e410b8b551e5a32bc74f8d0b00aa26ac7f58d331a6a44d40b3835b1bb638cc7405135998642ec0698a1914fa238c612864d17b20f647f58d351a661f4c3f284bf0e52160c42289b7147201544d583a9042e23ec834843f2126457465e87691ed216344738c2f0dca040c5aa8a5b209e37346e58d8b1b1240744d18f2d195e1c04573894b128e19545228d090a8e40840cb80810e5a0df473c82cf1cd644d48528acd1b5a26ac7144feb8fa642ec32687e5097e1ca42c1884501a6286453e88e3184a26dc51c805513560ea410b8cc317b20f6447d9069087e424c8ae8eeb154206b452d8e151c2236245aa901d1e5a3cc46578d0b0a2638bc7f5816706b6370c6ed8fb522723dec74082cf0f66407c73c861f1ed60df44598bf111ee1cb404081970a8e19544a585ed128e34248108b0b1eda04fc7a690c501a23f9c53c90da9fd7330c85d80d3143229f44718c250c9a2f641ec87d30fca12fc3948583108a26dc51c805513560ea410b88fb20d210fc849915d197a1da47b4858d11ce30bc372810316aa296c8278dcd1b96362c6c4901d13463cb4657870115ce252c4a38655148a34242a39021032e0204396837d1cf20b3c73591350c3e391c8a0901f1fd636b4714ceeb0e6a292c2288b4b01ea433c7404feb97d22622867c1ed219d44d64a38d091dd63cc468588b317e22c2c7b68f4d046a078c4018dad1496112c63f8003076614d419280d5055a27dc03f80b71eca3bcc8068f3f2269365685d80d3143229f44718c25136e2d5480e8d0b1986144c69f87370b2a44e41ad816715ce251c68484112042402e09f900ca1272a7470b86c3212614aa834caa1035a362483a90890e020b3c0b38fb506b545763e990bb0c9a45744d58b431eb6034c6618a1914fa238c6128bd907b2372c10b89b716aa3cb46578e9f1a1636d48348db5217619343f284bf0e52160c4228b4311f6330c0698a1914fa238c6128bd907b2296c6e68dcb1b16362410b83a91e5a059c380894b0caa151c0cb80810e5a0df473c82cf1cd626ac7ad87351c962b341138c2b0c821752834c35b1bb63dec74090691a6638ca834ccc32176034c50c8a7d11c630943268bd907b22a744448e17072a3bac70883a91e5a144c80f8e2f0c3e0e14376849120d224441a286851311457632687e5097e1ca42c1884511f62a840d68cc32176034c50c8a7d11c630945ec83d91b1226dc51c821716aa0ea46578e9f1a1601548ae90bb01a6286453e88e3184a26dc51c80550fa619343f284bf0e52160c42288fb16aa09340528cc317b20f6454e806914b6385c70a8d8b1b122c2410b83a91e5a32bc0b38701129641d432a843f0a8e36d40cb80810e5a0df473c82cf1f6a39ac7e28cf31a0613f44a88e3f0e6a1ae47258fe3179242f4225887b18fe11443688ac1030e1bb41d98bcf0a6a2d2c1c38ba70a1a31bc45e8aaf01ea002c2c2834b1c8e0e5488c8d3311ee281c285859518ae03944c481990d0a402c6fe8d9500cd45761ad8ddb1f6a3dec74082cf211210fc8728d3301d645748524e33a14a1bb414c83211c65439666190bb01a6286453e88e3184a2f641ec8a9d1112385c1ca8e110fca12fc3948513203e38bc30f838521ca455a88cccc31c8e34fc8a0894f131200ec0cc86851bfa3d941f44e479a6a391a7e2ccc32176034c50c8a7d11c630943268bd907b2362c6c4821714b6252c32a8547032e0204396837d1cf20b3c73583a920ea10fc4db8a3900aa1f9425f872912d640744d18f2d1e6232bc39a8e4b10f62f3c135912b15822e9c6138b0b1e9a2e8c15f82f31f8942362a3908d087d3f0623b80d4a12738548495157a176034c50c896b0dda22cc80e83a91e5a3cc46578fe30d7238fc4a88d0316162e8c4c482bf1bfa455a84ac5e9000a154463d50fb9dce2aec3d25093a12634cc69a88f7072a3dac811c49105f60e12834c64d01a6330c50c8a7d11c630945ec83d91b9a372c63f8535055a21ec5e7826b22563d6c4d58acd1855424e8499068a2573a7c6578d0b05323d5c0698a1914fa238c61289b71986193451c87e517b2015425f83d9075a2c246e781a920832aec81d50839c4a3862848ca7115f6234c1388dd9153a0e548488888a25f3ab454e86c30a5644bc1a390831c7544be6a78c7b1ee644ce76e80d0a2633b8463d50199e6232bc58a8fe316162b0437b8c26a203) (ReplayFast.packedGroup 6 0x15dc873910aa20f36bc6e080d3143229f43948b0912d606a415f8ee70ebe441c6fe83590a6a037c55781a1110630446d080ad038638647028e0b1fea434a870d0af1ede1c0465e8a5b129619542a3819701022c44719501591ee418e7a08dc10c1e02b4196865118223676802800ea25729c457d8f310d7238fc4a88d0316163d345d182bf131237f48954e338b1a3da43b4510b931237f489582bf221625aa895c989222209c27facff51e1137a67478c689e0b034c50c8a7d0e2a39f42bb84370a8212fc3948b0912d606a415f83591576441c29a80df208a35f47828c21053637a473f4f059dce26cc1db8bd307662f3c19289ad022609ac4fb908f016e361c7a78ee518063c126d2cabb1dce112c43d800308a20ecc5e783251696044c13589f701ea423c05b829b1e9e079c782512da2ba29c446990bb01a6286453e88e3184a40741d487d31e5a32bc74f8d0b198636d48968d891b16372c6e79093214a22cc3768feb0532419c0698db51b4944b68ae90bb01a6286453e88e3184a40744d183a90fa63cb46578e9f19860f64896912b215e457474f8caf1e5a1f4c1d489a3203a42ec66183d9225a44ac86080d31a1622cc37682991c66286453e88e3184a330c1ec8bd91b6a3cc44d58abb00aa3bbc43485410aee12fc8738b0903520c8448b86b91c7e25446818b0b1c9236742bb90e721823e8c7b5906318fe14d4557844b07661bcc7a68db51a8609c46ec81ed1c32262470181c307d1418e47b8e0d0a262a7471783851b2938ce74f8caf1a161bb414c8f571166330c1ec90bb01a6286453e88e3184a2f6480e83a90fa63cb47198d0b0dda0a647ab8db51dd61ae448b898903321a146fe834518fe114429a8b4b055a2abc07a91151fca3f9c8ac807500aa37bc7779025217d38ce71f8db51e6225446818b0b1c660154434857721ce402407a8b4b08a23672833c7150aee39f46da8eeb1e623f2c1a2844b10f611441d98bcf169626b413580f51dca419c7a68b0b1a06254471f86b9122e2b3481d805520c612fa833d0cf1cfd36966618a1914fa238c6128a7111a6429445990930e2a25742bb8a9d1112385c7088dd11b963bac7988fcb157626ac1a2805510f631fc4348bcf0a6a1f945de8aaf097e2c240d48321122e144c35c8e2f1c7e0e144a88d0316163d34822877d1cfe126c68a839509222444882c9891bfa14f403350a58c3e391c8528d33203d3fae84987150aee10dc07c82a122ba29c44698a9d1112385c7088dd11b9e372c85d901d07521f4c7968f31195e3a7c6858cc311661bb414c8fe301d60eb435c85131c7e38bc4a883851a062c2c7a690fd03522aec87b84bf22860e5424889111fd6262287ece9f195e342c376829901d642ec0698a1914fa330c3068b0922ae12fc488914309220e52857ce4722a140267a6827103da01d46f789891bfa40227f3c0331c531df46104e339b6a3bac71983450d0a2622719cf4d18fe14d41569115131136767258fc5963209c2724cd151c91365673890b8a28b21ec5e788bd08960ecc3798eeb093637540198e010efa38647938094a257034c50c8a7d11c6309466183d917b236d47758f411b821c542bb843710d2150402a84bf16862c248958b4314e22bec6da8eeb1a161bb414c91451a06254471f86b9122e06a487d89f704e20c940f680030689451668586ed05323d5c45989ab168636d47a08dc11e622c2c7a68fcf089631fc0018451228a0ecc29a8325169607dc63482ad13ee03d451d8fff1726183c7ac80db081e3f2c03a512b8c3e391c84885950a161cdc5038fcb068a31fc29a8c690eca13cc3008e38a2273d046e086010ada444a7e5c1ed1cfd3f3e7258b191cfd45165a18f411b82112c63f8003076614d41928517124a31a415689f714763ffc5c982e9094a360c7998d8d1abe0592896cdb522ba42ec0698a1914fa238c6128cc321d6391c8a8915d1b6a43ac30f82fb198642ec0698a1914fa238c6128e471c762f647758a7111a60ea464b8f2d195e3a7c38a8f6f15f642442bb87010b2a1ecc21b88690a16150450384bf0e522c244b58e95225a33cc68184fd12a238fc35c8fe3179242f43688ac1070e2e9c0058585223234cc47b8a9d111224444c486851bfa02b41a28c7f0892066455783e8a25b187c39b901d1e6232bc74f8d0b198632f4642902120321da48968f4d0c2e2c2c15f8825184e0e1c5d38ac3084a2b0414c80eb1c6a062c8a2512da03a330c85d80d3143229f44718c251c8e38ec8ae8a7111a60ea47968caf1d3e44b410b8f690b1a407466190bb01a6286453e88e3184a391c1d48f2d1e6232bc8a0851314b6380c4a586550a8e065c040872d16220df44278e5d1f9e2b045d38c2716162e8c4c49153057d3f3e6da83a91e5a32bc74f8d0b05323f3c1d681a91dce0d6479481a304d609c45e7887b1f9544666618e471eb63bac8a0911913122abc342853518fe0d12896cf311a1603ac14c8ac1153a2e9c4448c2712222c2c5d18989057e37f48964e959a163d543ed8abb01a206a476e83ad1d2943ae81f82a1217640741d487d31e5a3cc46578e9f1a1622cc37682991fc60eb435c8e3f12a2340c5858f4d174643ac8609157131218347f581a8a01326247758b19060e40245255135a28623dc70983951fda2a727f5ceeb15761a141a284511696))) (q (ReplayFast.packedGroup 6 0x44b44d183a90fa63cb46858ea703520d646d28fcf087e3f5457390e9085a3ecc4a386b91c7e25447ab8d0b198610b4830885d070a0e1c7178e370016144c69f90cd027e43ca7d9c85d070e24d40058989128e034c50c8a7d0e2a15dc21b8541097e2c240d4835911c630945ec886900aa2b344d58d0b1986321c6fe8fb321223a5c69f9073027e144c8628e2f0f6603442408f252025391e30f8e3b05f624443d98e471a0629c457d8f311a163f2c7e78dad000611441928b4b10f203d48048c2116160d6426081a91fc20bf41908ae7077e44044a34e479c8e10fa885d15d1e02394474f8caf1a160a643768e3b1222015438083a91e5a2b3473f8e47087d39fe7e58fcf1b5a31fc29a8aaf220a39fa7fdca7115f63f3c6d682271ff64022803d007149143ae684894715ce3f82723c217197a296c4a586550a8e065c0408b110b1a3da43b44e519a2a394289acdfd128e04fc80690c51eca034424083e9155e14d43f18a4900ea154c6f98e7e9d2b32f452d894b0caa151c0cb8081162216347b48768a1d32fc42ed8d471a9643a48064fcf9b5a3f3a895ccc307b2457485d80d3143229f44718c25203a0ea43e98f2d1e6232bc74f8d0b2256330c1ec903f054244b48ae90bb01a6286453e88e3184a0ea464b8caf1d3e342c55d87db1d2a430475690af0dda2fc414c8fe301d60eb435c81a91c7e183458489510b06455c25f8d03108a10fc745914321da23ec7ea835b1ee63dac0b380d1226a2b9c862813f128d3a5655d88e3184a342c66187150aee10dc2a084bf16123a540d483ad05321bb430f8e4705f61ecc848512ba256430485788b30dda0a647f18f5701d60eb435c8e3f12a2340c5858f4d1746426c4c48db321d610fc8608cc307b229f488590c1131237f474f8caf1a16330c53e88e3184a42bc37682991eae296c1ec903f0542074c10b835921c22a7489b86c3057e14ac88491111fea383c7948ddf1f9a31bc23b8494a1c332f4380894b0caa151c0cb8081162216347b48768a21706a458484bf0a8210dc2bb90e7221544ae896915d042e42ec0698a1914fa238c612901d0fa63cb46578e9f1a16330c38a8f011ede15dc21b8541097e1ca44b5912b2176034c38a8577086e150425f8a1914fa2c248ae8f5b225a238c61289a31e5a3cc46618f5701d60eb40d490e117921ae471f89511a060eb47ab90bb203a268c3e98f2d1e6232bc4598b0b1e9a2e8c78250e18c3e391c84885950e6e144c7948fcd04d62f3c0e8869d084e43ea895c29915821bb45d38e471c76309c488912b203234244a38ae71fc144b68ae8a7111a6085c85d80d3143229f44718c25136e268c1d487d31e5a32bc74f8d0b198632f4896843f21c236246c58dcb1b9a384484990a520ea41a43b48a5b0e2a39f478088b30dda320438088fb1ed215dc1ad8299224a21142c684370b062c4407c872901020a8425f86d7032e074c306854706f21e9c01b8743131a06b48448783059e21cc73590ef00aa2d0c4d590f50eaa245c28981a91c5e43ec1c2860b20c214d41568c2b17d2262287ac9ab1686424c38a895d153a385c70a8dd11b9a372c7a08dc119861ae471f90f5159a254473f849b185636bc1c88d15098e0ab45658395076614d45a585050c161f8c22d90fb172601d481b87650352300c4018d6f1bca3cfc7b283210bd208d43d78fed16760afc5bd818b1305438687090bb01a6286453e88e3184a330c1ec83a9225a10fc83d9077218242bc52d90bb01a6286453e8e9f195e342c3768299122e40947ab88e3184a2f6410b901d197a09ec8a48cfb131206647e18055220e1c044a586550a8e065c0408b110b1a40a283bccc307b20ea4896843f042e32f47b78701205216345888081032e151c32a894b14b543be74f8caf1a160a6485d80d3143229f44718c25203a1f4c7968cc31fc603ac1d68513035238bc55d838520c244aa812cabb135606a402a8b091dde409283dd0bb01a6286453e88e3184a330c1ec83a9225a10fc10b8cbd20f60ea4896843f21c21ae471f89511a0640747988caf1d3e342c45986ed16160a647ab8f4d1b5e330c1ec90bb01a6286453e88e3184a2f6410b8cbd21de430452d907714b642ec0698a1914fa238c6128cc307b22f6410b8cbd1356015477788690a8212fc3948583108a23ec7fc835b02ce1c044a586550a8e065c0408b110b1a3da43b45077a05216345888081032e151c32a894b0e02441c02a8fc3131143be66183d9197a3dbc38087691ed216345888081032e151c32a894b14b541ee8578f6f0e0240a42c68b1120f6020284dcdc71b923a2c25f90f69feb2a742898e2f070a12447fa835b02ce23ec42285830e5212fc2a09143086e36542bb4ff59bba39541ca51079dde21a42a08ff9215540a67b487689ff315dc8738ff8a22b376473f4fc396863d046e08c171f864452830c911092241841ca8d392051438666183d9075244b421f82172176034c50c8a7d11c630948708cc307b2085c1d4912d087e457485d901d13461f4c7968f31195e3a7c68588b30dda0a647f18f57075a1ae471f89511a062c2c7a68ba31e0a430452d910701a6330c1ec903f0542286453e8cbd157606a43068b090b0612fc4228e8b11f60d6c0b38701129619542a3819701022c442c68f690ed1441e4c480d31432441c25f8541086e) (q (ReplayFast.packedGroup 6 0x10dc2bb90e7203f3bac4c48685068a31fc29a8aaf220a09c2896c9a322ba24ac730821719860f647b78701177632f452d894b0caa151c0cb80810e5a0df44278768a2173d046e08a3b091e19428aed15d2216424c73e835b0e2a15dc21b80f90542074c1bc80370e86263474f8caf1a16330c85d80d3143229f44718c2514e2234c85286ed0532385c728839511663c0410b904f1c2a44b44db901d07521f4c7968f311d4e407c69980eb0eaa23dc35c8f6b1c7e0bec4a883851a06124458590e912222b9c2f6912520ea015421f89ab1ff5407e8ae910b212639f41ad87150aee10dc07c82a103a60de401b8743131a085c66190bb01a6286453e88e3184a3c04708912d07523cb42898e2f070a418480f8d091312251c0cc85ed20ea39fc21f501f998642ec0698a1914fa238c612915d2216424c7808e110a2638bc1c290611c2a29c44698e51203e3dac47b90910f6639f41ad87150aee10dc07c82a103a60de401b8743131a32bc68590a517e222cc10b912d136e40741d487d31e5a3cc48108b0b1e9a3fac89a8f311986286453e88e3184a29c446990a511662c2c7a690931e0238442898e2f070a418473f5135887e41d438085ed224a01544c489ab1b6644d27f5ce9f195e407466190bb01a6286453e88e3184a457453888d3214a3cc44598b0b2042424c7808e110a2638bc1c290611c2a394480f8f6b11ee39f41ad87150aee10dc07c82a103a60de401b8743131a342c376829917e244b410b83a9061a26246d98feb087e41d42f6900b128d44ae2248a48a2173a7c6578d0b198642ec0698a1914fa238c612910b215e1bb414c8f57218244ac1ec912d042e0ea43e98f2d21d633ec6818d0912a2251c71f86b90eaa245c8128fe5087e3a4c2f68e94a1d73a7c6578d0b198642ec0698a1914fa238c612910b215e1bb414c8f571166296c89583d9207e0a840e98379006e1d0c8968217203a0ea47988cbd1d4e40848a48b0b04f63d34875843f1eda01544d58fc5064243a484d835b131a17b44a586550a8e065c0408b110b1a3da43b44fc5a2560ea485d80d3143229f410b912d2216457466188e3184a42bc80e90211d3e32bc875843f1eda015468586ed05323d5c5f88a5b07b23f147b98e930bd93dce10b8cbd129619542a3819701022c442c68f690ed13f164d58ead14b6342c6618fc512961c0454e86c30a563fd47018f73228639548554fe5931237f40cc8eeb0d0a0d142258c7f08a20ecc29a8b4b18de2abc07a8fe51fce01d48ac8def1bbe2a7485f8d1b1cd212fc1c285412206428421b4e9387b240fc15081d306f200dc3a18aa11d2623ec745905e9ee738344a390c11ee63e8c7b588f7027e3e944c490c50b322bf40688bcf1e42120432c810a9f8b32f432a8547032e0204588858d1ed21da27b6ca5b11c6309466183d917b232f48838701129619542a3819701022c442c68f690ed143ae74f8caf203a330c85d80d3143229f44718c2522ba442c85791491e6222cc5858f4d04f6408468586ed05323d5c111912b07b240fc150912d042e268c1d487d3192e3cb47538eeb1b5a43ac657901d198642ec0698a1914fa238c612910b215e36b47758f3111662c2c8108ead218244ac1ec8bd9225a085c1d487d31e5a21a42bb90e71eda402407a8b4b08a23f1452550eb80aa26ac7f090eb064235246a590e921362b9c1ad816711f621142c187290c1a12fc0d4854106b210dc6d29053068a43447ae8033147943ae74f8caf203a330c85d80d3143229f44718c25215e36b47758f3111662c2c7a690211a160f2c75690c107521f4c7968ea721d634546958d31228638dc72a8ebb097e1ecc1ad87290b06211447d816715ce251c76680d114f20d1463f84510a6a2d2c55780f51fce126c4ae90e7220a09c2875cdad1e9a330c50c8a7d11c630948578bf121820f646858fa31ed6395c47b8e4715ce2a74361852b1fea380c871ceeb13121a1457e90e29c8f3bac4a3813f201a26247b28dfd0d0a438a72bce0d1c26144c72b83949edb238c6128cc307b22f644348e49220e3a7c6578d0b0dda0a643ed902506423dcc0688edd1eda2b9c7f04f6d97e20f2c74f8d0b19863a9c64389471eda3b3436f8ebb027e3aac69f881704621ba4448510ba25642ec0698a1914fa238c6128cc307b22f6438a8f6f0aee21a48858f5722ba394484885952176034c50c8a7d19860f6438a8577086e150425f8b092256238c6128bd910d201547b7912d042e40746578e9f1c8e1d5448b827b035243ac8a4861f22821cdc28990cd15fa2622723d12b2176034c50c8a7d11c6309466183d917b21c542bb886900aa2b348ae8e512122165421b8541097e2c244d58f6f0e023c048968217203a0ea43e98f2d195e1ae471f89511c8e1ae471f89511a0644ac85d80d3143229f44718c2519860f645ec87150aee21a402a8f5722ba26ac7b787011e0244b410b901d07521f4c7968f31195e22cc5f88fd516160c847d98d0314e22bec6858cc31f9e36b443d8451179e2d2c2cc80f5201241841c28e311fc20bec7178ae71ed6144c4a38e0d1c0623dc09f8fa49f6710fc65e8a5b129619542a3819701022c447194fd58d7238fc4a88d03195e2fc489590bb01a6286453e88e3184a330c1ec8bd90e2a15dc4348055086e150425f8acd1eae2c247b7915d1e02) (ReplayFast.packedGroup 6 0x3e404082a1032e074c2a383790caa00dc4a587430e0243948928e4f087e23ec77588450b061ca425f87e5228643b4326861f1e0239f47e586ed20c20d6c1a282991fc626244c68c7f122e01544e385ed0a6a390c4a382ad1ffd3fee4a88e3f0d72085c73080d3143229f44718c251e5a32bc74f8d0b19860f647fd80d3143229f44718c251e5a32bc6618fe3179242f43688ac10dda0e1c5d390af001616147b7870120fe446421f4ffb9ff642bc37682991eae245c7f28a5b198639845dd8cbd1d2606b43c18443125e270c264861506fa213c3b44fe5887e0f64860898903323f9484e857721ce407a810c9a322ba24ac7308bbb042e42ec0698a1914fa238c61289b7203a0ea43e98f2d195e3a7c6858cc3197a3a9c64390211c7a34cc69a91491b12362c6e58dcf21261da45ef8a5b0e2a213c2bb837d086e1cb407c80810542065c0e9854706f2195401b894b0e861c0487291251c9e10fc47d88450b061ca425f87e5229e193445986ed1cfa0a641ad80eb0642263402a85ed2186419c87451499c7a42ec0698a1914fa238c6128cc307b2452486090af14b6330c1ec903f0542074c1bc80370e8642ec80e8f31195e22cc5858f4d1d3e342c37682991eae03ac3aa832121360d6c4c681ad0f06110c49789c30992352c6a48223134645744958e611776085c1d48cbd1fda1f4c85d8cc307b23d3484d835b01a6286453e88e3184a2f644d1915d12560ea464b8f2d1d4e455c883816700aa36b47a6903f054223ec81688450b061ca430684bf0352150421b857720a6439c80490d10fc6346451e853504e23d7455791049fdb10fc30a837d109e1da28a4c9a322ba24ac7b7915714b53fee7b787011ff5426e7fc909d21353fee7fd8a5a9c7b0ea410b89a322ba24ac71e8c871b122f7c52d8e61177632f43b4884f06fa424c38a8577086e03e415081d306f200dc3a190e5087e3a7c657901d19861cb404081970a8e19544a587011c9e23ec42285830e5212fc8a190ed0c3e45246c587e50c9a39f47968eeb0fa63f2c6d6834508960ecc4d68ee50e6a31fc29a8c6910f62f3c5de851706b626342f68d0b0dda0a6485d80d3143229f44718c251c22144c71783851e0241845f888b3153a385c1ca8fed136e44946e88dcf1b9640846418e470752085c4d1915d125638f46438d8917be296c7308bbb197a1da4427837d21261c542bb843701f20a840e98379006e1d0c872843f1b5a407480c8e3d14b6085c4d1915d125639845dd8cbd0ed2213c1be872d0102065c2a3865512961c0484987150aee10dc07c82a11c22144c71783851c2e37446e590bb01a6286453e88e3184a0ea43e98f2d1e6232bc74f8d0b19863bac7bd864d14e23c047e588d315f641841a290a510f6114445986ed21fa2f3c5a58b0b05322ef407a8f4d075a402482281a70351391e02a8acd04f6391c8338603208a442c09d82e90af23fdc799898a9c9f2a840b381ad06b61e0c7da8443059e24bc60489c30b6213247278e8183b22e72872c5a513ba2dd4639833d0fe2229c1fd8615173a132472789c30b6224bc6048443059e1e0c7da81ad131a0d6a7bdd0bb01a6286453e88e3184a26dc5aa87e5097e1ca42c1884511f6059c1ad8ddb1ef643947404e3d9986296c4d1915d125639845dd8217075238f48968caf203a330c85d80d3143229f44718c2507b22f643268feb215e3cc44598b0b1e9a296c86089a322ba24ac1d48f2d1b5a455c54e91070d8601542958ff51c06438a71ec43f1d2606b43c18443125e270c264861506fa108c42789031c79455e10b8e61177632f4380894b0caa151c0cb80810e5a0df44278768a25b3a7c657901d198642ec0698a1914fa238c61283d917b219347f590af1e6222cc5858f4d1a161bb414c90c1225a40fc15081d32042268c8ae892b1cc2085c1d487d31e5a2e8c18689891b66455c21f907f0e022a7489b91070d860afc2958ff51c1a3a4c2f690c1131237f466188e3184a42bc5f88ead1a16251c806807d027e3b3447b8f6b05f63a0c3d98d15228603447df84bf1612447a7f5ccc307b2085c4d1915d125639847b78701177632f452d894b0caa151c0cb80810e5a0df442787689c8f391c6dc8988a25b330c1ec903f0542074c1bc80370e8642ec0698a1914fa238c612901d134645744958e611776085c1d48f31195e3a7c6858cbd225a42bc52d88b30dda452458582991e9a3d5c7f58caf203a330c85d80d3143229f44718c2507b22f64326912d215e36bc79888b316163d348608f411b8240fc15081d3134645744958e61042e0ea47ad8ba31312455c21f907f0e022a7489b86c3057e14ac3af8dfd1fea070c6088179064a05340078c550ec93fae7f58daf1e9a42ec0698a1914fa238c6128cc307b22f643268a5b2182085c1d48f2d226a42ec0698a1914fa238c6128cc307b22f6452d8e611776085c65e91070e02252c32a8547032e0204396837d109e1da289ac0551ff61c0454e86c30a563fd470190e29fd710fc13d8feb06b626340d68783088624bc4e184c90c2a0df442787689fd7359c6b48dc31b8e41143e583b3124a363273fcdaf1e8237046348aaf0ca2257c6084ffb9cc22eec65e894b0caa151c0cb80810e5a0df44278768a2af430466190bb01a6286453e88e3184a0f6485783a91e5a455c39484bf0a82)))) (q (q (ReplayFast.packedGroup 6 0x439c89950b9a0a634d47708edf1db206a485c849b06b238c4700903301a1425684a81a8a12301d41c882709c5334944c4849b142e38a2814ccbd0e02252c32a8547032e0204588858d1ed21da27d3c2fb0f65420e66183d91ede1c04841507f8d0a262284ecc1713113f767758c7f068a1a144c44ff99b8231a43b28c17131142068ae88cf1e5a325c1d489a32176085c79b84e919aa44bc883805519860f6474f89ab096a24ac73090811eaa034c50c8a7d11c6309481f82a11ede42bc1a391311ff142063809081042e268c8ae88cf1e5a325c1d490bb1e6e13a466a912f220e01544d5892b1cc23f7425a8f5501a6286453e88e3184a330c1ec8bd90c9a3a7c5739115215e0d1c898909d0aee439c83f5115a22a3f2c7d3510781a6286453e88e3184a330c1ec8bd9197a21a4883870114b6252c32a8547032e02048149091087e2c442c68f690ed140a63808a5b129619542a381970102350465e90290aee439c77590ed0aee439c63481a11ca2450c8125029887e2c442c69028a267376413850919b6a251c5738fe09ff707b45028b62a04b251c5738fe0a0ff1c046a08d3520fe3d548128abb226141fe4958e611fba41fc573843f128e36d477590ed034231a454e86c30a5639447098395092238c48a1894715ce3f74730892b204a2aec7fd50ed8a6a31fc1a281ed04e1450e6e08765032228ea728ce191bb209c2897d15d119e33542748f37042e42ec4d183a90fa6325c7968e9f225e38442898e2f224a01547288a5b190e36245ef8cbd0ed23a7c6618f5521261c542bb843701f20a8470885131c5e26ac2e184b5125639845dd884f06fa1cb404081970a8e19544a587011c9e23ec81688450b061ca425f87e5228643b432690910c3e1ecc1a391329ca3424c38a8577086e03e415081d306f200dc3a18e511b5a10fc83a906911f621142c18729097e1f943268e7d06b626342f68daf128d394684987150aee10dc07c82a103a60de401b87431c22144c7178a5b197a1da46e68dcb1b1636246618e510b061ca430684bf0dae1f948a190ed0c9a424430f8e7d0f660d1c1ad898d035a1e0c221892f138613245668c2b098e0ab456583b30a6a2d2c4d6860b18fe116c77290211dd63f2c1a25021887e41d430a85ed06fa251c4278dc10eca20545dd80d11cc224ac87d8b930352300c76e85e90c4631ea728ca5b209e385c6e68dcb1b12211447d8aa120d210fc728816706b63ed41678e7906fa1cb404081970a8e19544a585ed2042251a897d15d09d20ea46618e93225e251c2f68e3f14b6252c32a8547032e020410b8cbd1b5a10fc588858d1ed21da271fd0bb19860f6471f915d119e034c50c8a7d11c630945ec910700aa2b343268f6f153a1b0c2958ff51c06296c74984e9225e251c2f6894b0caa151c0cb80812182085c1d48f2d2226163458890e3087d4546827870115ce41d44a38db5087d42968278e171b9a372c3808e5120ea10fa728cae7128e40867758acd1ffe131c15683b30a6a31bc63f87e32041449684987150aee296c65e8769209e362c6c480d3143229f44718c25136e330c51c8869224a29c472887e50e022b9c4699091097e41d44a58947214a1ecc584843f0caa0d1c7758db50a8e065c040872d1f960df41a28e79109e000c22882cf17760c945a58e6b1cc227dc07a892b21f606a47fd8b931ae601d457084ba9ff73d543ed9133a26631ea810cfe720422d8c8ac80751bee377a810c1ed2041444e65e8f690ed144be74f8c972176457466a88cf19860f6471f912f01a6286453e88e3184a2f643268f6f153a1b0c2958ff5220e015479b8daf222540866ef8e719b86371414d5113959a444a897c0d3143229f44718c2517b2441c02a8f6f0c9a40fc1508f550b8612d48978ff9a13a40b47fc816706b5451678f856d1c062a52885c3b318de377a71fc7010752085c52d894b0caa151c0cb8081197a38fc66190bb01a6286453e88e3184a0f645ec8f2d0752085c8ae910b119e13a479b91451b5a085c8ae84e91ce2085c85d8f2d0752457488590c109d23cdc6e090210eca305c4c44e71928e2b9c7f0514580aa21a42bb90531c92395c6d690e71dd643048a2827103da2a741a28e7118fe0e1429a8e2f18d2144c7fd8dc10eca070c4c44ffb928e2b9c7f04e3f887e2c442c69028a28b3bac8a2849b00660d12810ceeb18d214d463f83450d0a2622885c70101a6286453e88e3184a330c1ec8bd90c9a1c542bb8869221644547e58fa715ce3f82885d10b087d420e65e8a5b129619542a3819701022c442c68f690ed1442e65e90290b1a2c4404081970a8e19544a58a5a9f4f3bac467805509d23cdc4a38dc11b6a0d142258c7f076614d43798c691f4e442c8418764a2bb085c4d1915d125639845dd8fdd2176034c50c8a7d11c630941d487d3195e3a7c6858cc3197a321c8108cf319f6340c68484fd12a238fc35c8ffb1a6634d43aa82990dda454438a8577086e453c25f87290b06211447d907922a238ec5ec8f6f0c9a2b9c7809091128e24442ca89890a1637f40cc8a07202941e61ec8d890ed22f7c52d884f1c9e41e41be4ffb92a238fc35c8e611776085c0698a1914fa238c61289b71e5a32bc74f8d0b198632f46438ffb1b12372c6e68e1121261da45ef8a5b0a261c544278e2f0aee0df41c284370e5a) (q (ReplayFast.packedGroup 6 0x370c7d791451ab6149a721c5b70e5d3f8e7a0807d05de1b7a830cf99208938c67738e309f13397c35e8f8906fa085a824cf3d13213eee6df87f31afe39b284acf3d0b51405680a8443125e270c26481d9042e2e7472f86bd1982331c19b90950ed1435682688c114b609dc359870121aa252c16786551f76151c82482169f733bac79d82cd1f7143966fe8aac9f0b3e145245113889223f2892ca811a024492861c5e914fa227c471501b9dca11dc4d64c899e9605127ecc79106c615c47ec8c89190a406a7eccfd921853a0649789c309923a02717c1d31c930a8481fd03f01f210dc72483851c5e15dc8898714a02b39f43c18a5aa0f310dc2a0504d94b641347bf4c919922204c54e4c91970e3242871c82301723a4e3448e2d8c561f0c7164e7d835a3fd67fa8e7d1f463a4a889cfa307b13fd68498e7c992311cc3b1818d104602e4344862b0f8638b602d88c11cf13f867f088c10d6635a41ad4e679cce085a7f0cfe1042d419642c90650b2943567da835a9efb3df486a8e2c9efb359c1ad4e678b1a399a716cfe1042d396e72d8e2c9c7f38fc7be8c91190a408271fcc8d204a2f7a810cc291cd540968129021021e2c142275021a042293450a810ea0430004596844ea04b409481080010e7e113a810ca4d082e043a812c10f039e113a84ac041120544ce7b183429cbf3ed41678d691ace20246048af31cbe2f7a85cce670b1a085a7cecedd06da1862876c3651a1213145408ce712a243b47ce4e299e821d927cacdc71b863e52876c957162a00ea718cf511b92370c0c28f2513a936564b7873520fd39262bb8e491b2a2a7283fcf3b1dd63cc483f8a42a05336fc798875f017e019c857876a9ff31e0c2214fa39a7a34ec69b8fa29ca33d9446d4e5d9cba0cda7eecd791af61c62726cf3505c93da676a813f1a020aaa7bfc2170b1a3dfc7b48e4ca18335fc6fe8dbf0fe608641f490afa07a08ea7b7cdcb1ba2266a88ac8e11df62e4a841cc090e1942065d388b719f141d603d84c318523d9a7e5cf3d0e0d42464db8c249e03238c53e502d99d20ac2815d02b0729393e7a58dc51b8e0dfa8a8cf3b22a13e566fe8f949cfb1c542bb843701f20a840e98379006e1d0c550898d11f60d6c4228e7d0b06193439487e5097d430e095857114d62b1c6418e2c9c6b34547d1cfa31c77395c7ba5065a0ca38ea73dc5951a1a344469b8d3b1cf638d43d9834701a23b741145071a0e21cb2851c51311ee281c8514f898846240c19b4e399b823d0451d4f6b9b8e370c701878d13353dde69e8e7b1eee0e5273bc2770e0139e67f082169f77362c6c484231f7639e457983371cbe240c73b8bde9c5f385470882fb1c5e3dac71c504d8242413284ec5b708c541fe7c58a4aa2a327947254e459a163d046808ecd0afa3912834c5531dfa2d8289ccf411daa337c67386dea24b3d0476a9124a29f39d45e382a8a09f37f419680ad182142966fe832d171a3042892ca6d1d961b7a883ceeb14963e2c7364f8d9ce23e347364fb188b63ec4736512f9e6a326c1c74e539ca609aa8aed15d119e33542748f37042e42ec4d183a90fa6325c7968e9f190e44bc69991071b1238548498bdf11ee1c547b5857705f610dc89280f900aa0a848528d351c2e0e540698a1914fa238c61289b716aa09340528a9d00d2424c38a8577086e34cc70a88f7209e330c1a3914f140e12fc28587290b2a160c89c8c57108a0d6c07288fb20d2059c21f915115ce3bac83f8947068a370484e8f88a14b429452d8d8921860df43968081032e151c32a894b0e023d544d584b5125644c48168e4ea1873d5465e87691cf2213c1678bbb1f6a39841ad892b21860a4c89850a5a14a424c38a8577086e03e415081d306f200dc3a18d351c2e0e546998e1511ee3dac17d8385092237346e58d8b1b122b3461584c7055a2b2c1d98535169626b43f1845b1ce20d6c772898d02ce23ec42285830e5212fc3f2864d14e23c0457d891121223f2c21f90750bda251c6e0909d1b5e1d92883d15d119e3cb464b87d3075242ec10b8f3709d23354897910700aa330c0698cbd2102420c840915d119e3cb464b87d3075242ec10b8f3709d23354897910700aa330c1ec80d3143229f44718c251d3e44547b790af068e2b346d68f6f21823bac81f82a11a823f7429a81a11ca23bac6e18dc5053603d45a5907f08a20d12728c35b02ce23ec42285830e52183425f86d70a8210dc2bb905321ce3944709907f068a112c22883b3169631bc07a8c2100ea3f9c1ac849b1bbe06a48988edf0b3e00142a885e8a22b45744678f2d075242ec10b8f3709d244bc883805501a644548608dad042e3f7429a8ff9128e2b9c7f05115943229f44718c2519860f645ec864d222a2b9c7f05083887e420c8608a5b20523a4c7188dbd131140a66618a1914fa238c61283d9210642bc43e834714b6430481f82a11a8234d46998e9f1a1632f48148a9d0d863a4c566852b21da14d43f18e7106b6059c47d88450b061ca430684bf0dae150421b90531c5242e426a8f6522660e54248838505f63dac47b909515962d2c22d91431c6143b66618a5b1d2632f47fc89470bda252c32a8547032e0204588858d1ed21da2819cae7128d38c64a385ed129619542a3819701022c442c68f690ed1425630889fd0cea09fc84a51338aee) (ReplayFast.packedGroup 6 0x495e79c8a84a4ab3ce434a52539e82370432852519e8237045ab524f9e7e0a92926cf5f08e1492e7978d790c2549267758f3b14953ff679d8ffc9adb3cec7758d6ca48f3cec775834499773cec775865a9f6f36fc7988fb69e93371c7a48dd112413d3e7a78cbb17dd491603d85d1158e20248b14ee99d4a25fc45f8ee8a4873a9437f8ee89d2f32ec74b4e5b98522b1c5bf8e5aa48333f446881cd11bd48fe67e8b0311bd419e68c819515ca419a91ecd190b6e1bf4833523b9a3211241609066a47334644bf88bd20cd48de68c84db20cd48d668c81ab20cd39f652d82351cfa1e0c4394ff994b639f47fc5087887e421c26486149cc710fc73181030dc9416e10b905b0ed138ce71982169d033a0410b5233842e0df42115231842e163431a522f866e24ac3a485b09cc30cdc49589031cc1324619b874902e53a1e1ca851301a223dc7438c91029e18ea648c9a1192144fe1ca913f1311408e8118394a45b0e5421483a6a0f3126c02a895d1471414e24d83d920a641e2915c49b00aa414c4345047a08e126a81ad03509353bbe1ec80551dde1502724c3d90aee41e2845d08b07b1438e87183bb07b138b60d482bf1c5a2c2409e4e939d260b9c0d44e89835239247444e2f9c5e1e9c15f5121857e448471650a986b642a40b3522980821da2913c51301a21cdc4bc50b1a162144a7d3cfa701a140fe81f86d70bd1489644f85e8a0a32a7482882709d1b2a744c48e8d0d8540e681c8a9ca4472a7403480a4a4432bec13850e7a1ce09c290fc0550aee21a289dc05514e228e27facff52275345e4688bdd1a2d33e646886f519f1487646883c6a43723444e252198dd21fa468b4ebb8dd211ac75d52178dd200c290ac6e91829484e37480c09c3306544e98e189bbf06543358ddea42306543eb520f832a31f2906c1951869482e2db82391bbd36ae2db81511b553b962db891d1dc948262db8a34a40f16dc23e52058b6e0faa901c5b70a4d480622484611bbd323e224878f191d47fe22480f11dc947f622482e2a3f7112449f51f988920c228fbc10114ce3aea8fac10117c147ce08082a29a7f2e5c52a8d3ea3e32e5c07e8d16a3df2e5c56e8cf89fdf2e5c2f18feea3db2e5c30251eb972e11fa8f4cb970fd93c2633382c71e11479e333897b1b553636333864b1b19479633382071dc9478e3338976a3c3199c0f751df8cce1b8a8eec6671665476e3338c12a3b311dc3798e18a3af11dc2d18162a3ab11dc4928d8ca3a711dc4a98c8ea3a311dc30e51cf88ee092a8e6c47703ed472e23b8b4ea39311dc41e51c788ee17328e2c4771859470e3dc89bb1a2d47063dc8435146546fe3dc8424a37b1ee456151bb8f721eb28dcc6f708ae34fa8dbc6f7003e3aea7f2c6f715823f928dac6f7127946ce4958311074146c649585230b6146be4958bbb1cc1420e5ef87eb094e06d27eccbdf0fd6420c7ec51ad92fe2b6c70c51ab92fe00546ef51a992fe2de478451a792fe1a8c6d551a592fe0cbc6c651a392fe1f7477251a192fe278a8cfc97f0ab146764bf820c9fdb0c047f6519b93ae3fba8ccc87d1fdd465e08a8d3ea32b08c469f51938cc634fa8c8c5451a2d463e62f8ebaa31b0f2c75d518b857633e28c4c5db19f1461e5698a32a30b26c47f251838dda3f92667c1c9199d46063048ccea2ff068470c517d87a238628bdc5df1c3145e652e8ddea2ef13847845175952236aa8b9c2111b1945c63b08d8ca2df2d4c6c6516d8eb63b928b5ca29178945a61268b54a2cf286406951658a4605ca731cc2f1cc545862f99160a2c72bcc8b0c4e71cb53e367a38f8ca2a73cec8a9514f9e76453a7f3cf471fcd3eae7988faaa2973d1c68c8e0122953e767b18f9ca09f36cc827515f9e7a3b2c12e864f0e0d3ffe7ad8ffea1f73cd487d51319ea244c27a9cf53152545567a98596a1bf3d44002515b9eca0a3a853cf5b00fd427e7ad83f8a16b3d2c1bf4e739e96163a7c1cf4b12e139967a58a86a04f3cdc42b50779e622d6a83dcf310ed535be7988a42a06f3d743d150f59e9a1baa877cf5505b1422679e816a9e0b3cdc02351099e7a2a8a870cf3d0d6d44067b18618a0273d442f050739ec624da879cf5113a93f3e7a881a29f673d441e94fd59eb627f28a0cf3509f538de79a80b6a18b3d6c3084fa59eb630aa82fcf5314ed42867a98134a2073d1c25d4e699e8e308285fcf47053539567a380749ee73cd43d24fc59e8e1b4a647cc8f0add3db67b18c329d2b3cf416550eb9eba284a805cf630ee544d67b1810aa23f3cdc62a4fbf9e6e109a741cf5b1891403679a838e9d5b3d6c12c51379eb61a3a7f5cf5b090944b67a882289fef3d8c1ff50fd9ec620ba7bdcebf144d40667b28ab69c8f3d9444751059eb62122868cf5b0075402668c8a3ca2af3cc45854fed9a86260a6a4cf4b01c1426e7a58b3ea1d33d2c48650679dda02528a4cf47113138f679882189fc73b547f14e299b8238a280fcdcd1eb224027b4cf411ed13f9668582989cf73d4473d502d9e7640b28accf4722b139c67a38e70a2873d048a1505d9eca4172725cf3b1c95434e7a890d2a11f3d4484750699ec641a288acf3522293ba66c08ee89fdf3b5c7f751199ea2293c75c865ea2a336dc8a85025a04a130a85ecdc11e2a38a28a7cce91d9e453a6adc1a9161229f28a2cd411b8e))) (q (ReplayFast.packedGroup 6 0x4af486e8f551cbe37246e393491fea0c6c9a881331d324d2c2eb90f6a6932fc470a8e11267e4d229b0ce151c224d7e9a99022a6bb1c049ac5353a6a63de29adce5f26ae3e029acce5f1f02443c8389357a0b632f496c5355a21a3e9c9a9cd331ee94d46627922f23624d3e65e9228a69b4064929534b99662f248c15349a68e497c9318cf11a023acc8c18bc91f254d1e99f8bf1268e4cfc5b28bf119662f248c190d11d723acc6ae92611eea33cc9758f70a68f3e4c680813f24c23dd475a8eb31ee24d160759183268733dc8cc53419a022a0492f4ce7a67e2d945f890d10f0e339c7ba925f24c63dc46798eb523314cfe33f8411267b3dd47b85331a2ce3d546ee8dc91b86410c865908f1ab629d4998902aa677120474653399bb6375c98953379b8e370c99acdfd13354cce6e28dc3220616bc7e253319b8a370c4038a792205339624091eca1db331c6568d091daa43b46638cc5195a342476a8ce319ca09e492f82a903260efc8f48ea7250a33e43d4932ea1db455c41288a1184e47cc8f480bb24c243b47589081970a4202997cb8521a14cb67209246a0af187c33f841120ad4cae5f888b31a1235a46b18cc5198e4c0454081691952497c8b189931936461a994cf792056235c79082532502196489a4e35a64e44a45b28bf11f26376c6eb925f0b12339c86887d51c6a439c8235327a252376c6eb867f082238d48739046a64b41c49195323998e33146b48d63260a3e4c656915713464c8664c9162a63f371c6e18dfd138e266a98ecd691f6a358c949d083190e322c6469292a6372b349865319a466443c83853179a2a439c83c531583324c32989cd152623439c823530f9bb64ae2986d02f1e5a39c2985c1991d194c268388e77a2ce39dc88753079d1612fc73c8e931ab64ace959908aa60b331c6628d691ac64c0465493039116458a980cd0302d2455a95ed2fd1bb6375c95e52ffa5fa376c910913aa5fb39e484890e31e024aca97dcdc91b863ca480952f99e124a267559288a5ef45a46ed9050a5eb0be465d523d9c02024c91e50a19b92371485052f39ba6411a950d2a11992330c9148e60a5e33e8c38a52ef87ca13ac85352d79e421e3457f928125ad4bb6614807b204a4792975c7d50cfe4662974cf1b19754b9e3079252a5cb2c6465d52e39bb2439a92bccc31992416c72e50f589124972641cff5221d33b67558e0b08920c7c074521d9c2245ba8f6d135200e0fa28f5cdb30ebe019a8ddc75f182149a66548d090ae622cc7c98169192e455c5f88a8124be3b247608ecd1d6a351c934885d0482119c00d91bb23d647b490e8ced243242b4804521da43a3e4c4e58c8321ea39440c59257049d43be8a390df0aa243ba970d05b1cb94b7e9198e60a5bb437481c52b79dc24ada96dc7871fd542067c992850142420296cd2331fad4b5e32c9132a5ab48a47eb52d1a4664b42969ce33246232f472e52d19cc24b1c8d752cf9b623c6c7dc52cda2ca313c9148cbd19214b2e6438c8b259330a492252c7997a416a871d09121c63c04962d16721a94b0e5f88d290faa17d48cc8eb524c13fbe3aa8feea5833b8c80452bf817e41da6f8c61f1be14af668a922120694aee7b88d391ee94ae6873921ea56f437c89885511e9d4ad67e9904aa567459c7b3516b97e2187c8fa8f711f4e00ac76c919aa0bf261c82f5299a53234f469d8d3722d643747078e1321614ac66868d0f1d5a220489b52af998648c472e4f6784ee435c380907d1ecd4ab672f91aa9acb35947bc52ab998639749508cc924523f5c72f90a920b61c0483e529fa0e242a494f52a99b02360c72652a79a7634dc952cfa7221a35967068f749fb33f646b287eb101206d26b2cd611aca39aa951d2291cc14a867fc8e80a53f1c04887529d9e26492294dcbb524e53d9e6618f88999748cc7eb4ccd999a332c81282a91ecd4a6669d8d370c3e415a94bd2971992416a94bccc31cb94a566da908d1ccd36967a38f511b49436e7a38eeb21b5458603d85d1158e2f7c3f58311133221fc8b050ed9e823d6c87651119e8e44427b3cc2900f63d9a883cdb71e76441a7e1cdbd1eb63f0a6a9cd191bf2354a7e8cf311e763f428b1c07b0ba22b1c5ef84a722c54a4e03d85d1158e1fac02f9160a5233b547a084890dbd418e6d99062a19f17c47a390cea0033cc46fe90009f7b37ec6d98fbc99d733ac468876f17cd4a3e75586e91122205a6bacd41032a2eac6ba528d9d56040455c8816a5173aac5cb86cb102d4a2670584770a5a03a2943ceab0f7201b440b528599d61ee42a48be6a5073aac37b84b3102d4a066a0897f0b3235d293fce0b12fe245407450099d52088c804527d9d560a4440b527b99d60cfc5f352799a8203246ba52779a821edc6ba4f7b9c0a097c7bd52759c0a01147bd4f9d9da63e72852c9c71b6642927e4cdb71e763c6c6bf8eeb1e62201c2eb8a791f920d127fdceeb1e7617c47fd50cd9a821e3486652739b063ccc0b252719b063ccc3e0526f9c0e3d84399511b9c0e446a936ce071ec207827a2cf451b8a23d273acce91e7639d2689cf591b9a036a72ccd131cb149ae6968f6110a149a66868f570409499e6868f57085949967ab8dcb0e11498e76a8f411145498676a8f4100f9497e76a8f410989497676a8f410555496e76a8f410dbd49667038f61162d) (q (ReplayFast.packedGroup 6 0x397c6e48dc3197a48a48b2931d264233ec6838d03210e42cc7c98f131ffe3fe474084bf22ce3d5472f8ddb1b92370c6b1934b1d4a3a8474c8d5b26a2423c54b859b02b212549c290c923c2483484b8843249249647758d691b92370c7928f1b202649242cd849505f24be292cc2f924b242827ffd2ff1686271c7ff9351114a4dac7c7891726754c567eb8c9124524c74662931525fa4bdc24790b3138e429c98d86e0a62b4c549a88f1527120aa46d78f2d07524e2c84353938d0a4e1a9c8d0931b8a35a46b38dc322de40bc98590bea71f397c6b48d63168648a49a88cc5198e4c0e4d19302a71b1d7c739538ba70e1a1485953899ff24bf497b8f2d0512421c6da93870d0a42ca9c3cdc51b864cb48815315a6663d5497e92f71e6a447c0a6931521654cee8478d5aa14342849395375a5fa4bdc8329299216e443c894870104ee459c780908b1c2238546f853859e323d542cd9099180e38da801cd3d257a4ce4849908b1e02459c13b8701221e41c49ad53219956330465f8d691ac6455c80e9320a6674ccc7d1909320064ce48458f0122ce09dc380910f20e24d6a801d333216e3fe474090931d1612fc7d18e5f1bba400c7bc935b20e2443c380827722ce3c04845938526663e8c849900326b641c4887870104ee459c780908b1ff23a0472f932926ea4ccc7d19093216e37748018f792046395c7ba935b20e2443c380827722ce3c0484593271d1612fc8328b6517e23d547018f6b1ab6044453a90d12056175c6ae8f2124be498c99d8ebd1d1a33ec46b91eca70b320c18d820326a24c3c0998f6b1ab533d667a9182a70734049c0c13f24bd3dae6bf8f551b92370c3c6908f152e480c2eb8f6aa6533e8c84990b71bba3de48118e571eea4d6c838910f0e0209dc8b38f0121163fe48328bf11d1612fc7aa8ecb1fc6341474690871c064cc498781330156356c815878d1e364ca2998cd691ace371c6e18faf240645ba9bfc0df260e432c84750039bba4ccc85b902321263e8c6998f7526fa4ddc838935aa6ef3fe47408e8b097e3d5472f8ddd1ad2359c8878c830e020c6c101827722e64d448b3920f1e02422c9878133187a02ac6ad922520563c945448f170f3a44ca9becddd216e408c6998f751ff241948498fa31eaa397c9be8cf319f634046828f931d1a1fcc6fe937726f64b64843937920064baa9bbcff91d02419472f8ddd26b641c4843910f0e0209dc8b38f012116400c9759374a6fb42dc7fc8e8120ca2fc472f937d1eae4ddc930925f1d6a3acc8cc8cf71a52460c7c98fd7150248a29bed0b721263e8c9be844126fe3fe48328bf11d1612fc6b48d6722ce3c04845930f0cfe4984764935b210e4cc48b8537f84ee1c04887907126b54df66ee90b7204634cc7ba8ff91d0241945f890931d1612fc7aa8e5f1ad237246b38dc326fa4dfc7fc8e8b097e41945f88d691ace19fc9308ec926b641c4843910f0e0209dc9989170a6ff4c3c3a7935b23aa4d448388495098e3b2c887908f24c21c047b28277214e459c13f8f011ab62834912537da1263e8c8458f0122ce09dc380910f20e24d6a9bdc75526d54de66b48d6720e2443c380827722ce3c04845930f214a40f48b95003a04634cc7ba8ebf1db240ac4b08f1b04a647b29bbcddd216e408c6998f751ff23a0483290931f46397c7b2867f1d1a4ddc6b48d67200641c4887870104ee459c780908b261e45bc80290a4a00736fc72f8dc71b864b6474c9183196a32cc19687f31bfa2ab48018c10a6ef4d6c838910f0e0209dc8b38f0121164dd6987935d8e9e4d42999cf5525fa4bdc72f8ddd22524af43f290dd097e366c99991290fca12fc6cd935d1b964aac9ad908b20e23c048b382770e02443a999d2ff08821d3c10192ab26b641c49b68ff919063a049a8910f1d961c0413b91671e02422c6e68e111c2a4d846f88bf126de3dd47b8937324c23d9401590a71f4e1b84817933309024da29b9cdc91b8633cc68093371f26037c7d490cb114a423c8538d5b1eca4dc62978ee19dc246629b7cf5525fa4bdc6e48dc31a664cdc85980df1f52432c452908f214e356c4f8836d22194cde97e92f7216635fc99b53699bba4bf49b492f6a6db4d6c83887e5097e366c9558dcb21163c048b382770e02443a9b5ce991966460a9b4cfe31eea408c85953679a5246629a3cab1178e0aa2673cbf1267e339c9148fd7268e497c9318cf11d0b3acc8c15349a4c23414887908ca6bb4d7413b91671e0244a43f284bf1b36377497e92f7257a4374955908b1c2238546f8935d04ee459c78091290fca12fc6cd92ab21163fe47408e151c2237349ac8ddd25fa4bdc95e90dd1eaa397c6e48dc31ac64d247eb92291d0a4d7413b91671e0244a43f284bf1b364aac8458ff91d02397c9a48fd72452377495e93611c2a38449ad907125fa4bdc86e8f551b92370c69993630636320c67381111ab635fc859908f20d63e52742cf751ee24d947fa831b26a204cc61e80ab1ab648947428fa6a6cb2fc470a8e11267e339c9a087d51f254d8e78091290fca12fc6cd92ab21163fe47408e111b9a377497e92f7257a43747aa8e5f1b92370c6b19351026630f40558d5b244a4434742d08f0b3612548f0909721423a141c19270a6934d7413b91671e0244a43f284bf1b364aac8458ff91d024d646ee92fd25ee) (ReplayFast.packedGroup 6 0x4c3613b90d52066422c5a193511d32460c7ab930d272e2a5c9ca908f122e3a4a9d4d16704ed4c269998f5522524db68498f4d1ad2359c986916ea6fb4df473b907126b54df69be82770e024d6c8879070a6fb4e6c661937d26664db498492ff0fca12fc9d48ddd25fa4bdc86e8f4d1eaa3ffc72f8dc51b92371c6e191671e02422c6e58e111c2a4d846f890f71b92370c75093371ab543de9a5931521ee037c099904326a205c485f5309a6fa4cac780930926b54db69be87e5097e4ea46ee92fd25ee43749cd8cc326663d347aa936d26ba4d6c765907126ea443c5f8870104ee459c780908b1b9a384470a936126de3dd47b8937326f6498498a8f6527394df69d4939b266637748949093216e4df483290231cae4ca47bc8bf11eea4d6c838910f0e0209dc9ae930f03e6035c9c091671d1612fc7508f6b1ab54e069a591831f2633c49c0535d9ffe4d7472f53a9a7364ea49998e4f04ee1c049ad910f20e14ec6655907126ea4ebc9cb9394a75f3d5c33a91831d423a4a9d6c2770e02443c8385325a2ca443c99253aba07a3042727c7e5097e377465e8cbf19863d547ff8d691f6a459c780908b1b9637349b0922922ca420c9b4cf4d1b8a370c9b491671e9a4bf497b81492166445c6e28dc30ebe393c17b90431e5a42fa9b4d31501be410c79690be9d0b2fc46848cab1d0a49829d4d12921264ccc7a68f551b8a35a46b38dc322de40bc79690bea74f3d5c33a91831d42356a9cbcdc51b864e5a835d0b720ca2fc46ee9023197e397c6b48fb522ca46c48418e991d963424655918324c23f8c6a38e3aa7373ffc6278e5f25b23244838939b1cee41ac9d391290fca12fc6cd92ab1ffe313c648939b1cbe4b648388e7720d64e9c9d48fff189e32449cd8e5f25b241c473b906b04063fd49b453a9a5fe4ea49d391290fca12fc6ee92fd25ee397c96c90711cee43747aa8fff189e37246e1935921163fd46e58e1521aa4d8418d9167245e4d8c09980ab1a66356c7ba908f1f4e05648598f1707de3c94907848122694ea6780916704ee1c0488753a79cbe4b648388e771ffe313c6ee8fa3212642dc8878e8b20464ddc6418701097e3dd418d820304ee34cc91791671ef23c04845930f02664e8e7b58d5aa0d741ac89487e5097e366c95593a320d644a472f92d920e2422c780916704ee1c0488753a5817e38f29b4ce5f25b2443c83853a3a0d644a43f284bf1cbe4b648388ddd25fa4bdc86e937517e23ffc6278c9127363f5c9998f4d1b8a371c6e58dcd21aa4d849149167274643548b38fff1cbe37749b08e151c2237346e5906b22521f9425f92d920e24bf497b90dd26ea2fc46278c9127364ccc7a68f550e9e48bc765936f1eea35fc7b8937324c24da47b2939d1f294e8e97f81f326823e4c6bf86992166445c7ca80bf0f963e7c7c1539da14e4e467d488a4a0d73ffc6278c912736397c9998f4d1eaa37146b48d671b86424c9be9329245e05c48b7902f217d4cde99b906b211d4e6e72f92d920e239dc72f933327364c7496c907127224e7489487e5097e366c7a68f5522ce3c049ac8ff5273e4bfc58a8ba3222e4e84955908a9cef4af499c932b1e0239da9d0d2fd25ee37746e28dc71b9637349b0931521661f2c3af8f9f21694e7e8b38f010fca12fc6cd8f4d091e4aac8458dcb1b9a429c98686e0a73b3d347aa8d691ace424c986916ea72f4e5c06f5259826643da9ccd0431f894e6e72f939b257a4ce49958f0122ce09dc380910f20e24b629cdcfff189e324472f92d927364e6489487e5097e366c6ee92fd25ee437472f92d920e24dd45f88fd7263a34247ff8f4126663d347aa91671e0248a4955908b1e5a4be47088e1526c23fe473890870a72478c7828f1924b236e4859539b84ee1c048879070a2a7301c8a95399a6663d347aa8d691ace424c8b7902f1e5a39c29cbd0431e5a42fa9cacdc71b86411298acdc71b864112999d333262a4e549c99395197a3ffc9149164a727377497e92f72006437498e8d09264222cc9ba907126b547866ee90b7204649847f191e09c6b42dc6ee92fd25ee4374838937517e238d49308e8d19f634148438f19180e4e4a71acddd1d7a3b34764902b210e29e46d68c07270d4e5672f92d920e24e5498a933320063ffc6278c91263a459c7808f551ff2428498a933320063ffc6ee92fd25ee437472f92d920e24dd46278c91263a3f5c7aa9129270a4c3c71a9228a72b09dc380910ea71738dc9c4cf0722694cee4d1888b055142863f284bf1b363cb46848fff189e32446ee92fd25ee437472f92d920e24dd45f888b31fae4aac914908b2646384470a922f25f2421c78c8dad24b14be66638cc51ad2358c14483a922c549666ee92fd25ee43749c3868514f24da47669354a6573e8c849908a9c6b34249958e34a41b377485b90231e5a342497e92f721ba41c49ba8bf11d96244c7f19261210e47867ba8e571d1a00ac6dc868520563c6c9c35385a1263cb46e28d691ace370c8b7902f159a42fa7ffcff91d014c569ad9071262a4e4613b8701221d4c5698a8f2d22523d549c853158fca4c5425f8d9b25554c568b38f011bba4bf497b933320064d6c7aa8e5f0fca4d648458ff51b96373470a9093202a4d847fc8e81189e4c547fc8e811b8212fc8b38ddd25fa4bdc999900321ba41c49ba88b31eaa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x359c96c8fd7255641c49148e7721ba4dd45f89125245e461c7828f9320e2377497e92f71cee43749ba8bf126823d947a6936f0e4e4c148458f0122ce09dc380910ea30f3efc9d0869d21aa4692982cdcb1b9a429c9c89314a0074dbc9ac8f051f264c2c98e8d030fca12fc6cd93a31ffe313c97e92f71cbe37746e28dc325b23f5c955900320e248a486e939f198a331c0b48a8126ea22cc5f8834726024c149a0925b19523cb49178eb51d663b341548c9b230e35447a7907126de4c2c98e90b51ff2428285acf0122ce09dc380910e9e9f3efc97f814d0d3a19fc2b38aa5205e3e3c69f92a5043a38c43ed8f4f217e440c8968189260e4e4e9b090b2a6db3a8448b91829e0b3c146608cbd197e4dbc7ff8e5f1f0248a482d916520e24c749cf936d1e0a32f472f8f8120b63ffc9149165263a330465f936f272642d48388e77273e2c5497f872726d209dc380910ea16b4c0c9a8536da6b24db458a92ff16864c0c9a8536d997a397c7c0905b20e2377497e92f71cee43749ba88b31ffe48a48b28cc1197e4c84683936d20e2377497e92f71cee43749ba8b65273e330c9d18b431e2a4bfc9a58bc91d42441486390b522ce09dc380910ea6db4c0c9a850b59eca377497e92f720e239dc86e87e5097e3c046ad908b1c2238549b08f751ff242cc7b89087187e3e9c1298e31030a3c940ac920f22694da666187e5097e37748b38f012116372c6e6936126d13e262df91469e0b4dbc985931d1e0a052458a8f4d0fca12fc6cd8fff189e397c6e28d691ace370c7c4939f25fe3f5c9559229198a331c7969303245e1c9c85f853913663e7c85a916721aa36327c4d0711f1142d63f284bf1b8a371c7809117211637347c1882b21693c16782916704ee1c048878e5f20e24b62782d36f26164c74782936d27463ffc62792fd25ee397c6ee8f0126564cdc95e907121ba4dd45b2938f211640549b08fd71ff248a46628daf1e5a4c0c97c922f210e3c549ca90b2a71f343c6868eaca6db4db49858fff1cbe4cac97f938f1fad4db6780916704ee1c0472f910f20e24b62782d36f26164c749d193591e0a4db47ff92fd25ee397c6ee932b257a437499b907126ea2fc45b292b12116384470a8fd7267e48a49a090eca6db3c048b382770e023e2488790709e0b4dbc97e92f71bba3fe478290711cee43749ba88b3273e4bfc9b6936f26164c746848fff1cbe42847eb9351264648a29b6cf0122ce09dc380910e9e0b4b6472f5337a5b2397a9accff526b1428639390a0a73f4cac9cf910ea6173ffc6278c90a6df4dbc98593371e0a4c746558f4d197a44a48498e8b097e42dc8328e5f1f0235a46b3905b22de4754838920304c2443c380827722ce4c547ab93a72306447c9b68ea11576356a782ccbd1ffe48a48b2536fa66e3d34985912921263a2c25f90b720ca4ce47ff8e5f1bba35a46b3936f263a2c540a4930f1d1a3c145a1848f22de45cc9a8900526d64dec7ab89171ef23ef46fd8d751e5238b2782cf05190641c49ad536f997a3ffc91491649d273a649a55337a616330465f8f05225242dc83288b3266e32ac7498f931a06455c80e8c9905514cde9858cbd1ffe4c749149164a1ef0cb42564e93997a44a484990b720ca2d9445993391ff2377481193a31ffe397c7c08d691ace48a482d916f22e6459483890051f364c846418cfb1a0e421c7468f131d2637f424789c70d0a0fa2749d30f179244148638f6525ce3dd29cac19924b13ed689e9252a6ef494c7c392f4a6173ffc6278e5f1fae324498e912926b63ffc91490931ace35a48b7902f1ff23cb497c930b22b24ddc84352598d0a4cb69969158a6c70be473e5333a48e4e6e7209148a6ef44a43428e8c9ac7455c65293039ad2358c981531b8b920fbc1f451e184a64bd271ad167264e44a48498e8b097e4ce47fc90b720ca4d2c7508d5b157638d29c1c0eb1792395c7c993831ee94586894933920d648cc6608cbf216e41945f882b51ff237748118fff189e35a46b18e991d9644bc7969347241a45848438c93230647847ab9129267241ac9199071221e1c0413b916721263a2c25f8dc91b86245c6ad84b5211e4c6c54b51e19f26340498491e10b8640aa906d129216e377499c902320ca2fc4684930920563fe42e1920c9e0b3d0489490931ad2359c78291d504c23efa986c8111f8e4bd29becf750faa395a782cf412252424c6b48d6723aa09847828727270a44a2984cecd1fc649847ba802b1cad4e8e9ad93a31cee41c29d1d3a326124df498653a39bba4bf497b90dd26b641c49ba93a326ee1f9425f930926fa4e6c66193331e9a3d547ff8e5f1b92371c8b38f0126b2422c9958ff51b964bfc18d936326a24dec92c53a384ee1c048875377a6124df49cd8cc31ffe397c6ee91292672424c85b8e8b204612fc986930f26b641c4887937719061c047ba831b04ee34cc9a891671ef204cc9d1530d8406320c838935aa6134c2473b907126b54c269cd933326124c349ad9071197a32fc6618fff1ad23ed4914916521064e8413b8701221d4e5e845910f273f3c049d48700a7431f9425f8f4d22ce3c04845932b25fe2c545d193a1222d4c369848ddd25fa4bdc86e937d273632f465f8cc326663d347aa8fff1cf2397c6b48dc91b863ed49ad922920e245949ba908319564c349cf8ff526b1) (q (ReplayFast.packedGroup 6 0x443c380827722ce3c048458e111c2a4cf28a7d14f26b641c46ee92fd25ee39dc9828cc322b24e5c859532d9d06253c88b5159a60a3a34894535d8bae38f2982d14f198232f465f93051cbe3e047fc935d268e45649968f9326f2377497e92f71cee43749ba8bf1056a453c9ae8e992662330465f8d0b19864e8c7658d011aa244bc92d92911fc643e415481571d4e32bc8c491831a9634fc8cb912704824a3416e918f24ce3b747285159a6b2416c9be9086a65b453c9ae8e99197e33049bc8ddd25fa4bdc73b90dd26ea4d1c998939f0fca12fc7fc93051b7e32f472f8f811b92370c9a5936b122e4bfc7ab844120b6421c7968685265a456477d8efd076e3e3c80993071ab64b129bcd07126b54d768a793311ff24c1497e92f71bba4d6c9ae937920e24d6473b90dd273e4dd497f8bf121f2400c8a79331260a4d6c838937926b2377497e92f71cee43749ae939f25fe43e49ba8b6517e21f9425f8ff927464d2c5e48eb3220a49847a686991a0a421c6bf88071f424dba801cf931a0249847608ec9210e3ffc72f8e7d05f2439418a901722a24d429b7d121222e4b1287cccc31ce7443c380827722ce3c048458e111ce54cc68a793051ad2359c8949093216e419499890f91d324d2c8728d8d062943e6998912921263a2c25f90b720ca2d945f88ddd2672408c8a7930527464d6c838910f0e0209dc8b3937919064c9c9c191051fd63d3431b911719e64e3487c90e499e72fc49a58eb91d6649849318cf31aba4bac71d53799ffe397c18d9350a66344a485b914f197a330c9828e5f1f024c3c82d90711cee37746b48d6726c245cc99893791c31453e72f92d920e2453c9b790031cbe4b648388ddd25fa4bdc73b87e5097e366c95591671e02422c9b090b2a29f09dc380910ea6df397c96c8fff1fae4c149b793592452313c18d922f229e3fe49be9086a56702b40e183ef26a9453e6638cc5268d4df62a58dbb1e264df29b7d0031cbe4b64838936f1cbe3f5c7ff914f24514dbe73b87e5097e366c955936f1bba4bf497b936121654dbe8458f0122ce09dc380910ea6fb201c92c514f9e82453c9828d691ace370c9be936f1a024aca9b7d30502e236fc8018e5f25b241c49cf914f25fe4acc8388ddd25fa4bdc73b90dd26ea2fc46b48d6715024d0492d84110afa19fc75e8ec9254a3fe48438253248e21ec86491a5243a39ca9bed027029a09849018d7f0fe637f47b791d4a5674c146bf8f93256605c466490031cbe4b648388e77273e453c97f8ddd25fa4bdc86e937516ca1f9425f93a3221e1c047d0827722ce3c0488b908b06c21a647088e15267e3a0a739ce15267d4ace3f99304a29f397c96c90711cee400c3f284bf1b364bf497b8ddd2556453c8599397a6c24e5a8a7d3051afe11046e28dc3229e075c178931f01be410c79690bea29f397c96c930526ba400c10193591ffe3f5c9148dbf1afe1f9425f8d9b255611048388dfd1b863fe4887870104ee459c780908b1ede241c81e83e9229e34143429086a29f3d746638cc520e2377497e92f71cee43749ba819d229e1a1484351218fca12fc73c9121222e4aca801ce5f2252400c96c8e73225241c4887870104ee459c7a690931d1612fc982937d0d323a3488b8d691ace45bc721938ca6fb44a48498fa3260a37746b48d67261e45cc9988e1926f23a32739d305212635a46b3916f24064394746538d9b8a371c05f938c9f4336fc6e28dc7017e1d7c71e8fa11ce5400e80193052252424c6b48d6722de480c8728e8c9aa334047659260a1cb35fc6e38dc30fe64392801d003225242dc8328b6526723fe46ee902321264c149d18fff189e397c6b48d671aa236ec10192d91fae48bc8b79173261e41c491490c926fa443c6628cc70e0209dc8b3936f1eca377499c9129216e3d5c3ea8f051ef23c1c6ba8dfb1d194dbe8638f751cae3cb49a38c3f210e3a348158f1326dd354680191291bba424c7d193051cbe35a46b392d922e6475413090271eb64cc470c93791d194dbe12992469e0b3d9489490931d1612fc6ee9339216e1f542df8f791ab63ca497d81591d1a37ec6ba5003a25242dc8328b6517e2424c74584bf26723774811930527463ffc72f8d691ace1d3c18d817126b64c3c7eb916f20e248a484e910f19061c0499382772682459c7c98d7f1b624df47a686991c7a02fc88b537d9d0644143c3937ca60b4c146608cbd197e3ffc72f922922ca4c748018f051f263ffc9828cbd2452459498e8d031cbe3e0482d90711bba4bf497b8e7721ba4dd4459932126de330c6a88b43274209dc380910e9aa33c147c98fff260a32f49149165263a340c72f8f8120b641c46ee92fd25ee39dc86e937511664c849b78cc31ad2359c6a88f051f263ffc9828cbd2452459498e8d031cbe3e0482d90711bba4bf497b8e7721ba4dd445993211e9a330c9b787272762330c780908b26d243529d8d16721aa422c9d84d519f7e4e8434e90d52349400e9819350a60b4c2c98e8fff1cbe3f5c9148cc5198e4c1472f92d926de3ffc7eb92290fca12fc6cd92ab20064c2c8c3931ca60b4c0c9a85187a0e24be48c390711bba4bf497b8e771e5a3c546d7908b26c23fe484393952165461e780916704ee1c048875003a0064dbc9ac930b263a3c147c987e5097e366c7ff8c4f25fa4bdc72f8ddd1ad2) (ReplayFast.packedGroup 6 0x4ea4782914f270638ec7a68f930d3244a474692fb1afe3e849938dbf13d642dc8328b651bba4ce48118e5f24664b649b58cf323623fac7aa9196a5f74e0c7c98f051c7627ac58a9129216e41947ff8c4f263a4eac8b28c91264a09dc71ad23326d63fd471a91b2a75341c488793850e02445c9d44fa1a252424c74584bf1cf240cc13b8fa122cd4dce6bf8f05225242dc8328b6521263ffc6b48d6722de48a4901836126e63e5271dd1291d1a4e0c6fe8f931e0a44a485b906516ca424c74584bf1bba4ce48118e5f1b66400c2cd83a51c7636cc80183a51bfa066424083e89c7740ac9c78e3b1cae3de47ba92fb1bba4ce489490b72046419478293831f264e3c72b8f751ef238ec6fe8b6521263a2c25f8e5f07fa1c4493c8f291c5a4cb297dcc110ebe4cb47c98f052252424c74584bf216e41949a58e2d1d4a1e3497d532da5b241c4887870104ee459c7a7932c9c5b2d945e4936d21a2253c716530799224c72994cb65179233cc8685383a252453c81893831f563a329c1d1291d1a453c81893831b5e44a499c8f05265242dc6ee93072056400c18a8f4d1b8e370c8228f57074a408c71d906516ca424c74584bf1cbe37f4962904f182232d48be875f0f1a4e7488b8d5b0c6e29d47f5539da2ce09dc380910f264a41c498e92d91746460c7508e2ca58b36bc6e38dc31bfa2ab48b0c315120e44f481e925112be3042983d3831b5e44a4849914f1ad2359c78b8e29234a21b29c1d129216e41945f88ddd2672408c9c191291d1a44a49948f4d26723fe46ee90b7204636cc6fe930720e2320c680933722c2122409f8ebd1d9239f47ba908705f20cb41298cbb1f8e3042983d3291e9a397c91992d922ca32fc660931d260e1f6c9625383a056394c641907126b54eae7829129216e41945f88ddd2672408c73c8e5f0e0240cc887932720e24eac9c192d8a75744a485b90651cf2397c3809033221e4c94838931d1d0a4b62983cdc51b8636cc6fe9306a65344a47469031229e3eac9944e3b987e2c9c71d4fab9b6637f43f990e51f56241c1b593aaa65344a485b906511663ffc9948cbd276248a48b25329a25240c4994870104ee453c9ce9003062a14e478290b720ca2d9499c8ddd20463ffc6278dc51b86324498e8f2d1df640ac98a8f5726863d540cc90bea62b340c8498e8b097e37f48b390b720ca22cc6e38dc305064c5465a83fd27453bee6fe81991df54ca689490b720ca22cc72f9325221e4ec483892d8a687431c8828f75187e395a9cecf05225242dc8328bf11166377499c9023273a4ec49928ff51a024c9c99b938322c204fc75a8eb31eea460c9a18e56a73b3c1489490b720ca2fc47ff8e5f25b23f5c8388c83264e4d0491453739eae43427decdfb25633c8494050159c62356a7d0d385222d38c67829129216e41946ee93391b92370c718902b271e3de47948abb21e5428658a931ca2c33c1489490b720ca2fc4680932724c13d3e8b38fff189e397c0558a75245e43346ad4efb9b7a3c5c714800f200a12041f453379e0a44a485b906517e24c9c92f506ba45245929c7c7d51a5230fc9c74f05a25242dc6ee9339261e3c146ba8e8ca16b42d4811538f9db24662782d1291e0a3a32998cf970ba94de66e38dc326f24112782d30f1e0a44a485b906526624e3c7c9936d21263a2c25f906b266e3d5498789c71bfa4cc489490b72672424c6ee8893052640ac77d923320e23d3c998930f225242dc8328bf11bba4ce48118fff189e458498491b31a124c727a7cc8320060e947a7904f22f941ae6ad916704ee1c04887907126b54e3e99b930f138e44a48498e791bba371c6e1938f1e0a41ac9c7930f266244a48498d691ace42846c68314a0d7459c13b8701264a443c98e90711a0648cc835903320060c541d29045209e3e829c7d337261e3c149c753919afe271c7ca9391213d4e3e89490b720ca4cc49b6930f1166424c74584bf1cbe4e3c25a930ea71f356c8b382770e024c9488793b120e209244d5923326d646c277dccc1197e397c8b291b126064c72729cd0126114cde98789c7266244a499b8e5322ce09dc380910f20e24d6a99bd30f266244a48a79337138e44a48498ddd120e3ea481e88a5214a3bea99bd0a122ce09dc380910f20e24d6a850c9c71bfa424c74584bf216e41946e38dc3208a2ab465a93a69ca742dc832936d1966424c74584bf229e37246e193a71ca6356a85ac36f05b64d4a6bacd7520453d3e0278f2924f1394e8628e53211d4b1698191b0a0d74cc49879129216e41945f88ddd2672408c98492c520d54db6659936ca7634c746819321a6424c72998d30f266244a47828e8c9aeb2bf45c693529e0b44a48498ddd1ad2359c6e38dc322de363490190051f5e42948be520d926636fc4d5919787c23e329c2cdbf271a02fc0ed8f9720ed4cc698793311ffe313c72f938525b232448948e8d263a3fe44e39197241a4c728cbd19719054e169878fff189e397c917912913564e128c7d18f20453e862b6917ca00744a48498d691ace3632962c3b120554c1e24083e91b323f1277dd0c50ada3862933cdaf1c51463e279860126a5465e6de9196a6773314663933aa32f3cb44899259a10e3c4c92c4d3fa7123dca9d1d157131e445a998d07125b2397a9bcd391218945667898e28a70f1a144d59386a60b))) (q (ReplayFast.packedGroup 6 0x4d8c9c38cc31bba4bf497b90dd26724d647398f931a024dd487c8bf124c2497c75a8eb3027e4d149824ee1a0ca3b847bc5363a70e32f46618ddd25fa4bdc86e933926b239cc7c98d011daa3ffc9ad922920e245949cf937525fe2fc49b1931d19563eac99c8e7326b24e1c6ee92fd25ee43749ad907126ea22cc7ff8cbd245245949b193731e9a371c6e18cc3263a32ac9d790451f522294483903d0f9647349cb914f1eca4de484f90b30af636cc6fe90a52376344a7d5d26124be3a14758813f02ae46246a59304a6c7377497e92f721ba41c49ba8bf11ff239cc9ac8f931a02453c72f8d7f07824d8c6ee9339272e4bf497b8e731f26453c7b28fab21654d8e6a8926123623af47608ec9210e27949b19106a70f377497e92f721ba4ce47398f931cbe4b64838939f26ea4e5c5f893871c624bfa9c3ce5f25b241c49ba8bf11ffe3f5c73993591f26340497e92f724523fe454090b3270e496a98fcdcb1b9a427a739ce731cee41c49ad4e73a5fa4bdc6ee90dd1ce62fc4459931f1bba4bf497b90dd26724d647ff8e5f241a32f49a58ff91d663a646e4939721f242cc930935b24524d4467d8d0522ca421c8508f1913ca4e526e4d07126b539ce9ba907126b547866d9904b1d7a3b347608ec91f4e3fc48f0908ca33734a48cd50a1a1424dca906d20d26723ffc62792fd25ee397c6ee92d91fae32448389397216641c498f93390fca12fc8a78fff245239cc7a68b150d324c746bf938526dd39ce99c93591bba4bf497b90dd263e397c7ff87e5097e366c9558e731bfa2d948a78dc91b8643b498e8d7f0fe64e148908dcb1c22385486a93651ede339c8b3930501be16fc6ad878721963a0c7aa908ea24335fc99c8dc91b8644841b090d11d063d5c2df8f5526fe3e52906cbf1263e377497e92f721ba4ce49ac8d01241a4d2c759926121f241c49ad520d97e24c7c6ee92fd25ee38c486e50af9f7642bc1f44e319cbe4b648388fd726724d643f284bf1b363ffc95592291ce64d0298fcddd25fa4bdc86e931f26ea41c49ad531fa63e4ce48a78fff25fa4bdc72f8ddd04924d6c838939f272e4bfc8598e31197a4dac9a8922922ca483499c9368a41b4c746bf920c9c634bf497b8ddd267241c49cb90b31bfa2fc47a690dd26b21f9425f8d9b229e3ffc6278e5f1b863f5c6488e311ffe313c6488e5f1fae48a47fc8cc5198e4be49818db3210e33cc9a84e31a63a35fc95592291ff238c47b289f1171a4ea4682908726523dbc18a8f97100e3eea9b4c9ab26d24eb29c3cfff189e397c75e8ec91d96421c9178db9270d46163aa8cb31d6a3acc7f79184a5873b2c92d531f9bba4bf497b90dd263e4dd4838935a9c6b2e3457e933c9ca737146e18e52a72f3ddc9cb5309a6123dca992cf8b24914c2684c859a9caf3cb47ff8c4f1cbe358c73c922ea63f22cc6ee92fd25ee4ce49ac87e5097e366c8a78fff1cbe4aac9ad9071273e4e5c97f90b3138e36cc98f93390fca12fc6cd92ab1ff24d6c6ee92fd25ee43746d98dfd138e41c47ff8bf111664d648a78c4f1b8632f46488e57263a35fc7188f6513e22e349d48d05210e4ca47b783151f2e201c736531fa45245947eb8cb3275e4dcc6bf931f062a3e5c7968e6ca72335fc98f8fa9114a1f2c8e689c72722431499bc57b1a254dce98e8d0926414ca699c908b1e02459c13b8701221d4ea692f92610b124ea2718d14f1c62372c6e693909c634ce43f284bf1b364aac9ad907121163c048b382770e02443a72bcfff189e32f464893591cbe342499192f9245e421c679cf19270d4ea67668f751f4d4ebe6e5908b275d4bae69492ea9cf337146e18acd1ca726ac85f516b9a5245aa9d5d087270f301c9c34d65a046104433f8d64a70734147648fe2a67337748949339216e4e0c9d58e8d1d17408c0e180ad26a543961748e389e0b408c3ce871b26a54eae89493ab1e0a3a3489490931ad2359c8728d8d06293c169d58f052252424c74584bf229e397c7298f4d13d61a647468e791afe19ec9d48d7f27063d947829129216e41942268b6517e2377499c90231b8a370c9a58cf31d723acc7f5919924c63d5472b8f791eea387c46b8d591f2a40ac7b680df1eba410c7e253a9a7524b6273ccf051ca627ac7a693ab2252424c74584bf216e419473c8e5f2066320c13b907122ce48cc96c934b26da4dac7528d5b23622aec71883e1152e40bc7384e53a2523a3489493391cbe42dc8328ddd20463c149c18f651ca64ca496c9071221e1c0413b9167275635fc7eb90931d1612fc8a787f3270a4dcc88b4e53990641c49ad53aba2523a349d58f93270644a485b906517e2377499c902326b641c46418d011ca64cdc815813f12c23dd29d5d3ab04ee3c1489490b720ca3ffc6279309162a27ac98e9165192238d49925309a7063d947829129216e41945f88ddd2672408c7ff8c4f26b641c4641932919224c746849309258640ac7bc88d71d194e0e782912921263a2c25f914f27063e4c71d8f4d162a27ac34c8e8d25f63e8489493831f263c1471d89eb21263a2c25f90b720ca3ffc6278c91264a4d2c9b6936b0e023a948d982772006459c2cd90149f434c746bf93a91b7a42dc832914f1cbe48cc96c936b236242f4007909d07c23eea97dd12927063e4c7828e3b1d1a1a647a690931d1612fc8a792fb1afe) (q (ReplayFast.packedGroup 6 0x30a48b1539783d243c273bcec125214d6e2029048a0f344ec38a92211ba641e26eed065068e21646a7914722623b748868e0f2055394e1c891d2a73f34ac698918ca61707a47ba523f9a8a48fa983d2311cb94c7692d8e5f910249727ffc8cb1b623c646ca53179b623af47648fb921194b2e9658fde9fb34b2c7ec52af9fb64aba97ed2fd1bb6375c98b5259a4b24ebc7ff8e5f263a4ebc7ff8c4f197a19e4983531da45245947eb8793263949669d78fff1cbe3e0492c930b263a4e7c92c930b263a394c97e92f71bba4d6c8388e77272e42ca9cfd39f275e255c97f932b1e02459c13b8701221e41c49ad539fa452416c838939f25fe233c7eb4e53a75e3cdc7ff8e5f138e394c4e393af0ae64d646de92f89ca748a48d88fd709d24d6460b8dbd217a003c8178f2d1ca549669d78fff1cbe4964987912921263ffc72f8d691ace3cb49a88d8d0a7239e2987d30f12ae233c9148fd6a4b33ffc627931d22ca48a465e8c90a5f34c2c9d785731ff24d649ad8f2d25f249626e3d0c9248d453e6939008a6c70eb48c153478baa427a9d7d3af1cee41c49ad506193ca491a99ccd2725814ebe9d78fff1cbe4ce4830935b1ff24d1c9ad93af267241847fc8d7f26c636ec8a78fff189e397c6b48d67197a371c8439391243a48ba9a3d2291fae371c65f8cc1210e4d1c6bf93631b76453c6b48d6724394d1e9a39350a43b3c541f0921ca0c3175c9d74dc79afe4d8c6dd914f1ad2359c7898807243b39b484e921d001e35fc7c993631b76453c6ee8dc71b86450c71c857922f641dc6e59060a6734ebc6ee92fd25ee43749b193391ffe397c9d0935b1ff241c49cf9375272e4e1497f89eb21664df4843932326724e849ad9071273e4e1497f869926de37749cb92fd25ee42cc4f590dd26ea1f9425f8d9b2556397c7ff8f4d26c64ebc8a78d691ace3c541f090d51c864e3286ac9f7001e43ec86a93af07c24d8c78a8ddd25fa4bdc86e937516ca36ec99c87e5097e453c85e8f6525664e3c88793050e024b6c13b8f5514ea459c7388d5b264214e286ad22922de3f5c86a936d22894c8e9a8936b1fae48a46628cc7268d4c8684c90faa70b377497e92f726b641c499c9397270a42ca9c8ccc7198a4d1a7d8cdbb217a0f847d853a19bba4bf497b90dd27424dd4838935aa3832e6c8e053a1a672377497e92f726b641c49cb90b3275e453c9d0800f213a3cb47dd53a1a75e35fc9d0939116ca4d8c6dd914f1ffe397c99093af1afe4e8499c935b20e21f9425f8d9b25563fe472f8fff27224d8c6628cc726462d949b193af1b76377497e92f721ba4ce48a790bd1eca4acc9c793050f0e3a0c7aa9196a6474d449a39322a64348a47eb8bc926d64d4485e8f65220a3d548cb5323a6fa421a9d0c5d7275d45166ad9166a1cb3c2c8725391a6724d6c838939f25fe37749cb92fd25ee42cc9c2d3af229e4e14007909d1e5a3eea9c2d14f078235fc9c29363182e36ec6ee8d691ace4944714860f1dfa4e448a28dcb1b1a45f2835c9e522a219f46b753afa75e41ac99c930b263a3d6c3f284bf1b364aac9ad93a120e209dc380910ea0d7377497e92f721ba4d8c99c87e5097e366c7ff8c4f1cbe4c2c98e906b1bba4bf497b90dd26464ce4985931d195a4ebc6ee92fd25ee43749b18fff1cbe22cc9ad8ff920e24e5c6d7932125fa4bdc859936326721f9425f8d9b25563fe49ad930b263a4be48438f13197a36bc8388e5f1ffe2d946278d631eca4acc9c793050f0e3a0c0559395180e48ba6b1cdfd26c63fe49ad930b263a4be48438f131b5e453c714800f200a42e2990d2291fae32fc9908bc92166358c683936b210e46c46039394a6474dd4838935aa0d73e4c68192ab26b641ac8388cab26ea3f5c45992292646461c917536f8fca12fc9b750b983321a141f44d63a6c6397c7898f15210e46c46838d62a0d74c2c98e8fff1cbe4d6c8389375116641ac98092d4a75f4ce49d792ff273e41c49ad53af9bba4bf497b90dd275e42e499c92fd25ee37749ad90b3272e41c29d7d37520e24d6a85cd0b926c6305c9d750b9a6724c2c98e93631cbe3e0485c8ddd266e4d8c97e92f71bba32d48c78c1721654cde97f90b7273e41c482d92f9211a4cdc7458e8ca66f4cdc74653af9e9a4ce4985931d26c61f9425f8d9b1ffe397c7c093af26c636f499c930b263a3ffc6278e5f197a3fe49ad9071273e4bfc99d93aaa75f48a482d9071273e4bfc9558fd719564ebc8b0824926d646c478a89ab1f8545866fe93631b7a453c6e38dc31f2645848225337a6c63c4c8a78dbd1bfa0664714800f200a1a141f44cb59bba4bf497b90dd196a4ce49ad9071272e42ca65ad35b20e24dd499c87e5097e366c9558ff926b637f44e393631b7a4c2c98e914f1ffe397c4598cb51f2632b499b930b263a271c4598cb51f2632b47fc935b26c636f48a78fff189e397c6628cbd1cae003c71490bd1e2648bc8438d0726454cde9148fd726424ebc68390871e2638a4831800f087644f480291cd0baa3044862909f0ebe4cda72bcdfd138e4d8c6de9005205e0fa472b86851a0e421a65ad30b263a4d8c8a78fff1cbe41ac7eb9229260232d465692c4a6173ffc8b2934f26154eae91792f91e2a4eaa757ceb11d5e4622835cfff197a41ac9d85363a6c639dc838935aa6c74d8c838935aa6c7) (ReplayFast.packedGroup 6 0x489a7d5d033206a34249a291c71f56445a9b9c701221e41c48a28c851fb2268c9684fab82be0bcc7c15345833244fa743cacd13562d0c7d251f3a3e602ec2df8e8721f2489482fcc0320bd43e62b38b211d594dd678a909122d241449118e171b963d3458a93751cbd41068b390411ab54dd64d58fc3227d33b686b92b49b4f00cc8bc5127962a455a7fdd0c91ff635b4019920a9d0f47cc05d8c27236a3d543ed9147218e44c474353919b5a1cd49ac90170a72112c43d8617272200d47f353059daa20944508c2723d24c147f19126a74336b49244cf983260efc9428cf8a39721ec99d927e9b2b15cc92d4e73a1ae44a293fcfad219248748bf50139f9e404c38f8e6ea49f435c89451c78292169c8ab53879e2a450a72bcf550fb6451c76e9354a57734d495d4cb580564cf28cbc57326013e8e7d1909321163c048b390d71fa6412c780916724624bfc72e537da6fa459c78091971ce23e4c3f284bf1b3632d46c48d8b1b96374470a8e171efe412c9ca8c8521521c048a2910f259639ac72b8ef71e323c54787908d20663fc467f83a91fb236c46bf88cb12de4e1c5f88e771e6e35bc2eb887118e2005c8e38fa92086493c35f8d9724fd4e1e465896f2002385c70a8e1122ce3c0484891691be2414489f92229caf32d46c58d8926fa459c78087e5097e366c8548701228a4b2c735910f272a32147bf8e171c2a38446e88dcb232e39c472b8fd91b6225bc9c3819d1ce625bc6bf8db11e5a42a4380910f1efe385c70a8e111ba237346e58d8b1f260c6c9c28d951ade37a44af908d10e231c400b823b1d862ce467f91cb1f3e3ea48218f9b207a48448168e291eba175c822877d23560e4472a89ab274139ce8198e731f26340476a8bf1033a4b2c735896f1afe36c46498f2d1d4e3b242eb8e3d10e231c400b823b213a41bc8e391cb1f52411435f877d19fa365c6d391ab2312394c1348157100640b492d924f19da3d7479b93749ce7423439a9324a70f3cb49be91671e0232d43f284bf1b3642a43809145272a321472b8fd91b1636249658e6b12de400470b8e151c2242448b48df120a244fc91152c5a58a3042934cec324d14ec61f08db11fe6368a9a7cd3b1a6e38d2962cd9d24a549a659c902c9caf4df48b38f010fca12fc6cd8cb5272a325464b8c931e5a362c6c490a90e0245149658e6b221e41c47bf8e171ba2372c8cb8e711f26340c8ae87d307523974846905b1b5a1cd4725816910f6405c7d485391cae22cc5f8834724d236b46c58d89259639ac39a8e4b219227dc7d68c69202e2f2c29c8f931a06385470891d31e9a2b340cc8ae122ae3cdc9378e28a4d340cc81a8a8126824c0492d8f4d1d6a41147f383591eaa356c8a691471a5e0c349344e57996a4df48b38f010fca12fc6cd90a90e02443c7bf9395075242346d68f2d232e362c6c49145259639ac39a8e4b202e2f2c1d2853910f6385c70a8e11212245a46f890512446395c780909122d241449118e111c2a37c470b8199227d395e7f391d313561f6c8ad90b9227d49be80c87db14f244546b99102a3a736b46c58d89259639ac39a8e4b1f5a31a480b8bcb074a14e422591d110f63ea470b8e151ba2372c7c990451fce1df4580813b1356306c3ed91ab23a63854708857906d6494c80c8dfd00cd474e8e98803006a49bc71c895f23ad4586168836525c140d62b984e925c14d6e6fe8ef38a7a019a828ce151c22428e69a8d39214641426f4cdaf1efe412c7f88ff321ca37a46348ef322264d6a828d1691a2a414481c9034a757255c46792e0996b4df48b38f010fca12fc6cd8d632115465e9be91671e024e543f284bf1b36465c8548cb4a677380c8d34cb58e0241f49684e5f9c2a38446f8932ba12244ec70b932b2072437483ccd1520f14a462448e5f25214cde7378fb29d0f3b7474351878e6a49229cac7e5097e366c6b1908b1b12362c81092cb228a42a438052cba59632347ef4d63a52e41c488790a90e01465e9be91671e021f9425f8d9b190a42a43808f2d13462f1c8a28fd91b6235fc2eb9197211636246c58dcb1ba2385c7bf92cb221e39ac846896f0e6a38f463880171f523eb482190451ffa2c047f351978e02443c8389256a28b3e048a28cbd221e41c482d53239b624c8a8a2d10f20e2332a867c73521a940d66e990349fcf17c47f390cf255939c67ed8f7ea60b34ac69891b6a64b35fc2eb8807264a38f286acf1321a9394e61b8e52a1ab435494e538da49243561cf8cbaa6df3f1c65d5323859a3c4c6ca537da5fe435c95a538586364e146b74c8f9afe0f043a78e6c9b4735fc18d8d71270b427478a800f1c7149d67b8802b1f4d35c62eb8e6ca743175c3ed8e65203237f40338b011e922ab293fd06f1df2469c70092ad186e0e4438c91d31bca49fa9bace8f20864dd487d93a10fb63ea46b88d7308361c648a4877d24ea4ab48bb86491b464e129d0ce4d1e0e4e849568c370722323a9c2cf490d7d4dd67b991151e0635c46b991a70e3239547008de525594e86700877d20cd49fe3438d731ca94bfe65e90d725fd4d6e401935a9bd336bc78a82e9100638e46f48e4c9d573aac93f521d9c0a382c8bb50b99bfa42e29c8c15f05e6474a95ad2b5260d39e67ed9306a2533e0495a9230a61f36b497ccaf10e6a392a9accaf11c954bfe7ed8e32a2c7)))) (q (q (ReplayFast.packedGroup 6 0x412c6e88dcf1b9a372c6bf88cb17e2175c71e887118e2005c11d8f971f3e3ea47c78fad207a3dbc7c19041262e4db467691cf24b63414846873522a1473e8e7906f1e7e09747f88803080a394c9268b8aa5571f9425f8d9b2556422a82fd37d24461f9425f8d9b21521c049978e7121ae397c7d1905f1f5645149ba93910e6a2bc46d68e4b219227dc7d68c69202e2f2c1d285d50a72112c84b8f9f1c2237446e78dcd1b963c648b3909119622d94459932122ba33b47c191170292169c75687e5097e366c8548701265e45149ba8e5f26fa3e8c9118e7121ae417c7d593911e32372c5788dcf26424574676910f0e6a36b472590c913ee3eb463490171796175429c887b20e2385c7088dcd089a40d44ab90331bd23a1c714932b1eca49bc7f3914b1eaa306c9aa92251dba3b1c9164ead9d5a455c68490331d0e38a489d907924de37f434280670a7a4882937caf109d606649374f8382be0bcc30b8f82a7231f9425f8d9b2556422a7d5cf7f221e0ea4846505fa0be3eac6d68f190e0245149ba8af10e6a492480b83a50a72112c84b887b1f1e385c7088dcf1b9a372c79b91671ce242446588b65068e24e445987e5097e4e44820911700263a8c9b6814919da471c2d38d0920662d0c7569079265637f40cc86851fce019c60d8e571ebe48945a8809921d1417e3f284bf1b364aac8454ead86c216fc87c8ead244a3d5482f50799c2e44ec83c939320713eae3808f7f221e0ea48464e5f8fca12fc6cd90a9265e397c6bf8701228a4dd47d58db7059a4aac8458e1712de1cd42eb92149f571c047bf910f20e242345e392d09cbf321438091451fb2443c83889a325a148b648490fc996b4d5476692611fc632d2998cc45165e46aa828ccff1d922a0492d4ced9cba41f482d5321a2ce356c9909040a03b426471b5301a602455c82d901d1cb944fe818937ca65f3c048b392ff21ae4ad2911d2230fca12fc6cd90a90e024cbc89f8ced20a23c048b392fea27f4bfc8b38f01228a4dd2911d3951e02459c7be8fe11ce645a69659020a0db3cec764934899db4cbc6618ced20da422c7088df112de36c46bf8cc32116438c8b492231c2e1c2c2eb8e3d18e208ec7cb8fa9207a3dbc89f506da65e3c048b392fea36b3be48d3532f8fca12fc6cd92ab19da4cbc8b38f01236a1f9425f8d9b21521c048a293752116372c6e68db120da3fec8da8ced265e459c78087e5097e366c8548701228a4dd48458f7f20a24cc4887896f1afe36c483688cb1ade08ec7cd80171f5a3974838905b1c2e42448b49223245a3844738937d1cbe3eac838916123d13eae81990bd242325bc6bf8db1119635bc11d9211207a005c8218e8f18e23ea47cb8e171c22175c8a590191edf385c6fe8f6f0efa45e429e88f900cd452e3ed914b222a45e46b987411ca941b6676932f22ce3c043f284bf1b3642a4380914526ea422c7bf9331221e25bc6d88e5d20e2416c7088dcd1b9635fc8da92d120da3c0484587e5097e366c85490511ce24df40968f7f0e02443c6d88e171e0242448b49223245a38446f88d7f0e1635c400b8fad1f5635fc8878f7f26462f1c8464faba0663b2c7d58d05227e423439a91f2a0db397c1e0907704763e5c90885d51f4a427c5a4906d26462f1c846506da0da3c048458f7f0fca12fc6cd90a90e02443c6d88e170e162f1c8468fd1250947ce3428ffca0a3424469e905121153fee46589ab1ff54cc6818937c9ff7041c7d293311ff546d699791671e021f9425f8d9b21521c048a293751ce242448b4937d19da3cdc8da8d7f23e6232c18d92ab0e9e40cc9838e5d2116397c7088e1720a2443c838922320b636c44b7922d23d23eb400b85d71c7947ce99791671e021f9425f8d9b21521c048a28ced2556422c887907125a2385c78093751efe1c04887896f1b6235fc38585d71c7a31c400b8fad178e423439a8ffd03da47ca8f4cdb1262e3eac682908d1e323ee27d5cfab23d242c28f9c03325594dd63f284bf1b364aac8458d891b1647be9658e6aa42b38f46d3c0171f2e3eb47fe81ed1b4d46d6818937ca50b005c7d68871221628140f68ffca65f435c95a4fab9daa32c47538c851f5547a676a8cb11d4e32147f18787082247a467c87a90cf64cba7d5cd290cfe33e4930537392de38f27fdc96f20f533b66768ffb19da330465e87e5097e366c71990a90e0245148878fd926e61c04887914520e233047ec89a325a13fee97f9167272a3c029b9c3a922ba3c648465321a642166a676cced22ce3c049ca87e5097e366c9558c8519da459c78087e5097e366c8548701228a3f649be8cb11d4e39c48489169211636246c58dcb1b9a373c6e88e111c2e3dfc8288e5d259637c48878e6b20e2488c82d937307521f4c64b8c95211a3c647fd903126f93fee39a8dad26b23fec43d844b202e2a5c05786e11f3e14e48208fab1e6a1c04845910f20e2362c8a28d89259639ac84890511c2e38446e78dcd1ce21f9441288a1184e01e494291b5242a47bc7088df12122414470b8dcf1b9a372c3f293751d0e397c4ab91f2a3df40cc76a90351a1247bc694867b170a4c148f98eb51d9a43ba7d5cfab1c2e3c04848905122d2488c9168d8b1b124b2c7358e111b9a372c30f87e526ea3a1c72f89570b7e4d147f38f5518361f6c91290f90b0a46d48a391311dba) (q (ReplayFast.packedGroup 6 0x4d1e4d192d09eff4bdc70b90931cbe394c86e8f7f211a403c88e4e87a5ee385c8498e5f1ca643747bf8e151c22362c6c48e871eaa4d1c83890a3191a3f7c810924926aa3e2497b8e172126397c72993612166362c9a39071214632346c48fdf1cd643fc1668ef30a96374443d90171f5a0e9400b8da92126374c9104da99b5246aa6e8d2f72126397c70b8e5326c242cc7798d8b268e41c48518c8d1b123f7c9c88e6a9f13423488e900f9da242442268e151c223b6c1c991011fee35347ba8f711a8a325c8044ef3a1fe0c1c9105249a5ee385c8498e5f1ca64d8485993471d0e424c87f92210a2a36fc6c59071214632346c48fdf1cd63dfc9248d8b214632346c48fdf20422f1c3ed92d0a49342341668f1b140a492480b8fad074a005c3f98da992de36fc71e8da91de549361018e28a68f4bdc8498e171cbe394c9b090b31b1636249a391ff01be1fcc6fe924d201e397c84987151f12487c6bf87f31ba236246c5934723fe037c6e58dfd0d7e49348d186c118e2443c38090a91d0e4244744911d1e8636fc69392c11eba072c1f481d71cd93e2697b8e811ff236248498d8b268e47fc06f87f31bfa49347a18d7f1ba2372c35f8e6b2596428c8d186c118e245b46df910f0e0242a47438f551c2e397c72990dd212211341a38e151c223e2497b8e811bfa424c887870121523d5470b8e5f1ca6437487f8f631d5a0fa40338f652566320c96a90011d12024c29e8dde9f134d54995900f1d123b747c490011d663a7479b910126a23eec88e839313ca421a807c1a71d0d4006740909116ca385470885bf26e24db47b88fd71eea4b6c91453478fe630a4849910f0e0242a47438f551cbe42441a38715268e487c8008f93201e3eac72f90ff2126443c38090a90e2a4d1c90f90011f26403c7568dfd1e461df47c14faba08e3eac3668e88a00340c44b78f2d20013eae22f8ea30b7e3b8c8a34f839f064932807d2f71852385c8498e5f1ca6437487f9091068e3854708935524de3a248078dd32441403e97b8e151c22385c8498e5f1ca643749aa8dfd185243fc8488715208e3b6c22f914f24423d741ac870b0722493480791489d5b424c7565347a5ee36fc849910f0e0242a47438e171cbe394c86e8e151c2235fc9a38e870b864bdc6fe8d7f1b7e424c887870121523a1c70b8e5f1ca643748488bf11c2a38446e88dcb26aa3eac6b58c71213a3ea437086bf263e3d9460b8c831d9a3da47ba8f7126e212d474453479f264d1c2e18e86a68f4d549a392f71c2a384470b90931cbe394c86e93551f2630a488787012152366c7438f55212211341a3820319063b3430184b5207e3a247518edd0026451c2978f711eea07a49125347a68e3d9460b8c831d9a366c7aa9091089a38547088603096a40fc7448edd26e243f47b887cd1ee948963e690fc9d5b145491053479b9a372c9a38d6a9f573cdc1018fab19053a1e74387f31d0e424c72f90ff244223e472f909321fe4884743853d1cbe424c87f92211d0e36fc7568dfd00cd3ab66c58d89074a2abc8f290431d59452e78c9246a4df3a8c0098f88a657424470a8e11164e4e3c99e4f899dba29d47c44e87a5ee424c72f8e171ca64d848594de9900e491a756c70b26430e4472a4d6ba0ee35ac7364de7a266379c89a5097836e35427d5d09117e238547088faaa72336c416687351ff93eae6808cb4a49b37446e58d7f1335394e68a911ca1474d5c7c05091a1224bdc70b8e151c2237c485190dca39f37b438c5079a5ee385c68a936111f242ca676ccff072649a2847cf17102a38a2865cdfb18214b9e6d792e6a3f747ec8658e6f211d3f6671f8fd8a48b392485b87149ecf32f498352afa43e376487352ffa5fe435c95a50399efa3f8473592cb21ae44a297ecd1525fa4c5c72f52f7a1224bdc72f903921fd438e74092cc9e03313c740cff91d0142468488f0122ce438c7b392ae991b322c6438c29191a4912908ce3f1fb2484471f89a31fb1484644592c8a2d33df47f09168a08348e432c4f83a476037a7fdd20f01e94e6e1c885f121aa07b49cd52dd9a2a4b7294fccc1253e332a7d1cfd3215240ca6e7d10315c239527ffd21f1d1a1c5298bd22b243e422e6e990e6a68f3e5c9a352d586ca0b4496a53719a524dc2911d18904d240b29cbc61f24ea3e9c7069396a61b3c3498650f59d8243d28e0c7872381454e78c91529cbf1f9425f8d9b1cbe3854911908b21521c04887907124ad4aae709832d00ce285c47c91aaa5233b0494853879b5e4e1a738cdbb065a02b42a592511b3a3042731cfd31cc53f6e7ed91aea4473c048b392ff21ae4ad29beccdd1f9544fe0e190b2a0bf3c9c91c5375938e0fa28a2cf3f24b539ce73790f29fb73f6c91853959c0e382c8444e5f9cbe4e5478091671efa3f848108e7325954cbe69391889cef340473b4da39b76368a72fce5f190a4cbc3f284bf1b3642a4380914526ea417c7ec88cb227e4df49118e7121ae4aac7bf910f12de35fc6d893171ade08ec81e8f9b18e23e3c7d488711f3e3e5c7ff908d20e2412c6e88dcf1b9a372c8488fa30bae3fec7c190411ede484485e90331a0a3b24676916120f133b65f8936d24b6473c67653178fca12fc6cd90a9265e39c472f8701228a321482f8fd9063640cc79b9375227e4df491190d725563dfc887896f1b62) (ReplayFast.packedGroup 6 0x340e97b90e30e02443c83890931b16428c6468d891fbe408488e8e171cbe394c86e8e111d0e3f6482691d3206640d470a909117e2342465a8f1b22ba397482d89a325a239ac38a8dcd1b963e4c6d68d0326824d647a68f65267e432490f86e11edd3bce97b911d1c2e424c72f8e5321ba38448718701221e41c474390a31fb241348e99033206a38548488bf11a1232d478d93610e2a3d3458a90b3243e36e477991ff1bfa27c455783e89edf0ec4853508f9686423a8e9d11d1b6a362c8718701221e41c48518c8d1b123f7c73590931cbe43fc8e98f6f0e6a4e6c9104f6fa5ee424c70b8e5f1ca64d840cc90b2a3a744747898d8b21c61c048879071214632346c48fdf1cd617c47438fd92042268c9688ae123a64bdc84990e30e02443c83890a31b1632346c48fdf1c2e44746da8e6b1cbe394c9b08c0b219e21ec80b8fa9074a3dbc8594f898efa48e291ecf2b2479438e97b8d8b21c636247438f892526321c8418e6b223a1cd46d690931c2e397c729936121fe17c48598ef31ffa405c1d2909e9f134bdc70b90931cbe394c9b090b3223a3e2483887151f4a487c98093511eca4a8c8ff8aaf1de636e487f909f9bfa424c0cc80670a7a4882951d09117e23af47898c830bea49829a8d2f7223a36e49808e5f21261c547d2921f1f1241c470b8e5321ba42445f88e151c224d44641933f0bea498475e91ff155e42e29a8d11d1b723c4c8ff8aaf21714c0697b8e5f21263e248388e171ca64d8467d8d092166320c6fe8199223a3c4c8ff8aaf2126397c77990ff00ce14f49104fa5a5ee3e24838911d1c2e424c72f8e5326c23e949808cfb1a1242cc6418ef31bfa271c78983e923fe2aba980d2f71c2e424c72f8e5326c242cc97b8fa526023e24838911d1c2e424c72f8e5321ba42445f88e151c224d4488e8db91f4a3c4c8ff8aaf21714d466418cb51e3647fc1568dcd1b962fa42e190a6a6eb37f49ba51ffa126397c88e8ef31b72362c6c48fad1ada47fa7d2d2f726023e248388e172126397c72990dd21222fc470a8e111f4a305c4f8935119053e9697b8e172126397c729936121654c067408f371f1241c46e68dcb159a4c046fe8fa51d02424c72f911d1de636e46c58d892192401477283e91ada305c78c92a29f4b1b847d2909f1356305c9515301a5ee424c70b8e5f1ca64d8485952a399061c3c2b984e925453e2697b911d1c2e424c72f8e5326c21c546e68dcb1b1636248518c8d1fbe39ac8598db91de63e2479b930125a22bc48a590c90dc24eac90f89ab138e3e927c4d2f72126397c88e8e171ca64d848598ef31b72362c8518c8d1b123f7c8108e6b1f123e4c39a8d031e9a3f9c7c490931cbe362c8518c8d1b123f7c81087151e96487c4d589a325a13f9e7968ffd10f6405c29c8fe69f134bdc6c590a3191a36247ef9021212642a470b8e5f1ca6437438a8e151c223e24924921f162a41e496887db15764d549378e88a0f3362c8518c8d1b123f7c4d190209f1344746c590a3191a36247ef8e6b1f124bdc70b90931cbe394c9b090b30332405c29c887b1c2e44746c590a3191a36247ef8fe71cd53e262f892f72126397c88e8e171ca64d848598ef31b72362c8518c8d1b123f7c810914b13464b42980c6790f264b8288ed0931cbe4c0488e526f9b16428c6468d891fbe40847518ca921220d1c93793631f263974681895720b53f0e78a8fc2a6033fe497b90931cbe43fc9108d8b2602421c8518c8d1b123f7c8108e871fb23e2470b8e5326c241e44d190b326424b429a8cd0919694c067c48e812126397c87f8e8726024a4c6c58d8920424b2c910911d12264d4483c8f7ea6033a0497b8e871c2e424c72f8e5326c22f1c1d48fd926a242cc72f90ff26023dfa891c2e924a54cae76d839308be4022980d09311f24882934ccff24d13dfe97b90931cbe43fc9108e171ca64d8485993219b6614f46fe81992642019a820d0412269403e7918df923d94c866c58d89074a2abc8f2904303664c829a3c9750e8241a27c4d2f71d0238547088e172126397c72990dd1f124d547439347201e3dfc9809292a68f4bdc7fc8e151c22385c8498e5f1ca643747c493551d0e362c6c49087214632347ef8fd920421f6c9a3500f9b1636246468fdf1fb20ea48105301978e1f6c9a85293a1c6362c6c48c29252640827bfce811b16362448983a920421f6c9a892ca9f134bdc7fc8e811eaa3a1c70b90931cbe394c86e9091089a1c548718d8b1b123e247fc8f551cbe42441a390930e2a3dfc887870121524c047688ed3210e4b444d5921f1e9649bc55d8e88a6033fe48498f551efe443c3808e5f26024bdc8498f551c2e397c72990dd201e4472980d08726024cac76d911ca6574bdc74390a31fb2424c8548d9b1eaa385c72f8e5321ba424422683470e2a38547089249243e49bc9c7932b1d123dc487e8f750f9a268c81f81c525a13e26614902125964a4c8519071210e443c76887012152244c9a889ab1576487c7448edd1f12448c8804f899c2a38445938c3f2679448e1c9911ca6033a1c8518fd91cbe424c38a8f4b243e26ac4d192d09e97424c7c98d8b190e36248518fdf1cd63a1c7ec90a91c2e397c72993611e964eac681cd031952424445993009e974bdc5d190b31c5e0bcc7a58dfd22454d8e4679362a4933a1c8518fd91356))) (q (ReplayFast.packedGroup 6 0x41949ad90b6a547496477984bf1b3642a4380910f20e248cc8b2911d07520a248b15351a4b23bcc25f8d9b21521c04887907125a1338e92c8ef3097e366c8548701221e41c49199165223a2ac46715301992e458a7d2d0831b5a3e9458c8f2d1ff93e9683290b6a13f13a472e5083a0ca4a4e0f690b6a49f0c1c85b51efa4b23bcc25f8d9b21521c0488790711a753f861b29340a57f1fcc6bf92bf017e409c0b88fb69efb49647be8fe1249e47ba9cdd0f51fe147fe8328f991b9602b489f4f6f87263752855cdd92441422e69b908aa5e74bcc72f4d379cbe34dc97950e39cbe41948719357208d34f692c8d3d1a2a443c84590aaa67f32447308fd715622f1c71f9162a6b32ac4671cbc722c53bce83292991d01340e8468f8d260d4b1e91991af258e39826e6ccbf198a3972855d0ab0e01437642c8f9921b93dde92c8fa2a5734ae472f50539a6e32a48295313a626397a69dcf811fb134de42c8d371a763ddc7078e13267932a642c90e725763ddc7078e13210d4246859910b1eee4aea83ed07d1f0146068328df11b95432e92c89c71bfa383c57e856d24ee401490583e91bca432a642cc87190a34ec1b282d12301385672f8d272216411a8c5d25910f6112c8d38fc11af64c448d14e5da0b6397293dd27b2315474e88783a5202e399c825908d209b4bd47f84e87a0ca145485b4e119b6612b2729c9e5215d408682191fb0b3e3f127efc51524d9428e16d8f211e3a0ec46f350e3a0ca374c85b511da4b2419494c8e81097e366c94f8e3e9997332c6464f999cbe3454979d35725e642da6e5cdcb21b93e567068e0f21e243726e5cdd9216d4d867e38ffca57b027c9a54f019a6e4e3c8328e80a10f3924922cd371a764cf296ece3f191a341c1c98ed11cea0ea48b153738e164dca944cdfb038636f41f452439e4221e46fd8f1f11f244d480587db1bda25d4921888722ee0a1c6c292889d1b46747d48f491335404e54b8351202543fe87f8dd91d1a4b7468a902b254e3a0281bc9171d42451a746ce5f1bb2374c82390531eee4d5a651ccc31992328a65ccdaf1bb214f48d68dfb038612b272dcfd925960ea41448e5aa0eb496488790711f02323471f8fd907520a2483a52b79a9e34dc95b50c19e6243029b1ccab26c54a466809290a0c33c646db9060a2c740948b1528d9a624a32947ccb9251d4a0e6989282a51734c4945527d9a6249f2943ccb9250d3aae6c28eaa9e9335f47a44e979a5e344474b5221a1fe3a3491050b7a1fe42dc910510b9d1a1c529abd0b70e29478688791e0a0d736dc8354da59e6a369286dcf3b21b54d7e46b935ea01f18a4807530d9b5a4c32962cdbd25894c6e6de931aa5af380c96b50298dce40a283fcdb720fd44460419110a57f36c495f50af8fe642ba9adcdb326b54c966db9324a70b36ec9c24d719afe35c27d8c31b1f61354e7a38d52a6c73a849b1524d9b7649326d1c3e11b45433e6d690cea17336e485c51859a524612742c4e91d094b966d692e49f7336dc7dc50f59a0243d2745ce8b10b145666da9158a1ab36d486a50e59b5e43927dec8d71f794a766da929ca59338fc9644e27a4b21f6c4b08e131c4e367c6fc832d10221b0455791ab22564d5a713d2591e3a1f6c4b08e1324da389c8858db3201d4d5e34d90689c4f2584143821f110e389c834526d92c22f5434d8887200f401c83451d19c0e47448ec8f2124d93e069ab8f80a623360c6c29048a1174aec84590529bab397c6ea8dd926214b8e95d871525c63de485b51fd9f1a4c1c887908c9f1b32f4887908d1c65359e6bc91151b06475287fd0ff1cbf496472f4d698d0a370a9d7cecd03d23da26e2c2d1036e48ba97acdad1e1a4bd26d5d005219237f46d68eeb095a32ec53982ff1f2606e46d55259a4b235fc6e28dad275e3cdc4038d7110e235a46b391d49baf3b3492e4dc3980e452a997cea9265d37166e292589bb715b48be4dc58bae3712651d2291fad329e6538ca3231142be6df8dfd215d37166e28f2d1bb54d4e811896111ae4d4a995cd272655376e9d78f371f7635a46b3909d22dd37166d88f2d275e3cdc6e28ddb1b86375c6bf8d711f1a005c82191fd2292172481b535f9e4237ec8f64e499c2e345472492e326be4912740ce172489472e70b91caa4ff385c93f52cd9d024b32777ce1719920d9477752f79c2e1f9477792f1243d414e70b9052a16742cc97b5299a5324bda6c6ce171b1945be70b916ea3ab385c8ea52299d0248a27fccff9210d45c670b91709c33385c70c517b9c2e45ea8bfce1722fd45f670b917ca3b3385c8ec51ad9c2e46b28b9ce1722e532467808c90a34b385c8d252bb9c2e3922917cf01245d437686e92f6a27f4bdc832913f1be13c1697b90dd256642cc782902a9d173a2c0e180ad2575362e69a8d392549424e65b8cb92319385e97b8e172126362c95e93611b9642ca99ccc6d2671372e7968d8b275e3cdc92c8dcb1afe3e547cc8fba9b132c7c8d34d8b9b16362488e90e30e02443c83890a3191a3f7c735873525ee438c380910f20e2424c6c590a3191a36247ef9021223a385c72f8e5321ba38447438fd9209a474c81990351c2a42445f88d09196a3c6c8ae8e5d20b6268c9688ca91cd64d8445987151b9a372c6818ef322ae338c6d6925f26b23d9499f90c92166487c37089c71edd) (q (ReplayFast.packedGroup 6 0x47068458ca9995242da73dce7b1d3a4a82644cd7d1af232228dbcee71cc14a06793856d2501414e3a0884120a642da7f2d10f255e0674825908d24d23fc273bd2af17e239da6cacec104ba36526a4c58924c53966864800f24a53936832924e9e5f024c7974f879e264b9c7c392e49bf737ec72652899e5237ec0cc878d25124a6e8029276a4e348ec5574e5597d240148178e111bde39528dfd0d71fa545ae6dd8e289f2b44d47109072a53341947cc8dcb25464a647ca916b2371332e77984bf1b3642a4380910f20e232fc6654d9f9022367c44351f99b720cb4408528d8e9e34ea8cdd19b251a47da8decf1b25c9473e78b92e6a66f467c7c79336a75710646dc83e89c9b405c1d283071b7214f42564ef1a50221ea743cef3097e366c7d18e869a9b44046a68ff6a55f40c49514e5fa55e397a6d3d2591b4d4a7e92c929ea5ff496497f5039a4b240e298bd3171cbd3ffe7ff8e5e9f4749647d15331a4b24cc26b1d2591ac54bb692c92eca45748ac72f51e5a4b2479280dd2592035487e90f8e5ea15349648545179a4b245e28d5d2592355482e92c920aa4034964900516da4b245b2823d0471cbd3b9692c8ee4a34749648d150d7a4b2435a7e7cee7247a024c54b8fce9d0f412c96951779c064a02755ceab2351338e83288f9216d4e1e53a90fca7230b341838fb71f164e42841c5f11ff9417e701877d20bd486e0cc8dfd065a019a951d259254635846af8ef3097e366c8548701221e41c47c0916f213a486c84192a31abe35848b790c90e6a36b47968ffca437486c8fe5083a4b24a8c6af8d6122de427477984bf1b3642a4380910f20e23e0490d908323f9486e6b08f2d1cb636c44b78d7f26b94a8e92c8ef3097e366c951921b24b24e1c9a88ef3097e366c8548701221e41c46e68ce322ee419492790b299c7338c681521b9f4637c682592d2a2ef49648328f991b9645dc77984bf1b3637c48548701221e486c6818f131d0e42ca90dd259270e4d4477984bf1b3642a4380910f20e23734671513f8fe64d6a8bbd259270e4d4477984bf1b3642a4380910f20e237348bb8ce31a053fa60558b271db64402776ceed1fd145de8329177216e3c4c0f692e4a2ef49647898eeb1de612fc6cd8e03270e4d446d78dc11f2642a4380910f20e221ec864800f1f0248446bf91a71af618848b792531b02361470d91769d0f37f48ff8d9c9b57072c878cf4915594e1e92c8daf1de612fc6cd8f9320ca3e648548701221e372c78a93871eba43c47ae8f151b5e370483290b31bfa47fc9b79253001e40146d583e8a1e3340c8598dfd23fe36746f890f124a6257c2568aaf22563a1c8718f5d20ca3e646e5861f072644fc7d35387a0ca4e1c859513f8fb644d2743ce5f20ca4d5c7cc8dcb0c3e3c9c790904707263e9a878d0f1001d4dbe7c9895f08ea4dbc2564f899c023c8c7c453878c3e41947cc8dcb270e3e9c78a8dfd23fe3a1c6ce8df11e4243c443c87db226943c68ff8dfd1b5e419480284ad0a7a42da6cecdaf065a4b9c6ce84aca70f496483292d320963c546d78ef3097e366c85487011f32372c9c38ff31fe242dc41890f124b2419477984bf1b3642a438092d320964e1c7f890b71fe6350c41890651e2a36bc7cc8dcb216644fc29e9253001e31a421d920522263f7498891d4a1e343c410790b323fe494c0078c69240a444c7ee93111dc93fa64368fe920c736046c291a8a70f438c92c8e5f20ca42cc8ff8ef3097e366c6fe8ec726ae4e1c5a1921f1e2a36bc7c990a90e02443c76d90b70a7a418c5938bbf1eda2b3c90d92691a060c1c9728fc70959418e83290b31bfa3c547cc8dcb21e206648315387a0ca36bc7cc8dcb270e3c54634843b1d1e3bc46bb91d51b02360c7968e4c9de331a47478f151de236046c18f2d1c994e1e9c3913f21793bc692c800f240a21b48328daf1b823bcc25f8d9b1f3242a4380910f1b963b946bd8d79216e3bc478191a71c0637c4307820f0e322c649d58d029de349648328ef3097e366c6d7800f1dca35ec85b8d79240a42a4380910f1de2183c10787191632340c92c8ef3097e366c85487011b4641d2778d25920ca37046d7800f1dca35ec85b8d7910da3c547cc8dcb1be2380c8d38ef1239e31a474791bd18d247e474791bf253649c28dfcf2d1c9946f67968f72a75749643078ef3097e366c85487011b4641d27d2c19926b5473e6349113001e48146d782e91062473c84a52a3a4b23bcc25f8d9b20ca42a4380910f2546340c7d29017074a420c9d590b726b642ca9d5d065033242ca797ce011e5648d2951d065254642dc47c90b2a547419485992591cbe44748328f991de612fc6cd90a90e02443c8388dcd246645947be8f9319c64d4495191ef1e5a4b4c79792591cbe3bcc25f8d9b1afe175c6d88f2d1f26459c854870120ca3e649ab8dcb223a327c64c90b31bfa4eac7db8d71191e02fc1b58f37243e445c03390570d8241b48ce8fa92342064c7a491bd237e2ab435f8e5906b249947ca818b129e3522797d163192a324c6bf85d71b623b246748ed522ce4d5c6e58dfd27563edc6b88c8f1e5e02fc1b58f37243e445c03390570d8241b48ce8fa92342064c2e991f51e922ab435f877d06b23d5c93290471ab63f947ca8ee31cba04fc0c5894f236e47047f6878b250d4eae11d903d0bae) (ReplayFast.packedGroup 6 0x422c25f8d9b21521c0491b92c7252a3fc4788939b25fa438c15a912f1eaa2ac46818da91d594a5610a8d1521c61fdc6988d2d1d8a327295ed2371a7a41c49638dcd2466459468a908b097e366c854870121c62fc43fb82b51a6234b46858cc122c64b4c82592bd1a7a41c49cd92fd246e4b1c99e8f171a7a41c46e6923322ca33048b192d32096345484584bf1b3642a438090e30fee34c46968ab111163e3494a92d51b52493400790c919763ce49bb8ff11d8a44b295ed37d1f463b2c5c0939f225e33bc7aa92611eca4af46d48f1b1bc24bd295ecff10872327664e8e94a6ef0ba49bb52d59a7a41c469d539ba46e34f483892c71b9a48cc8b28d15211612fc6cd90a90e02438c3fb8d311a5a4e6c96a92bd1a2a422c25f92ff22ce48dc69e9071258e4b540998d5b27363d6c96992351e2e3c6c9be5235a09632f479291131a2a422c25f8d9b21521c0487187f71a6234b491a91131a7a41c46e692372466345484584bf1b3642a4380933d226a21e400390c9227a478c6ef933f23f948d69be8fa322be3fc47968359246a4bd295ed2e119824af48b18f9325a62ac48258f8d1e36353c68a90e3257a3e4c68580cf17e23b2c84b939f0a3a33d26a7cfa325823fc47628c51225b10e474a4ddf9b6a45649238807223d4b569cd92371a7a41c49638dcd2466459468a908b097e366c854870121c60ad496a939b246e34f483892c71b9a48cc8b28d15211612fc6cd90a90e02438c15a8cc1013e458c89792d31d7a3b2c762904b1f464b047f852d59cba331c0969163225e4b4c75e8ecb1d9e3b14825908d22263cb47d18ff1252a4cf46e8d2471bc3432480b8de0a73748dc69e9071258e373497f923322ca345484584bf1b3642a438090e3056a3d546f592e11982027c8b1912f15624b4c75e8ecb1d8a3e348258da91b5a3e8c7f8933d1fe64dda6f5cf5522ce34f4838923322ca345484590e30eee34b46978cc722c6085440c8c9f1ea6430a91bc7db246d3b0e663856722c6116482a4de190f2400291bcd3d20e23e0491b537d9a7a345484584bf1b36412c846937d1f45444e4208741262548de91b8f1d1a2a422c25f8d9b21521c0496991fd20964df47bb933d2226357c6b091a510da45ac72d5113a46e345484584bf1b3642a438091fd25a6412c88990251fb145ae18d916aa6fb33a468a90e31daa3b249cf50259cb60a241d4902499b7345487187f71a6234b466d937ca2274cf478e8d15211612fc6cd90a90e02346c18d8dbb1c5231a489e91131d1e44ac6f0831b1d863cfc6d14ec39d86345487187f71a6234b47e58f3307c244526f0cff1200237847908deb161a45f26f0cc6922564cf46e08de7262637847764fb18bae3ec2960cdaf267a3704174925318d244f4889912b200237ac6f393131c023bb26f5cef51e4622bc9898deb2129400668d913520d23c840a5917ca46f36a46d68dc31a2a422c25f92ff22ce48dc6ad90c910f2112c7e0887b200236b47c98da91dd63c7468d90e3068e34bc69592c110f236a478e8d1b1dea3c84791917b26261a6c58c90691eca4cf471290952736412c96952c1a58244d48398f95262e46b478f8e1d234e37444ba83832626430c96a92389ba33aac6c0916ea5ab2c847a1914ca737345484584bf1b3642a438090e317e24e6c7d15237a19221e443d8da91dd63c7468d8f251dce48da800cda91dd63c7497f91671a36345484584bf20024b546e892c91b523c7469e90711bbe3744969904b1b523c7469e90711a2a422c25f8d9b21c64db479b8c07225a43244fb88791ee63c1c9609135262e4cf48b08fa2a25b345484584bf1b3641846e18fd91b6a13a47d14ddfa5c2377c6d48f1d25fe459c68a908b21c60d1c4598d2f1a5616fc8968d4f16423d0c8618c0719f6405c91a85391e46440c2cf931299f741846e18fd919f609e48934ddfa5fa377c6d48d391a6a346c86e8f211e463dc49898f750d360dbc8348879219246f26efd2c11b5236b46e150019ab63c947738fcf10f6432443c9237a26a41cc7ca91ad1e3e387c7558383266d3f3e7928da91e3a346c97293131c0248f40498fcf246e21e43c68f9523b1449e6568957224d48d668d887b2192405c43c8539226a41cc7ca91031be646b49898e1d2469374669e90711f014b567968da91e3a4b4c82592d525fe3cb46d48eeb1e3a459c68d8d15211612fc6e88d5b1e4a3b9c6d6924710f643244fb88791c6e44d47ca8d83235a45bc78f8e1d234d4b5697e92d51d4e36a478e8d15211612fc6cd90a90e02346c8718b431f463b549cf8ec11d5a3fc296ad2d5258236b48a552d59e3a346c86e8d391a6a3c1c7908f231ee63dc498983f71eea483c9a3c69b06de41a2756cead10f6432496088791e423c8c8d6931306de4d1a756cda925e94b0668d887b219221e489a8f9505b646b26d4cb2f188a4c4a6e8cd1521c60d1c6978d2b002616fc86f533d9a36437469c8d350f3a1c6c99e51d1902a4934634843b225641a489a814b12ea0e0c8e84f7f8c52145498953219a2a48848858dd3208d49be9578bf122494a06700887118e208ec81e90a523b22bf49405079a55e2fc46808ecb1702460c6a39260a4933c440a5900aa34f35ec6bb91a69e973bcc15a8f811a764b441b68ed31d3a268c89792c89fcf11d492952879abe35848b74fed9bb2))))) (q (q (q (ReplayFast.packedGroup 6 0x1fdc6988d2d1bfa271c1f483a523a6405c74a8f39197539be95a92d3191a3f6c64e8d3d20e24b1c9908e6f1a7a41c496392d322d232347ed8de1209636a468d90dd1a7a41c49639167196e362c7668d15211612fc6cd90a90e02438c5f882b5229a49bc68092e11d322e04722912f24c239dc97e8f5506da3d947f889331ab64c344038d531d8545366d48f3b1a36437469e9071258e459c65b8d8b1d9a3b5468a908b097e438c5f882b51f2637f43f9914d273e33bc7ca8dfd1a36437465b8d8b1d9a345484584bf1b3642a438090e317e21fdc6988d2d19ba457c7b28dea9f2b4b845c0936d225e49846ad8f551eca0fa44038359155e410c7344de191163f62737cab121193b0e29e93129bd7474c1f4514d9b523cec69e9071258e345484584bf1b3642a438090e30fee34c46968e99229a4b848af8ff123a64bd49ad90171e5e4c4a95aced51a36437465b8d8b1d9a34548718ea7192a4e7a99ec093247136a6183841926254be697c90c9250d414666e90511eca3cdc8574c9d9b664c827bfcd0b1d3e4e7a66eccdd24c13b1678e8185226932de65b8c951d8932de7628eb3196e3f6c7bf8d15211612fc6cd90a90e024b4c8258c9d1fe14e6e69e90711f01327668a90e30fee34c46968c9b19393f6e69e90712466459468a908b097e366c9644f7f9efe3f6c9cd8d3d20e23b148df8e5d1a2a422c25f92d31b3642a43808da91a063acc8718bf11eca4cf495a8d0519ba4d227edcfdb1bd63c4489a90691e463b0a964d163253e4b2266eccdd24b936a66f58f111a3636a4737887b1bc23e549904e6f9b524bd27cac8d712c246b29cdcfdb1bd63c447628ea51a363c949cd91351f2a41cc1a88a9722f60e0c7378e1f1f653f6e7ed8deb1e223b1475280072132467c7968e36a33f21e48648d15211612fc6cd90a90e0234f47bf919f1d8a444c8df90391a0a44a495a5039a642001c7628d15211612fc8898fdb100640e48b38d5b1d464bb402c90c3237e34f48388e5d1e66483c5658deb1d66438c3bb8bf11a5a34bc64f8de31eb2159c04c913925fa445c95a88a913e23f528cfd2f51a053f565a18fd49eff3dfc9905113a2263b147528deb000e42647ed8f110cb23c948cf805922823cdc8948879247a4c4c4ba91dd21923acc68a908b097e366c85487011a7a438c5f88e6720963f3c7d188311a0634148a290e0a33f3e3c8cf93371cde179c8794d6d9c6e05c48a05129800e44f4788933d22453f6e7888ec51d4a32dc69e90712466459468a908b097e366c8548701229a3c947ed92c71d324b84663916322522ac49378d6d1a064ad443c80071dd636a46da8dc1267a432489e8f0924a62bac97451299a363f6c7628cb71a7a41c49199165258e3a649708cc722c64b4c8258fd3042a30a48949167229a37ac7888eb31a2a422c25f8d9b21521c04871877717e234b469792c1206629b497f8e7310f2001c32c90c9240a48f48ee92f52626340c9a489751062341464f8f65258644e46f18f3f21864c4496b91a5235a35ec6bc820f0f3539ce7ed8d3d20e24b1c7628cb72466459474c92e1198e458c97f914d27363b147888deb229a3c947528351152e444c1ac8e7320e54bfe68a908b097e366c85487011a7a36a45588d02a7373c946f58f1120e648f4761c975262535b67ed8ec5196e34f4838923322ca4b1c74c92e1198e458c8a68f251bd63c4468a908b097e366c8548701156249bc68192b51b524cf489a4fdb992a3b12894d0d722523f6c74d9168a29b345484584bf229937ae7628d15211612fc6f591bf229a34541d8931700de37ac7aa8ec5196e34f4838923322ca422c25f90e30eee34b46978d6d2186356c7518ec325c135b6762916721ae44a464a9168a29b453474d8e9d1852356c8b39038a29b34f483892c6a37f345484584bf1d42356c9699167237e412a6f5cec51bd632546144deb830a3b1465b8d3d20e24a5474d8e991cba37ac81c4e73870639ca91bc6cd22693b167628c291d4e48dc68a908b097e366c69e907125a24b4c943914d209643247d18d6d178e42326b6cf171b5236d46b64ec5a5a648dc94a8ec527363a9c68a908b097e366c854870121c64bfc8a690011a164e7c7678f8d1f9636a47968dd09f973e8c6f85001a7363a9c8a692ff1e22444c95a933d2002448a762d39b1d4e453468a908b097e366c85487011a7a41c487187f71a6234b48258fa31fe23c5c99e8ec5273e342c72e864f1f963a547968bc71e7e3ce468193a11b6a396294acd3d20e24b4295ec78d22ed448e6d79122a0033c44634913d225640028a6cd1521c63b54765939ea56b345484584bf1b3642a481992b49ba33c4499e8db51ba14bfe9cd92ff22ce345484584bf21c60d1c6978d2b1eaa1b346ad8c9722994e6e69e90711b9a48dc97f91672466459468a908b097e366c854870121c61ddc6968d2f258e4e6c97e92bd1cba331c8b1821525a6412c94a8ff11d5a29b466f86791f464ddc7aa89f320aa430a9bbcd15211612fc6cd90a90e0234f49bb8f111b52474496a53779562340a756cd3d20e237349199165257a3974663916325a6412c68a908b097e366c8548701246e4b1c94a8ff127364bf47568ecb1d9e3e8c681933d1b6a36a47888f2d248e170c6f04ead9a3634f48388dcd2466459495e8e5d198e458c969904b1a2a) (q (ReplayFast.packedGroup 6 0x44246c191a3206a36a46dd831b1add36a67f684bf1b3642a4380910f20e23e0472d50359fda12fc6cd90a90e02443c8388f811e7e33fc7078e1323022fc47d18ec924b61ed479b903524ea3f62899d13320e602d485550c5a6aa3b446ea8393205a431479e8fed097e366c8548701221e41c491991651c1e384c8c0819d1b523e0496e8d3aa18b032c7d1930b1bad36a67f684bf1b3642a438093b09d8737046d68f191dd6382c7038e0505f20ba484a830b0a363f0486491a90876392c53d8e389eff382c703880322114a367f684bf1b3642a4380910f20e2383c709918117e23cdc5a1928d26423e8a695ce131c1e34aa6f8cfd31be14c267f684bf1b3642a4380910f1a05434e773930921a54b268548701221e41c491991651b9a4b22896cfed097e366c7d1904b25a54c4e7078e1326aa46045f8930b213f3b34684932119ba427a7edcd3b206a4c8293ad2751b023dca93ad09d1dca35be6bb8d791add4c2e7078e1326aa4c2c93a52959fe23e8c719c4e91ced34ae5938c3f1eea3dc2696c3e522ed438e9578bf1204640ac9d78f749a2b38347098f789cf737f43f983e89b9739ec6e55245a48a372a843d0871b954d4e7cc9352a4eb49d46e55397a72e372a782cf991e0932d665a8dcaa69f4d3c6e54d659f323592770cf991dc14d569aa8dcaa3c347846e550b59f3242d28c7cf99231d415e82b8dcaa5674acc6e54d759f3235d27bccf991ef144368868dca9ee33dc46e551919f32464290ccf992431345e7cc8d16a3873e648e151f19f3247c28cacf992329408e7cc9022a51f3e6494751939f32464a8dccf9923714a969528dca9f4f3e9c6e5502b9f3240aa69ed24b0e313a4e04f8e929b171c3c73b52779e42380c2b69276996f1c6c6d79252a1bb3c2c89153879dba4e1a990cecd1a12498264ec78725b627ac74150ff8eaa4d9e76c93669f17201c3428ffd1f163eea94dd29b09594a9e6e592a721fe439c95d4d1b8bae441a971cf9925c5372e7cc88591b9546068c08f999f32346c64e93211d16437465b8d8b1a7a41c49198d1521c6113415a8d2d1a56373471992951fb64b4c9898d1b1a7a4b4c7198f99193a4c847458dbd126644b47bf83a51d8636a464e93211b7a3e6468d8e8b074a3b0c7ae85d5225a437465b8d8b1a2a438c2268d2d1a563b447fb8f55218a42946ed4da99b524232989d31726260e9480b913d23c63dfc79b8d3919de3b4c69880ab1fee44bc7ae8e99267e377c84653139f32346c64e93211d1636f42a58ec311f2285c9894f7f9a3634f48388dcd252a3f6c7cc8c9d26423a2c6de913d1c5242f469892d0a52b38cc68d90dd1a7a41c46e68cb71b1648cc68a908b097e366c8548701252a38cc7cc8d1b193a4c847458d391b7a42f4007909d07c235c294ad2951da63dfc98392fd264238cc68a8d1b21ba32dc6c58ed31a7a152c7cc8c9d1d1636f4871844d1a5a34ac0558bc71fee42347968f5d1e26491c7e38ec2a5fb4bf48ec912d193a4c846de8f131b52201c8a19246a3b34cfc681512da25a327469e9071040634ea8a1c44b2192003c64e8db51e26346c8ac91430c024762719cd15211612fc6cd90a90e0244b483e8fd89ecf3d9c7194cef9a7a41c49688d39a25a327469e9071063634ea896d3211a2a422c25f8d9b1a3634f48388dcd225a3f6c69c8c9d1e5a42a438082891a0633bc80b83a51b6a4e6c7cc8e8b03323b0a6bdcd7b1af20b5a677cc9d1b6a4e6c8a5512d9a7a34e464e8d15211612fc6cd90a90e023cb41d48d031b6a4e6c8a59017074a4c8464e8f991a363a2c0cc8ec29eff3a9c68a8f7f21c534e669c92949a634b4c8258d1b21ba32dc6c58ed3193a345484584bf1b3642a43808d3d21c61fdc6988d2d1e163c4c7f8908d144644b269ccd3d20e2373444589a31fb5327668a908b097e366c64e8fa320964b4a9cdc1ed00664c4a64ed39b193939be80b85391cd1327668d90dd196e362c7668ed5193a345484584bf1b3642a43808d3d21c639bc69c8cef1a0a34249cf8d0326424b547528eeb1e3236a44f290611bfa1fcc6bf90c9202e3eb41d783a5002e0fa40338c8f1f6e388c82e8a0b239534e69908d391a6a346c86e8d3d20e245a48b092fd1c6a346c86e8cb71b163b3464692b51fb64b4c6f08e6f1a7a41c481a92d512663cdc8258c9d1a2a422c25f8d9b21521c0469e90711d860e9484c901720c24df47528cd125c2336c4d583e11fe23c3c7b951699a36437465b8d8b1d9a34548718bf124c2346c86e8cb71b1615f497e8f651cde4ad48b492d3191a3f6c7668c9d1a2a34f483890e317e2067492d8ea11a36437465b8d8b0afa4bf47b292d32096327468a908b097e366c854870119c209747f88dfd138e44e479d8da91bd544e67378f0f1a36437465b8d8b1d9a34548718bf1227215f497e8f65256a45a48b392d3191a3f6c64e8d3d21161ddc0ce8d2d1a5e42349be8e75193e3a947ae8de307d2430c1d289ab00b242647968e369d434b847508d1b21ba32dc6c5857d25fa3d946468fdb1d9a3c6464d8e949d4342349be8e7519ae3a848df8f5d05262fa476186c1155e40147c786e12086345484584bf22ce438c9d383592076429c8fd88f31f89378669e8d1521c606747ae8da91cea4232761c3e91b3e37e47614e959b523cec68a908b097e366c854870121c6) (ReplayFast.packedGroup 6 0x3e747f684bf1b3642a4380910f26124b247bf90d920e24b1c6d88e0f1c26381c9aa8df120663b3498590d723022d947a88f570cea4d9c72f8f711d8606dc0558f7525b639727a8c3590bae35fc7968f51213a480c9048e3d017e3d2499a90aa9ea33fb425f83591ea2383c7099181056a38147048a97202640ec7528f55096a44bc0db8e5e9f3b356c7ce8d491a423752984cc95192e383c7098e0726aa3fb425f8d9b215237c48198ecd2616435c8b38f7f1afe3cb486c8701221e41c48c092d320964b445e385d7261241cc6a48d5b06b241346f890d71fda12fc8b38e0f1c26381c9aa8d9b215240cc9858c970e02443c83890d925a235246ad8359178e4c248398f7f0bae039c64a8c931e5a46047048ec31702460c72f8f57096a4042826ce5d14da40348268f55015642ac05f8e691cbe37f41db86751d1940365f882b514da498c670900c9a933b347f684bf1b3642a4380910f20e2383c7099181068e2fc476e836d26e240dc7b88e5d1eea29b46a450738d0a42aa703d0d91fda12fc6cd90a90e02443c8388e5b1efe3cb486c8e071c0a3c6c6db8a79248e43247d6814d10f2005c8398d710b86409a72dd30925a23b965e38ab1259135ce6db8f1b14f23f249238d79234621ea761d0d91fda12fc6cd90a90e02443c8388e0f1c26460474992c69ff73fec73451259fda12fc6cd90a90e02443c8388e0f1c2646045f88f93224a3972826c8071c26383c8c08bf121561a146bf81991b663fb425f8d9b21521c047e48e3d2616005c9318fad04ba413285fcef7248d4a366d98eeb0d0a201c8ba8ffd21e723bc71e4f7f9a563fb425f8d9b21521c0488790711a75487686490d49a5743646958fed097e366c8548701221e41c49634d2b9346222c964cfed097e366c9644fe5a27a4bb47148f37225d36566848d94a1b34364969516b9e2a45aa86cd0ab1fda12fc6cd90a90e02443c82590711c1e384c8c08bf11c0a06646fe8db321b23cb47f684bf1b36412c7e990d722ce3f947c98d2b21521c04887921d211a3dfc6ad8abb1dce3814704835921e6166c84c8a97205e42749468ec7033241c485f8ec31b0635cc7728d791f023edc72d4ec3a0963fb425f8d9b21521c047078e1323022fc488a8e371e6e3c549a48fa2a51b3d8c7f684bf1b3642a4380910f1b66412c7098e0f1fe23c3c9468ec3251a3c3c7f684bf20963f4c86b8fe503323e4c8b38e131c0a37647048f7f1ab60d647738abb21e62a5c2cd8495240e40bc7219099239a3cb485f8e371b06200c02c8ee5203e3d143af8c889d87423460386851d86491c8e990c921720ebc8ad50d9a6aa3c743ed90d9090247b48468f6513e24acc72f8fa31a0a41b47648cdd05a2397290ecf631fda12fc6cd904b21521c048878db3180e3c643429247202e0e9485c8fad002e4324225887b1dd637f4838921d191e305c69d93131f4548761d78e1320ba48748d38d8123a94a367878d2b1ec63fb425f8d9b20963f4c86b8fe503323e4c8b390a90e02443c8388e0f1c2646045f889ab251a3f0c7f684bf1b36412c7e990d713563c3c7f2819921521c048878f9322ce19d41f28d5b1efe4234603868505f2436a7e1cfc31f46434c7f684bf1b3642a4380910f1b6641c417c8f8b262634ea869d08d1efe356c86983e11fb53dfe7bf83931ba93dfe7078e1323024ce46ea4d2b9ec63fb425f8d9b1fca36cc6fe904b1fa6435c0cc8f9322ce383c70991811eca34ac9858e5f1f4626ac5a18fc3217a19d40078d5b200a0fa47ae93391ba93f967f684bf1b36412c85487011c0a3f947758f19180e3dfc7f892f921b2392c7d18dc121561a14923887b1d5636048d28dfd234d3f967f684bf1b36412c8548701221e384c7078e071c0a42347968fe51fda12fc6cd90a90e023cf48628f391fe619f47b78dc11e1e382c702831b270a43946bb8da110da3e6c8d48d8122e53dbe7f684bf1b3642a4380910f20e23e048124f39a18a3fb425f8d9b1f46381c7078e1319fe3ce48c0819d1d9240b47b793550fb638147878f5d20e6001c8ee8879213a3fb425f8d9b21521c0488790710712101433e819b272a3e046c191e51cb635dc71e854b21553f967f28ff11eba3dbc9aa8f1d0fb641cc43c80072256427484c907522e2001c84c8879213a087c7078e1323022fc49488e771cbe3cdc85581071ace36fc83d51719f4636ec18d92751ade35848b850759fda12fc6cd90a90e0241d2725ce0f1c2646045f8930b21e94be66dc90aa9eff3dfc6d690d89eff3fb425f8d9b1efe42a4380910f20e234ec9898ec31f453dfe7f684bf1b36301c78c90a90e02383c709918117e236dc86c8f7f0636383c7098fed097e366c7e990d71b6e43649aa8c071e323bac8b390a90e02460422692f9063637047058e0513ee0744747909d235235bc6c09170a5f343ec97c8d5b1356306c72f90c31a5644cc7618ff0a5f30c6c6db8c071e323fb425f8d9b21521c048879071222a3e046c192cb25f2005c11d8fad1f36392c23a8e38a5f336dc6038d6f25f239aa7bfcfa31a024c2c65a90f51e6e3fc46bf82f91a3544ce7638909270d43666038f191c0e38143ed8a7920e643649235025a04a3f62862ccff1fda12fc6cd8e0f1c2646045f8819d218a3c3c7038e050fb644cc7878e0b1c0e21e40038659213a477484c90951efe))) (q (ReplayFast.packedGroup 6 0x32a2719c1c3015a46b2918d1af2462412c71992dea38307b48e04e879e3e3bac78d8f211d55342e76a90331a15438e65490051a063e9647c8fa49fcb37f40cc905307d141969538f7f00563452980cca924ee1a6c7b34cbb860e32ea849cc8321ea39f2653cea919fe0e4c7688e75194e40248499300a01b40348324ce399c63f926cad3511b29427e9a8909e9fb74d447ed4f7f9efe438a64ece87193941469a8905099bb4d4466e5387a3c24e1a779cf7f1de646648488f65005636748194e4d9c9a465a6ebd3511bad4a067bf9280a6cf4d9c8324e939d2641926a6d1e11a9943d69a890f4a187430c8b34d039efe424281bcd8d206d424e8499064a75f4d449d74fe1a6a23f827f4d1e11fd14cbe9979064994f329c83253539efe4d4a9b8d37120c9453e8a79064a6574cac8325339a67241929b1d36320c9369e7bf8da699db340c6765097a6a2425a782cf7f1e094aae92c92aa9d173dfc74552699a0649a2836d35120d94cc67bf9330a5234d4494850f99d0e43e26b2cf7f1ac93abe75790649dc33dfc77050b59efe42d28c7cf7f231d3e9e9a89382a6934d449a45341a6a24d02975d2eb20c94e3e9c79064a6974d2c8324e859d0a41929b6d36d20c935d67bf8d749aa34d446a8537ba6f641929b5d36b20c93de67bf8f78a01340248325183a30641926adcd5b22cd3da69a88f689fc74d447f14e199efe38628bdcf7f22f545f67bf917ca35b3dfc8d652ad9efe4ab28bccf7f22f146ae7bf91aaa4173dfc90552019efe480288bd11722cd408e7bf9022a31b46348324e17a33241928c4d18920c940ae7bf902a9c8b4d44722502d9a0640b2863ce87218d437e6c690de9ceb340c73a4f999efe3e6470b81d4a4c74d449315261a6a2498292fd35124bd44068f09100a4bb4d4492e525ba6a2496a7b6d1e11ed9451e6c691469d073a1c74151379d0e44da7f5ce871fd544666c691189fef47847fb50fda3c243f2882ce872209434674390d0a2af39348ab4e5b9efe3e6492c89fa9e0f4d448328f9319b2335492f926102ae3aba654cca92115379e4fb88791ee63c1c6f350ff9efe41947b190e31a2a00ac87f517f9efe0cb48bf522f9b3638bc25f869925ed3a6e74d8e9f245d348e77e9238a72325bc9c84eb79d6a3adc6914ccb9b1a3ad47599146994326ac90f511d90823e22731d0331cc5459e8b390baa5333dfc6b290b2a60f3d7485750579efe415c9ab5223a38620fc8754d23a0ca340c6918d1f2445435e68190651d4e464c8ca928f231a435c8168d1704d2348c8c450d79a3e345a98ed351263942ee85d90d7260e3f4c8254d6d8cfe4a92957cf7f1d160fa28facf7f20564d5a990d3510bea4c82724ce492115363e5c58d8f0f35415e8118e799a2a3dd2719cfd30e023c4c78690331c663fc2685cd0b1cf14a8e7bf853d1bfa12b446b896122f542564ba90949efb3c8480551e1889a4192743cb6520c947fe3bb90649b1b0d1c8325081927241929a8cbf120c9340e0ce906499c70ad48324e4d9166419271bcd811b0638da75dd28f1d7541968328e4d21654dce2eb93729c9b39341d2906519c606649ad90b69c9b3bcc25f8d9b21521c048878e4d1a064d446d990711f023e5c8408d8d23fe3a1c77984bf1b3642a4380910f1c9a340c6828ce925a6405c30f91e11daa4d446d990711f023df48b391e31f2e426483293572546487c82b91612692174c8fa80bb204a35fc3f992bf222e1a647968e3d1af247946c08d83255e44148688f55129e35b478e9298a1033cb46479024a55f174c0c992af254644748404e4da02e4d446d98e4d1e323cb492351ffa6a23bcc25f8d9b21521c0488790711f0244f480b906523fe3c548b590251a06393497290b6a6a33bcc25f8d9b21521c0488793511942340c838923322ca332c88e8bc71562458a650cef3097e366c8548701221e4abc6d9901720e241949ab92a3223a187c7268ca11d0e3b5472d8f1b1f4e4e5c86c8dd31632411c7fe8ea91a4e201c8f78fdb195a342467c50d9a0ca42da72dd0171c9a36cc79692469943393480b90651e264b9485b53739afe4dca6c6cd611abe3632841c7352105426e7968d71204943a6874909b194a32848b14f67a10e422a65bd0c9001e21ec7908cb705d23aaa7bfcf7f1ece396c6af8d6121b2460496750d9a1b23fb425f8d9b21521c04887907123fa3b949684e5ba1b23fb425f8d9b21521c0488790711cb644b47b38dbb1e2e37047968e0b1c0a3bac53c924710f646a46c08d729ecf3d9c9aa8ee5225a3fb425f8d9b21521c04887908d1e2634ac707896f0e6a4c92707cd2b1c1e384c9aa8ee51fda12fc6cd90a90e02443c8468d7f225a36d47898eeb1b823cb48388e0b1c0a3e042eb8e6b225a37047968e0b1c0a003c436909d235238f46c08d79234539ae73585d71afe44b46da8eeb1b823cb46bc8e3d18e2469c6fe90aa9cd739ac9658d811e1249fc8d48bcb253a491c63886851ae238f41018c3b2699460684291729a573fb425f8d9b21521c0488790711a5634ea9aad0d91fda12fc6cd90a90e02443c83892d0a25b44b486c8fed097e366c8548701221e41c496393551f2634047078e1323022fc465a8b81224932d67038cb4a6ab43647f684bf1b3642a4380910f20e2383c7099181089a381c9aa8df121ae40cc8b3930b258e) (q (ReplayFast.packedGroup 6 0x402a84bcd65212e4b7a94dce05272e49147ab8d0d134e4b8c7018f2125354e6674992c69fbf32a482991671bfa06647ef8f671e424e640cc88790cb240148178d2d1b3e37bc7e25399a0d237cc6f68d9f0d822abc69693989bf30b449b65355a6aa320a807d00f1e363c8c6dc8df925ea491c87b81cb2471403e78d8f231b7237e489a9041201e21e43928dc6a26f3c8c700877d0b864102731c0331e363e2443d8e62a2cf49146814e63a48e201c69d4c879fa6412a65fd2e121521c02970ccc5221e41c2662ccc5197e4b82645cc8b190e4bb294fccc1221e41c271fd29f1c7d4d3e68192459eca49149a78e6322ce4a9c89b92452332320c9a792f71d9a4c84680931d01963d948498e63232e422c6548fa5074a405c97a8ca3267944de84592f71a1a344489b8edb221e320c3808ecd21523a2453a91191a42440289bd071252d4cf67fc925699470e4c8165321a332443c38091972152366c9a792f71eca491464193211cc634346878f9303320d646548fa5074a2abc8218ca31fb24cf491791371eaa20dc7e2859f207d46667319071252d398e7319199232e06646fe83591c3e4b4c9228f65269e4bdc74093531cc63e4c6d9919919223f841ac8199232e320c9199165254e388c7108d1524363b5c76c86c1050e46747d4908b195234946538e17211a3d5c58c904523ae2a6c7a44e1f9c92386c70f8ca926b60e943609005233a3ea48098883208a36046bb8f4923ca3cb48f54fe1a54e3f8472292e09923398c6d98f931d024d4c953934f25ee49147b290711906424c76a8f7f1c8a388c68a8c91232e06646fe80671db20e9480b92f521163fe46928ca6a333398c7c98e8126a64d3c97b92451eca4664838910f19061c047bf90a91c1a345474489a71dc234948455199a5a63d94922934f25ee3a049a98e631f264a9c95d919921523a248cb8edd254e3f8472292e09dbb320c76e8ed12352423497a9017074a3e946544edda5a629d476e8199232e36cc880908b21ce0e4c9ad908d074a2c6480b8f2d1ff946668258fd320663f847228e5c9cc7398c8cc8db31d024d4c953934f25ee3c0497192bb20ae32f470f8e1b248a3d946e69071221e320c3808ecd215206646528e8906b23f341b291b69f9b498c3498d5d1cfa3a0c7868f551e5a39ba6e6ce63233236cc7409353254e4d3c97b8f0125c64aec82b8cbd1c3e49147b28dcd21523f3486392f71e02415c7f68e9326c643449634fed9cba3fb464e91af14ea43429a4cfed1d263972652c5bf14ea4e1c6ab9136a1a33a246038dc31e3236926e6d04b254e3f4c8198ecd1b9a498c2c48d5d21a22f2472e4dcd86ca0b4472e4e63a5a6412c7409353254e4d3c97b92451eca3f4c7318e8126a64a9c9a792f71e024b8c70f8e1b2576415c9228f65215237348388ff919063b446828fa7263a33746ac9387236e3a226e6d2d31d024d4c953934f25ee3c0495d9057197a49147b2923322ca3f349908dcd190642348638ca49cc71c048198e63221e4d24838836505a239728dbc1b705a248a41ac91b721c6404a863c8cf12ae3972652cd07195a455c1d4828919493f367409353254e4d3c97b92bb1f9a3fb47498e5c9f9b06648cb90a91d024d4c953934f25ee3c0497192bb20ae32f470f8e1b1c063d948d78d3b07c23f3474485bf14ea431c89b8f37129e40a47174fcd86b23f3455d8f911cd132f69a9934f248a3d947a68cbd20964b4c97b8699254e0e9480b867b18ca416c9538c650cf60e9480b92f7162a3d346d98cc720e2320c766911b232e3f648458edb20120e4c7fc8d6925ea371473e869324c5331e97b8b151e9a446c69d505b9c5e42a47d18701232e443c8458ca920e23b6c8048db30726423458c8ffd100e3f6a65ed19726b632a288dcdb31f2e35fc05f8f2d1c794cf68f18f97257d4d3e9a78d751d013cae795933ca30307a48c052719bf23cac049927126e943de36090f7223543e66cd8e89207e16fc87c51afa46639848d78cbd20b533066608cc725c132966529162a6ab4a4473e50959062492478888271dea4252783cf93275e3b346808edb1ec64a5c74092bb20ca415c66e8d251c2e3c1c97051a9a0963b347638ff51fe1451e8a38e9d258d381675182371dc6451a9a3c5c3268d4d669668cc1197e4d6267bcecb17023f8a75ad26124be3ad4759813f20ae03ac8c18cf71c2d42f66de8e8b2179382e6d78f1316324e326ddd07d1fb14d766bc8d7726b945ce71b91729c83301c6e18e411b9d36669cb913510f219648028d99195149fe59390569cdf39bc9234cb79b8232dc93f504ba0964b4a896cc17231e42ca7f6c12d1fd9386630084f32359428e29e8d9ea41f483c9a390a31c313b966938edf0faa385a7f6cf010156415c5938c9c9b4b21ec7c783591f9a36947948f2503323ef2967c2cd0e6a36b46d39372a30300ac82b4cf9a0ae487a8f7d04721b3374c9104fbda21642cc90f902b271e3de2731ced11d9a398a88dca030cb244d4805896522353ee66b08d5f1e263ee484291729ddb3c8c776526d938e37f44f8939724da41a484386590ada3ef29cbc5151951496673b8e7ca2cf235c4b08f66999333247408d651fc1366628a8dfd07d212b43888bd51f7a46b28f5c15f23d636648a4519791f232a2922ce8b038602b49228e80a123117c8a75199860e) (ReplayFast.packedGroup 6 0x459c8d750f1a1e23f128b2d165221e1c048548eef254e422c1c98ed11db632a468a919703324d3c7d283a5155e44f482192971f2633b46518cff1e5a39f49768e6921ba325c6498c9506b2320c8048e891daa4ebc69290d71a1a344475190dea52f2abc8218eef254e422c1c98edb1a2a465c0cc914f1e863cb47345165a0963bbc953908b07263b4476d8ca91a2a465c0cc8dfd20e23304662923322ca3e943608aaf233a3ea4821929719523e941d28f97213240f43608db320e248cc8b28cc519823bbc953908b1a2a465c6fe934f19463cb48b183a9178e34ec8d78d7f21824d748b9840b1dee46d294bcf9326724cac8a7929722c63d0c95d8e751cd23f147c08d051a0e2a6c7ec8f4907c24b1c9a492f720423ebc74490871f46080c3078e70a0cb3bbc95392571a763a04832909e9a2b345468c908a9a2b4b4c7aa919703323bbc95391c11952422c76d8d151f26343c8468ff9221e3e9438083a5215244f46cd903f25a64704687908d221e1c048548d9b1ff234547c9908b1eaa3bbc953938f199634547c98eef254e4e3c8e08d0f19523e943608ff9269e495c95e92e299973a242df8c6d19964a5c8a392bb183649fc9229056a07f4bdc30189ab096a40fc7448c6d1b96451c95d852f253e415c97887cd190607a487e52bd9e524af2687cd151f263bbc953908b1db63d5476883932656440499c8d0f209634547c98eef254e422c76d8393229e256c99c8ed11eaa44046a68ff71a4e465c6fe8fd30c0612d47448d5b2152358c81f87011d024aec484902320ae3fc47ba802b1de63c2c7d14d0fa5ee49fc95d8d0f1a22358c6668d9b1d12327c55d871f254240fc43591ff22a934567aa919703323bbc68a92d3211632a47aa8eef269e4a9c8e08fa5074a44f489190971dde4a9c8458edb1da20e4c8808d4d187e415c92b92baa12f423492b8e812576425c7668ec725c1425e93f910f0e0242a46cd8f5522463bbc9538edb269e440487e8d1d212e3bbc9a792a7275e2efc9705097a0ae385c4d380eb1d122aec38f9097207e320c4848ff49a2b4bdc30189ab096a345495d8dcb1d1242a4380910f20e2495a68ad2d3195237f4777934f23824d5c94f8d1526ae408c77792a721163b6c6548dfd269e0e4c6518d4d2202415c7ba8d4517aa40247088c9721ed34568468d15001e40141f488871b7a2f547bf8c829a2b4b4c9ab8eef254e422c8e0908d1ff2443c38090a91b363a2481f92f119063dfc8328d1526e23c1a978d357253e4bc477792a721163b6c6fe934f1b7a4abc1d290cb1b7a3bbc9a792a71e1649347148f371e95432e73e89091fee43f469091471a8e4b8c8658efd249a34ec96889a31d3a338a94fceef254e47047688ed31ff246ba970cc831feb437473e527f9dde4a9c61f927ea2473bbc9538edb269e47048388ff91da20e4c67691011cfa15f486e8c82a48b4e1c3e6903e9ddf3bbc9228d029ddf412c96991c11dde448c641908d211632a47fa92e1253e41c47d1926d25ee414c3668e891c0a3d5c68689a725c6380c95886c11f4a340a829cd031952414c7d28aaf225641a46f98f2d205d381691991651eaa1f6c70292c71562458a891d34f224636bc3608fe51a05448e8918f211a05448e681905319524d3c8918f171b82371c3ed86cd1f0a3d9c7748eab1b42380c98d90311b5e3ea48ce881924da06647d2853d1cfe0e9414392c522563e5c89e91e31f3e47342bc900b1c52407c6f9911f1cca36ac7db50f1953643c298dcdc70d9a1f6c8298f17269e49b47c98d031bfa06646de931b074a1b0455790051952476c89e91e3208644ac7148f211bea3c5c6de8ca90a2a37f42758d2d07d23d9c557869b2256402a6fad00b1b3a14f46f98df51ece452488f9243138236442784f21a69e371c6fe819926360e9489e90051e42473c8bd4dc7a0a64d3c78b8dc7195221e48028fa51a0549b68458f2d1a06414c9a78ca90b8637f49368e5526013bbe77785c31dde340c9cb8dfd248a32a4845926d260237b48028e10a67f4cfc7eb8c8c9ddf340c9cb8f4123824bdc77790711ff2443c6828ec90e024c748548f3f03324a6c6548db30a7a4d6c1d28c8b23ba4d5473e8f9304ba3f7c91487db0d9a3a246fc933ea3bb476c8ee8f1110624c447ee91e4a537340c7779071221e1c0485492f71e5a30a4654908b072240bc7aa86cd1d1236cc29e929aa05f32a49cb8dcf01ea40bc6d9903d25453ae60658f929ddf4bdc92b8e81257635946648f931dde33247c992571d02359495d8d03272e3a4c1688bc9235e4d2c7428f1d1d723acc69d92eb24c636fc3f9905725c635749af8f551fd53bbe72e8eef1a86415c772908a9a873e4c7408d651a0649146a18589193a39249318f551e4236cc75e8d989993495c7408d65257634046648e5d05a23ad288cd26f25be3542925c57309d23972715caa91c56492c6c75021959a12d433a9020a2cf48cc8b2888b1346458a992cf0d05f236b4992935d0af24c448d151c1a382459c88c9017074a42e468151199b5a3cb47fe8b1919514cf612e9262a127469c83191a49f0b3c5c8e7869b1f094c863248a9b23ad466664991889b8f32a483491350d363c847b352399b8646ba87bd2ed07494b7e5c08e5c9dc71ad48ab4ca399fe3b440fe8ca2a28f3b8c8a351239e2e25d48918f859f0a)))) (q (q (ReplayFast.packedGroup 6 0x1c3c9b58e5ca2bb34249668f1b21521c048ae82f9223945767f88d951cba457427491631932455a8fccf0514f242a4380910f212a41c48254d33a0463c6c823922b2216170c6dc935f1ef234cc7ba814b200e47e26ddd0a90e0232b46dd4e4d995a34047268e5d22ba13a47719162a12b36b478d8eeb25ea21ec22590c91f8221e47918f7da35625d484a8f7c9e473c8c700924921263c7c8d6504ba152321c81987011a763fc48258d951cb9407676281851dce40740034d7da1521c046be910f211a1cd46d68f5d1ac2357c7968ffd234a21ea7becf7d235935f66be90a90e02443c967908c9afb42a43808d7d221e424484652379e3629e491b50919abe3584848930f234a21ea848cdad205630a484890a90e02443c838923318523c147d18e9b1cc23f62848cf931ff24ce484890b71a063afc76f81ed221a420c701878d1de139867308f0d2462362c7f84e9b9a0242a4380910f20e248cc74d91b125b233dc6579079254935f66b08d5f1afa36b478d8f2d230e469443d511d9e3636b49c6887b202e44741d290472172442a6bed0a90e02443c846538b9e3a1f6c53c938aa08338047918f1d0fb621048204e61a59a457489a8e609e0b3c148548701221e41c46be938320fa3ec48125383a4664d648d74fb19afe3ec27bbd09122c54a565e39294a0831df482052959562458a9acd359267d366e5588bc722c5412e8258d9b25294d466cd904b26a23cdc18d93831eed47068e090c29c7f38fc93d4fa39b363e8c82552d3a0da4b4a9d8d3b1209533ae71f8cea9a07340c6ad50a99b3642a2846d08d25a5445e6819116a2c738fc65f91629fe33fc4825528b997e4a2a93eccbf24f9333e71f8cbf199d40ee681903b21753fce7f9904aa26b32fc71f89a3226932e66cd92d321521c04887908c9afb4b4c6cd90a90e0235f465c92d31b3635f47ae8daf1d6e42a438091fd221e1e748468cb7211d47f66cd8f5d21521c048fe91731b5e3c5c6e08eed239e32da8b9cd9b259a42a4380907d1fb232fc71f8daf22e646bc4d1888b22c532e6887908d1e0a3c4c8158f5d216e4b947c3887b202e0e9465c90b2a0c7386c83151359116458a847d173199135f678292d31b363adc85487011afa366c854870123fa29e4681908f1a3236bc78b9173226a356c99c8f9319923c5c6d78fc9100e15e472c92469afb40ac887908d1afa07b485b4df79c3a386c84952b9a6ae487a6becf13205642dc7c392e510f6405c1d28cb9216546f66cd904b21521c047f951359e4a1b3489a8879219246f4905508fa11e35f45978c4521ce411a6becdaf1e2e370477691cf196d4846905800ea35f366c8548701242246ba65bceeb1e2e36bc40392471ae6360465b4eed801e3bb486491bd24153bb67008eeca11f36bc664917394f23bac78b8dc11b861f6c603887b2192421472089f7001e45cc84791a71afa241c67e8e032572380c7008c0704764d746af859307ee2cc48d591ad0b3e07b46f78df71b86112c8378fdd0c1e209c7df927322294ae643d8dc303da29e42c08377257242dc7bc902b1db24e3c61f90451eae385a664cd9b21521c049689211a21e41c2762cf251d893ade75b8cc924213ade6d79287213a4dca753ccff19623a9c75b90909993366c854870120fa40927fcd02b25e548469698d9b21521c049088fb9221e4232908cd9b21521c04908928721924c3c968910f20e1463e979918f262d48466cd92d321521c04887908ca26f210489b52d19b3642a4380907d24224b4265fcd9b197d38fe71f8d9b9b36340e25f91c1a382340a8b2ced103fa40b28e0d2d3238245947fc8cc9155e410c1d2913d1f2e4194846910f0e0242a46548d15232e06646fe934f1b6647348b592d3239a35fc6d991c122ca3fe492b8e8119924aec832908d221e1c048548eef254e422c76d81991bfa4d3c9a48ed325ee49346418fc51e860d64744836d1d3a377481b852f1cba415c0f4900ca2d746bc8b583e1190644446e78e69191e42bc917859f06b24bdc79b90f91d1237e472e4fc5a5a6332455790430d8241948e09165211a443c38090a9211632a468a9197033237f477792a71f8a408454d8e891d1a31b41b68e9d1eae3772926c3a5227a3e5c3608dc1249a080c77c90771b1249428e6d2d3238245947fc92572576423477792a71a7647348c092d31d02408c66483a5227a4aec83291c122ca423488787012152465c6fe8eef269e4a9c86e90bd1e2a39f45a18d9d1d8e4bdc7b38f7524fe2c549448ca51d11460664191811fb547368329031195214f48e091651ff2495c6649005250e1b8414391cd155e410c1d291df23b64aec68a9197033237f4777934f254e46bc79693492222373c73492f71bee167c9778e2b1a2533267d28ca8a0cb47048b28ff924ae4b4c6548fa5074a44f47cb8db31f2647048b28ff9211a4d3c740906519924b4c8e09165211a443c38090a91bfa06648cb8d1519523e94360919d1f522abc8218d7f21e20d647448f431dde4a9c1b68e9d1bba3d5c35f8f491e5a4442664d1af22d60f846418c8f19924bda832d2d31d02408c95d8ca91f4a0e9489e8f9323824594846910f0e0242a47fc91971bfa3bbc9a792a720ca320c86e8e7d1d8e331485e8f151686367497b8f671eea49fc9448bbf270e3a22662d1c122ca3fe46628d3b1982) (q (ReplayFast.packedGroup 6 0x36c48548701221e41c492b8d051d9233a478e912b1502122409f81571cba3fc48c48cd319ae3364969918d251649ac65f9282a4d74a3c10e84b109164654935867f1d2e363495b4e979a063a5c82c901d1a7e47fc7a94d3f80b247026b6d1f5205635b4859512b9eba3c741f085d71afe3414764931d24b63cdc73690af002e3ffc747912b1a7d35b68578f370e9e4d449698d6d243d48fe5588bc722c54dce9668d7d21523c1464390331a0a3b246858f4726e63d1c9118f931a0a3b24674902d19263ae4134925d2312486491f5373a2c639d48e1883f21d5460e8c192d29c2f0a241d49162a21b340c76f90cd221934ee1d48d3aa327345c69b91929987330c66a91931dbe385a812d0251b6235846af937323aa21c2812d0a90e0235f483e9024a3073e4c6828ec919d23e9c92d91831d72055c6a3902d2312464c68e92409afb3c146be91f9197232ac6dd90a9190e40cc7b2929321521c0488790711b6e3bac64390331e363df478d8db71eca44648d789e51d66421453c914a9efb35fc7be887b0896432480b8fad1f8241bc4fb83af002e35ec8d789e5191e3b0417c8d511c4a391c6c18d851c6e2b448844e47a34635e471e8fb715ea391c78f91a69d8336dc78d90a9190e40cc7be887b202e112c7e0906f1eca35ec8d789e5210a3cdc7d68017191e43241d789f70e02443c8388eeb1fe23b048b692631a063cfc79281851dce3aac71b8e871b26468c6bc8fb70152388c7235293a0564a4c8599331202e0e9489f90b6a66340ac9499331205642a4380910f20e23b2c96f92632166493c97a8ff104ba1a4c72e937b254936ee65592cd21523c148fc8c87206632e46be8f651a163f646dd8d0921521c0488790712496498492f8ebd1d823cfc7f8938d1a12492c9308eb11d7a497c9a08e4d1cba3a140138fe2a71b36b417c938d10f64e842255331a0c246ba6bdcf1b21521c0488790711eca3b2c96f92631e7e35ec8548701221e41c496f82f916323fc48b68d0326623cbc8d54d7b9af6468c6c093111d0e3fc412e8e5d26f63de484a51859d964b7c9304f7d94f23df2759cd011e6e1d3c930925f26823acc09f8e5d230a4d2c67c53a19f8241bc6a8d3111af6468a7f1c157231132ae8548f0523f2321c8198cb91afa3d943808f931a0243d465590a9190e40cc78d8fe31eca3c6c7c990f51a0236b48548701221e3fc483882f92496354492f91af1e7e3cb49d0887b0896432453c87db1f1241bc4fb8e371c8246ac8d18def1fb93f8e7f18fd89957443c8388ff11e1a3f8c7ec924b2682498492f8e5d02ae04fc6558e85254a352c7575151a2a22794842d0c91f5a42144fb801725513f8e6bf8f651f2643d46808dad1dd642a4380910f1fe241c417c9119235e45444f2887b089643247d690851f8241bc4fb801725523cdc92f8f3f2622468c7ee8e23235a3c7c70e918aa3f347e47f1902b1ac2357c84191a510f5420e6d6929321053f8e78d8d611abe3f1c8d2887aa12b42cc46b896123593f1e39a8dad271947e68548701221e42326becd7d197247e47e3909514f242a43808fe3221e41c478d8db71e0a321c8198f7d2192405c7d690851e4627dc43c83a5002e3fc473d910b1aca21ec6db8f311e6a49dc8548701221e41c47315277a3562c6440390c9029a35fc78d9277204e346a6b2d1af13ca3b1469f92a91a06487c6b28f3722d942568159293205632e46db90b3212a405c1d28e7aa12b42cc65c8db71dd635fc73d8dfd074a425477b91e71e5a430284acdb71e5a491a7e3d1f921523c14643903319723f1c8159095165e094c9105095a1521c0488790711f2642547f88e771e6e474c8ae91af1ca6442a7e3d1f91e0a35f465c8fc72152321c8198cb914f242a43808cb91e3635fc7c98db71f92201c2eb867d0af2491c8838d7308963cdc6c18d851f8239dc8248ff09f8f3f1c92790b29f8f42a4380910f20e247d47c98db71e0a321c819915d1cee3fc485992f51f8e39ea860cdb71ffa23bc860516d9d824db499ed33d1cb93df678d8db71e5a491a791d0c910f2112c7e0887b1e363c8c7be52df94da4b7a954cd6f255245b2937d1d324dd3f8e53c8f051fc642dc8648879029a27dc6bf8f1b163249dc40385d71ae6441c6c1938b204d49de864887910f649dc9a391ac9fc73c6c6db8807248d49be92b8d011d9649bc6a88fe31cba4dec7498e5123721c8269fc3b10e9e34fa835cf3723a641ac8d7515d9f2636dc8e991af13ca41847d6801722c2323c90f51d3a4de4b7a8fcccb923f240ac8e9924f2165474e96690a90e0247e4887907120563f6465c8dad216642e41d29017226a48e28fccfd9197247e47c98dbb23a629e48548f9319723c6c7828c87206634246858f4722ba34647548d271c7e485c85693391a063c9491b887921924b94905515da1521c0488790711f2645747a68b150292092488b9137208e34cc8858ff11bfa454c9b551d39972474c59790b6a3a742a438091d3221e41c28e9cf47197247e47c98dbb21523c1464390331a1634ec68491d322ba3aa46938e3f242e42cc85690b926722abc681912b1e4a48da791cdad1e363bac97a887b219221e479151379e36374c7c4913710f6487c807910a9fb342a4380907d1fb1474e7c98cb921521c040a482492166445c6fe90b922a6474c9b5d1af1b2a) (ReplayFast.packedGroup 6 0x4b347ec91af1b86268c8b14df79c6637dc7de506fa4423a2c85b51c5980e44b47898db51b823bac68c9221163207b4705887b0896432480b91c520de27dc1d791a71b2e387480c8e231c4238949908d3ca1bb44b490f92b91d16442a86acd1921aa43746644e799cf2408a86acf131b6a3bac40385d72676382c86a92111fcd43766da8f0521521c0486e8ff11f523b1c78990c9202e003c1d2915925ce42e45a1910b2166487c8118f7522f62c9c5df90cd270e340a7d4ce0b1ad2488294ed29d1f5236bc7d1928721923f1a6d7d0a90e02443c8464fa9997242a464390331f263ea48548701221e41c47898daf235a37a4823910b1d164d5a7d4d0a9190e3ea481953339d164bca6f4c8070bae35fc6e980330efa37a49998e6f08963eb450891c9002e4e947a251ad9b5e3f648d680331fb236bc78292cd226a48e48c7887b25e64e3c82f8f78a35b411c8858dfd0d0a06640e191ad202e3eb41d2917f00cd46b6966913524713ea67898eeb1f52175c40391ad208e4cec70590e69f5336bc96690a90e02443c8388fd91f524b348d68c07206246ba7d4d04722161a1485c83a5202e40c491c533b9afe37046d7887b2192405c7d6800f002e494c9738e3d22fa2c7c99d50319346222c8b151ad9b5e3c4c6e08eeb0066491c8d6887aa53b4a7465c90311f52411c9b790a9190e40cc8858e8b26ad37fe4fb91a69bd300cc6f451ada192003c97391ad1bfe3c9c84951a7a34e424c8d18e1b1c6e2aec7bd4dc39fb2222c8d74fa9a6de42a464390331f5200cc7008f650e0237047898db51dd63c146e18dd321cd370e6648dc3180e21ec22590c9202e386482f91a721263cac7e089f7243e45f48d18ef51a0638847128d831c6e422460d91e11fe13ea63be80331c023c4c6da85d71afe201c923887b1f52468470c905f1e5649944414cbb963232ea9b7d0a9190e40cc6da8f130e02443c838936f1e2636d401992d110f6432480b905f001e4b9c8be52d1a48e370c40392d0a6df411c8858dfd21721a141d2936f1f6947868e091e12265437686e82f9243a003a999c77d0066175c40393329f8f3c4c7e34d619ac2357c86791a510f54a768548701221e3e8c84692870e6a4324796929c9e0b42a43808f051a1635f48c98f651b624b4c88790711ff23b24682925d19ba33a472e925719a6334466a8d271d92341492e8ce921ea3da468e932f17ee40b468f918d232a32fc8cd5195a51e465268ecce91d72055c68e902c9a4f3e4c693932f1c7e33ac9098cc31d761a4c68f8e7524aa40b275dccc319a21a4c75d4c939a0a3b246748f931d72055c8168c931a3b34748c44ff99ff242a43808db123263d946be8ec91a0a443c8388cdd25a639741689317216a4bca6d8cf051f45464e8c98db1204a40ac8fa923f259a42a47828c87206635f41f0910d1a3e4d4498390b2a21b4ce48868f769b633fe4812d1f5259a409491f90a90e02443c83892571e0a321c8198d7d232636c48e18edf1eba347c3ed83e11e3a3cdc8b090af241d3c762eb87db1eba3c747d392d321b24a649758e2726be3e6286cc5d707c21f6c7ae90d920463dd47138fff0e9e483a76fcf2d26723ddc6818edf0bae43347628f790e8242da8e1d02523ea464c8548d7d1e0a321c81991c31eba36c43ed83e120823cdc6b88e911ee541061f0904121521c047d392d3208e415c33f910b1a5248aa8e1d2cd238648fc8fa8f1d232636c485487011afa3c1464390331a163cb43ed904120fa49bc79b909b213a3e5c6f39178a4df34146748ec91cea458c6588fa72431436685992b91a531d3c8575193a59a35f47ec83a90512458a7bbcd051d9239d47bb5219a432464c6948e3ea3eb42a4380910f20e248cc6be9359235d470e91f92cd21521c0488790711afa3c148128c872066341476491c323ea40ac86c926f235e4a9485b8ea71eba347c85993511b7e42a438083e10a96428c1d29005207a42647cb92a91ade3c3c8b78ff11b064a4465091149d4f39d47539162a54b470c7fc5351a3ea35f43a79351243e4bac95250d9a1b235f28e1d23f259a42a4380910f20e23c148128c87206635f468591c3252a43628e1d2cd215235f47828c872066341476491c3247e42a4380910f20e235f47828c872066342c69d8bc7235e3c747a387db244636c46828ce919623b24934902d1a2e464464a8269019649f48c4931d23ee33f498b8ebf020e339470a51c3a2c639d42dd91c3107e43aa94ad295235e42a4380910f20e234149b9925b1502055c72e8cb3265d496e6d88f5d07c21f6c78e8d051d924c7492d8f37241e3dcc4fb8e8f200a152c9af917f1b3d3dce78e8f72a41f3d7478e8fff2442379c90783f724e93b163ed8ec506b23fea7b9d2751ee621e49c453739a0a3b2473a8ea722c543669668fd91a760a248b14e15a1b2385291fd2cd21521c046be8f05204a321c8198d051d92342c7c98e171fb248fc8d79373193e42a4380910f20e248fc8d78f9324ae341476483e1195e0f842eb8db11f2634146748f1d0fb63c0c68e912b02ae4662781cd7f1b623e4c6828ec919d240b46498eb904d2496c8c48f3719fa39b463880171d1e38dc7b991a31e063bfc8d34cafa05642dc85988f920a242bc72e8f37195e3a7c8c14c9fa2c616ec64f8e751e5a326c7ae8d1f1a4234746b68f5d235e))) (q (ReplayFast.packedGroup 6 0x35d4979507f9c2e4a747b18d051daa33a478290a90e0241fc658929d1ec634147828ed11bae4cac69b4dd79e0a3d8c83f8e17253a4b346eb8f650afa365495c8dbf1b3646ba6ebd07f1c2e4a747b18d051daa3c1476890a90e024b4c6eb8cdd1e6e324c8878e5b20e23cb472e90af1c8a4bcc6ba931699633e4c9958cb12432443c97991f11f4e321483892df262e46bc6ba8dbf9b7e0f84647874f215e005c94088f9240141fe94e8f631a0a3c14768907f216e375c8168eb9265647ba70bd29d259a385c7ec4d37a5e634dc6ca8cdca0ff3d8c83f8f049ec73d8c8548c872066442c7b2929d0e023ec48d7931926b1442e854910b190e40cc8b29269253a3c1467f8f1506360f847d88fbb2666005c1c993391d1e43ec6814cffa1521c0498c929d26b246ba934d0a90e024c6494e8f0524d20e4c9998fb126b246ba8b2d2cd22ca33fc8468f05253a3b448548701216e42cc8f792211db6453c99c8f6d1246256c6328d0326ce39e47bc8d551aae2efc794878d1fe232fc84090e89fe33fc49d88ff3222e20c48d780bf0c923fa46c790dd22ee17fa8b2d08d1e0a4a7499591ee99ff4234782929d259a33fc85b916522c64cac8f7508da4d242de94e8f05072647ba934cf93253a4b3485487011b3649a49d891aea217442c7ec4f639fb2442e94e92cd05120ea48b14e5b91f2285c72d51efa21647ba94ecf05253a3d8c6ca90b7216642349278dad0afa4ae44998f651b6e2c6429e8d9f074a405c4038ffc9ec742346d68db71ec6346496787f31afe37f440386851f4a46ac9008c7110f642fc94652cfa1664b3c8468dad1b6e3c1494e8ecd21521c046808f931afe201c2eb921f24422c640f68da71ffa39b49ae887b1e6e3e3c8d192631b0e3cfc9b393711eae340c25a903a9e7f3cfc7758e791ef21a4c78f8e031fe23c348c5521f9e0a4a7484692cf1b5a34048858f93100e42a438090b3221e41c4766921f271e458473c8f7924c6356434992210b124e1c7f881ed1cba340c78692f527321e346d24fa58d0a2c649b08fa4a59f36b4967908c9b5b4234782929d1b5a427c7b2857d1b2a4ae485b924f163236e49d58f2d1ff9427e84f929c9b5b4a74782907f213e4a7283fcd952165427e84f8fd8a11b42a4380910f21193d8e782929d1ec641fc6d68db724964d5c823914b10f6432480b89f7075e35a47d689e51e320e946fe87f31b6e3bac85c8e01255641748d34fada2963eb400b90c9029a411c6d68f41204d41fe8548701221e42328a5d0471b5a36dc8a59357208e36b483f8d75248d41fe78293571b2a411c83f924b1b5a3e4c76690a90e02443c83886851dee4bd49158e931fe1452e8d78f1913ca452c65d84191cb5411e88590471ba64882700ce011b6e00cc6f4877d1a453bde7008d7f1b6e3bac40385d7006637a43be8ffd1dee3bf4833923b22ea08ec87953579b5a36dc78293571eca15f485992b92756491a9abd07f249636b47c98f4121521c04887907121664d5c95c90c1089643247d689f7029a005c8b092bf222e1a648138f1913ca3edc6bc901b1c6e3d54741910506c22f2472e50c1a0fe3e4c7829357257236b48598ecd21521c0488790711b6e43047f88e93235e2794927914aa04f409c4038fba9d274b7c749933ca6af36b48598db726ae405c1d290a5202e4eac57e917ca6af41fc6d690b321521c0488790711f2643047f893571b6e106483091af25be45b46819271247a2e3457e917aa6af4d5c823524ba59e36b26cac02b03d239e26d6d07f1f263c147ec8dad213e3d942be802b03d239e485992b9275643048548701221e3fc48388d951cba492c9b68d030d0a42e493883590d822abc81091aa9ad335d49d55271883249c283fd07f1ad236dc78293af1a023d942be802b1cf242cc95c93ab218242a4380910f1fe241c473b8d7f1b6e474c83591af18e24a0478c8cbb2355430692792f4a48f37f46bf8db71dd6201c34290b9248e43041d28ef723cd34066db8d011e0a3b34854870121ea49847f88f37221e3c3417c9071223245448d7507f9ad20b3478293af0e6a25bc6bf907f005639e48599391216d41fe6808f051d9a42a438090f524c23fc479b8f0d20fd4eae4e38dfd10f6405c1d293ab26ea30446f291aa9ad33c149d78fd9213e3d940158e7921661a147a08dad21720e9480b8d6925ea46bc825870f24b241c284fcf0521521c0484f910f20e134de7828d371a2e4bcc87f8ccea53b4a7486a8cb91f463bac7828f931a323d8c6e08db51e263e1c7dc8807267641bc8968b191c16369c43d935d1c66468c8318fbca677201c2eb8f131dd64cec7058d609f0f3c4c6da8dc11dd63c147c98f631f0e44b47458e0b1bee21ea745d2211d1642da7c3cf131b6a37047758f051a324b347ec8d6103da382c7c3887b2192405c8be800f1a82380c6fd926724a6424c88590b3237a3ca473c8ec7177e340c81891af1686487c59393869ac3488485c91ab0d81435694e8cb91f4643546b08dc31eca43746bf8f13100e368c2eb880721521c04789907d1afe36d47828edb1a323b4c055910121fa3d747b0924710f6112c7d68fc1002e4ab471e932516320dac7f891d71212167c8e04da3a35e0c6c6d184751a35370e86a8d611e2636d46e08eeb1a323c147b18dc3180e47146fe8d6910f6432480b8dfe9b87) (q (ReplayFast.packedGroup 2 0x3d942be81e9262e48646df8cb3267d3d7696690a90e023c1494e8f631a0a3b4483f91631cea0e4c8879071216e3d7470b92d319ba461479b8e5d235e0b441f09317215e35d49794f2da59a4a7483f9163156246bc7b18f2d21521c047828d051da239d41c9910f20e242dc7ae8e1720a2397472293171b7e) (ReplayFast.packedGroup 1 0xe17253a3d8c6828ed51e0a3b4467492cd21521c0483f91631cea0e4c85b910f20e248cc7968f931eba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40000002200040080045000000000010440000000040400000400000200 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40000002200040080045000000000010440000000040400000400000200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have b56 : plus l z d 56 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 56 = true ↔ _s 55 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 55 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j14.mp) (eq.mp a))
  have b78 : plus l z d 78 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 78 = true ↔ _s 13 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j11.mp) (eq.mp a))
  have b79 : plus l z d 79 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 79 = true ↔ _s 14 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 14 1) = true ↔ _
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
  have b117 : plus l z d 117 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 117 = true ↔ _s 52 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 52 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j13.mp) (eq.mp a))
  exact peel_all [9,34,58,66,102,106,112,156,158,162,175,186,201,205,234] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b29,b33,b51,b53,b56,b78,b79,b81,b87,b93,b100,b102,b117]) rfl
