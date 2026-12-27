import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 55974555)) (leaf 4325759)) (.fork (leaf 140202833862871) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 112706183602251)) (leaf 4571547)) (.fork (leaf 448207512287) (leaf 4243757)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 140202833862863)) (leaf 43432789811215)) (.fork (leaf 99515801968661) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 836910939368709853920291733522)) (leaf 792339655980340863884071403552)) (.fork (leaf 57039645) (leaf 70926084087873))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 52642485)) (leaf 4489643)) (.fork (leaf 767577834835412069279418597398) (leaf 40133315338245))) (.fork (.fork (.fork (leaf 54696447) (leaf 4366867)) (leaf 871577492225609516479488393296)) (.fork (leaf 53959077) (leaf 123708011454621)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 67627817787491)) (leaf 629)) (.fork (leaf 68727060930605) (leaf 121506840682651))) (.fork (.fork (.fork (leaf 49796268086) (leaf 106115288703129)) (leaf 15976151900248694787)) (.fork (leaf 4424161) (leaf 29139004497941))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 11 22 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 26)) (leaf 569)) (.fork (leaf 792339658304644129070137147440) (leaf 460288582399))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 125908377215173)) (leaf 4571537)) (.fork (leaf 18143888236565) (leaf 5014111)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 4325753)) (leaf 45631544647683)) (.fork (leaf 117111747322053) (leaf 4227433))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 99517815234611)) (leaf 121510062301261)) (.fork (leaf 635) (leaf 53689057392))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4489633)) (leaf 70926620958785)) (.fork (leaf 58203051) (leaf 58384695))) (.fork (.fork (.fork (leaf 114912723574861) (leaf 22541666164741)) (leaf 53582199)) (.fork (leaf 58384761) (leaf 4243797)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 70927023808609)) (leaf 127005875314855)) (.fork (leaf 4473319) (leaf 470624609051))) (.fork (.fork (.fork (leaf 18143082831881) (leaf 4456849)) (leaf 4489627)) (.fork (leaf 122606352326811) (leaf 53332555735117))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(endC h 59 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 2 (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 51132727140421)) (leaf 29140078370853)) (.fork (leaf 703197093815532109814848192524) (leaf 467805692693))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 1247920940039705221737177874552)) (leaf 1049843277800734667185996464168)) (.fork (leaf 631) (leaf 53188935)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 4211019)) (leaf 53332555767885)) (.fork (leaf 58384725) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 57793401) (leaf 633)) (leaf 4268551)) (.fork (leaf 35738356211759) (leaf 54155709))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 136904835670185)) (leaf 53332690001951)) (.fork (leaf 62125695672361) (leaf 56711925))) (.fork (.fork (.fork (leaf 4588005) (leaf 66528037642313)) (leaf 4440493)) (.fork (leaf 56908557) (leaf 4407707)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 673482905652448238364382052364)) (leaf 4342043)) (.fork (leaf 58022805) (leaf 95110776053773))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 138003542139035)) (leaf 123705863905425)) (.fork (leaf 69825364418591) (leaf 1158785629216065251710269030484))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 28 7 (by decide)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 55237185)) (leaf 4391267)) (.fork (leaf 4243837) (leaf 55777923))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 112707257475149)) (leaf 112707257376845)) (.fork (leaf 140204578824383) (leaf 1124119076801887445271303995462)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 4555237)) (leaf 58384685)) (.fork (leaf 53008689) (leaf 4260175))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 4407695)) (leaf 123709622067353)) (.fork (leaf 1129071441495703231432567619656) (leaf 123708011454623))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 69827243663455)) (leaf 58006419)) (.fork (leaf 136905641205941) (leaf 53401953))) (.fork (.fork (.fork (leaf 4456857) (leaf 4571583)) (leaf 4227357)) (.fork (leaf 55530505150469) (leaf 4407687)))) (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 827006209981051255601953849414)) (leaf 53942691)) (.fork (leaf 4522497) (leaf 139104127590573))) (.fork (.fork (leaf 69827243728991) (leaf 58384727)) (.fork (leaf 4407759) (leaf 4456951))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(monoC true 2 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(endC h 42 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 57809787)) (leaf 457066963705)) (.fork (leaf 67626206978075) (leaf 4473223))) (.fork (.fork (.fork (leaf 4506029) (leaf 55040553)) (leaf 55056939)) (.fork (leaf 4588027) (leaf 24740957921293)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 67626072694811)) (leaf 4530727)) (.fork (leaf 4292907) (leaf 133))) (.fork (.fork (.fork (leaf 53926305) (leaf 1158785629363652716749034913876)) (leaf 4301323)) (.fork (leaf 85214231748619) (leaf 460154348287))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325721) (leaf 57072417)) (leaf 70926889607285)) (.fork (leaf 4358513) (leaf 4440451))) (.fork (.fork (.fork (leaf 4374829) (leaf 58039191)) (leaf 140204444672231)) (.fork (leaf 99517816021045) (leaf 38521659407)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 16084304263614980227)) (leaf 67627683438675)) (.fork (leaf 113809185431687) (leaf 55530236715013))) (.fork (.fork (.fork (leaf 55220799) (leaf 53975463)) (leaf 43488321625)) (.fork (leaf 940910596906454227163330347068) (leaf 54712833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 3 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 14 4 (by decide)),(monoC true 7 5 (by decide))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 124807791796355)) (leaf 4587977)) (.fork (leaf 4276601) (leaf 475322802985))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 121510330736797)) (leaf 123709890928845)) (.fork (leaf 62127843385361) (leaf 62127843418185)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 4440571)) (leaf 4260161)) (.fork (leaf 1079557465668652625655670014100) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 87421711769627)) (leaf 141304224751809)) (.fork (leaf 68727329169461) (leaf 70925010329689))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 846815668756377456688769843222)) (leaf 69823350956063)) (.fork (leaf 647) (leaf 128108608643239))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 4506057)) (leaf 106114751766697)) (.fork (leaf 140204713140347) (leaf 116008879808643)))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 4571575)) (leaf 55958169)) (.fork (leaf 88521223381137) (leaf 136904298930389))) (.fork (.fork (.fork (leaf 35738356211743) (leaf 4555257)) (leaf 55024167)) (.fork (leaf 68726792233005) (leaf 2698708711537573147103288501221146424141955106))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (leavePort h 48 (sub (by decide)) [50, 51, 53, 57, 33, 17, 114, 115, 117, 121, 97, 81] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 133605898084451)) (leaf 57645927)) (.fork (leaf 56548065) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 455724622579) (leaf 4342101)) (leaf 95115071070253)) (.fork (leaf 121509793800269) (leaf 26941055115281)))) (.fork (.fork (.fork (.fork (leaf 4276551) (leaf 4538849)) (leaf 955748349207967563039883952259)) (.fork (leaf 95115071037453) (leaf 66526963769431))) (.fork (.fork (.fork (leaf 4538779) (leaf 66528305913909)) (leaf 41877512257)) (.fork (leaf 4424149) (leaf 4465183))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 443375084243)) (leaf 35736342749201)) (.fork (leaf 70927023349823) (leaf 4358465))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 69827109511223)) (leaf 807196751205625974773244248070)) (.fork (leaf 55073325) (leaf 4211027)))) (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 53331750395921)) (leaf 445254361817)) (.fork (leaf 4211071) (leaf 58384765))) (.fork (.fork (.fork (leaf 57056031) (leaf 4276581)) (leaf 38655893521)) (.fork (leaf 434515632827) (leaf 42280214599))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 51, 3, 99] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨⟨(monoC true 24 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 40266702889)) (leaf 48934106603603)) (.fork (leaf 453979579121) (leaf 69827109511255))) (.fork (.fork (.fork (leaf 56679153) (leaf 62125695688749)) (leaf 85218258313243)) (.fork (leaf 70926621089897) (leaf 440556167885)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 767577834835439091427274276902)) (leaf 4358525)) (.fork (leaf 57105189) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 4292987) (leaf 7129)) (leaf 476799378221)) (.fork (leaf 4309265) (leaf 4407683))))) (.fork (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 127008828350631)) (leaf 69827243532351)) (.fork (leaf 575) (leaf 470356140827))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 125909316690019)) (leaf 463241732871)) (.fork (leaf 138003407855771) (leaf 112706183602245)))) (.fork (.fork (.fork (.fork (leaf 4227425) (leaf 577)) (leaf 103915996995637)) (.fork (leaf 4456905) (leaf 792339658304644129070137147424))) (.fork (.fork (leaf 55614063) (leaf 4538835)) (.fork (leaf 58186665) (leaf 70927023743041))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 22 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(limitC h true)⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(incC true 26 52 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 101717107974297)) (leaf 62129453998121)) (.fork (leaf 88521357598865) (leaf 5021748))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 56875785)) (leaf 1109271653573455062324326301760)) (.fork (leaf 137997098901619) (leaf 4440549)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 22541666164743)) (leaf 639)) (.fork (leaf 48051224604) (leaf 56498907))) (.fork (.fork (.fork (leaf 43756789853) (leaf 141304224768237)) (leaf 4571535)) (.fork (leaf 1163737994057491022556762914902) (leaf 62129722662957))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 911196409186092210183895384112)) (leaf 95111849811981)) (.fork (leaf 53205321) (leaf 99513654485043))) (.fork (.fork (.fork (leaf 58384681) (leaf 69823216607263)) (leaf 1143928535577245169356555534414)) (.fork (leaf 1030033819615609698666218127392) (leaf 4440499)))) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 62126769446957)) (leaf 436126442177)) (.fork (leaf 4325729) (leaf 4456897))) (.fork (.fork (.fork (leaf 4506083) (leaf 657)) (leaf 55827081)) (.fork (leaf 72019286728707) (leaf 4292929))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 841863304062557166928214507588)) (leaf 4497955)) (.fork (leaf 54663675) (leaf 681))) (.fork (.fork (.fork (leaf 88520954880137) (leaf 4440501)) (leaf 103915996749877)) (.fork (leaf 35738356228129) (leaf 54319569)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 72019286745091)) (leaf 133605897429091)) (.fork (leaf 99516339658901) (leaf 55990941))) (.fork (.fork (.fork (leaf 4374827) (leaf 51129505521691)) (leaf 57269049)) (.fork (leaf 123710025162959) (leaf 43433863553039))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 76424849481731)) (leaf 4260193)) (.fork (leaf 4391239) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 57285435) (leaf 99509896421429)) (leaf 470758843163)) (.fork (leaf 4555177) (leaf 124808731320451)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 136904835915945)) (leaf 70927023743073)) (.fork (leaf 641) (leaf 1267728283084220669928156954752))) (.fork (.fork (.fork (leaf 871577491081897872010833952800) (leaf 140204577906811)) (leaf 57731139264581)) (.fork (leaf 141304358772929) (leaf 4374811))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 3 (by decide)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 57, 113, 121] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 881482221023039860632889884708)) (leaf 138005018599603)) (.fork (leaf 130307497500845) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 58384737)) (leaf 1054795642494563965795006758954)) (.fork (leaf 110511187435657) (leaf 4334095)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 14844950634499)) (leaf 99509896388659)) (.fork (leaf 4276565) (leaf 478410187567))) (.fork (.fork (.fork (leaf 4571523) (leaf 437468783299)) (leaf 55433817)) (.fork (leaf 473846227747) (leaf 136905775440055))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 44531361898505)) (leaf 965653078595662189055595044870)) (.fork (leaf 461496689413) (leaf 4276579))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 643)) (leaf 4473301)) (.fork (leaf 48856629288) (leaf 54893079)))) (.fork (.fork (.fork (.fork (leaf 4440491) (leaf 985462537371051437238592258062)) (leaf 4473241)) (.fork (leaf 53332690018391) (leaf 4522489))) (.fork (.fork (.fork (leaf 112706183635021) (leaf 112705378295877)) (leaf 40134926016521)) (.fork (leaf 139103053652125) (leaf 135805324288227))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 134702859460661)) (leaf 4210987)) (.fork (leaf 51407077454) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 57219891)) (leaf 4210991)) (.fork (leaf 70927023611969) (leaf 55810695)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 42334217674757)) (leaf 4522491)) (.fork (leaf 112713566101581) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 123709085573321)) (leaf 54335955)) (.fork (leaf 86322065793051) (leaf 13745036271621))))) (.fork (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 66528037642341)) (leaf 61026049810447)) (.fork (leaf 57662313) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 54352341) (leaf 47380054034)) (leaf 139104127393965)) (.fork (leaf 593) (leaf 53328528793617)))) (.fork (.fork (.fork (.fork (leaf 119307817394325) (leaf 123708011454617)) (leaf 473443525411)) (.fork (leaf 4432411) (leaf 4342033))) (.fork (.fork (leaf 807196751205662003570263212038) (leaf 4325717)) (.fork (leaf 135805189939383) (leaf 478275953455))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(monoC true 25 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 55] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(incC true 28 56 7 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 762606125262424593148619816980)) (leaf 645)) (.fork (leaf 123709622493337) (leaf 4227441))) (.fork (.fork (.fork (leaf 4424189) (leaf 137996964618331)) (leaf 4391251)) (.fork (leaf 70927023825015) (leaf 41743278143)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 107212249784323)) (leaf 40134925950983)) (.fork (leaf 1247920940039705221736103870584) (leaf 54483429))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 135805726941411)) (leaf 72018749874179)) (.fork (leaf 871577492225609516479488393248) (leaf 679))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 1163730740281207899548793618518)) (leaf 98416693764227)) (.fork (leaf 851768033450251791294590943256) (leaf 4473289))) (.fork (.fork (.fork (leaf 4325757) (leaf 4555261)) (leaf 473980461859)) (.fork (leaf 101716972740661) (leaf 4505987)))) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 4424089)) (leaf 469282267927)) (.fork (leaf 1143928535577249675705230868558) (leaf 4424081))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 585)) (leaf 440690401997)) (.fork (leaf 24740152582149) (leaf 137997233135739))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 4588003)) (leaf 464718308107)) (.fork (leaf 1252872095844639916863203786938) (leaf 4522493))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 53025075)) (leaf 112713566560333)) (.fork (leaf 11545476112387) (leaf 125906229502117)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 4292989)) (leaf 4276521)) (.fork (leaf 65424633258023) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 122) (leaf 4260113)) (leaf 4243739)) (.fork (leaf 123709622493385) (leaf 66524816023605))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 61027123585067)) (leaf 443509318355)) (.fork (leaf 55528894341157) (leaf 42414448713))) (.fork (.fork (.fork (leaf 4325659) (leaf 464584073995)) (leaf 1267728283084220674327277207680)) (.fork (leaf 4243835) (leaf 134702322327605)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 85221748859011)) (leaf 653)) (.fork (leaf 22541129293829) (leaf 62129856700463))) (.fork (.fork (leaf 846815668756404478286534066198) (leaf 4276563)) (.fork (leaf 5014110) (leaf 123709085573325))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 1049828770395719859609753681960)) (leaf 4407731)) (.fork (leaf 876496006111077417330701516834) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 97318389293101)) (leaf 4596271)) (.fork (leaf 4227417) (leaf 120406925860891)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 4227369)) (leaf 4292939)) (.fork (leaf 70926889607261) (leaf 70926889590897))) (.fork (.fork (.fork (leaf 48453926946) (leaf 57432909)) (leaf 110510650499207)) (.fork (leaf 52883652708) (leaf 118210990497927))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 1143928535577249675704961974350)) (leaf 4555247)) (.fork (leaf 4489679) (leaf 4374825))) (.fork (.fork (.fork (leaf 435992208065) (leaf 123705863938201)) (leaf 25839664226311)) (.fork (leaf 4497955) (leaf 226)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 4366867)) (leaf 931005867666333555936184696888)) (.fork (leaf 66527500738601) (leaf 64328208916533))) (.fork (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 55531042086981)) (leaf 1168690358751333830316596461656)) (.fork (leaf 114912724033613) (leaf 53385567))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 139103322218709)) (leaf 58384717)) (.fork (leaf 4571573) (leaf 106113677893785))) (.fork (.fork (.fork (leaf 4227393) (leaf 68726792429613)) (leaf 26939175854089)) (.fork (leaf 136901614297269) (leaf 827006209981051255601953849358)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 53221707)) (leaf 87421443301511)) (.fork (leaf 35737416622125) (leaf 91818415939715))) (.fork (.fork (.fork (leaf 4571585) (leaf 85218258296859)) (leaf 61027123585039)) (.fork (leaf 80814775779332) (leaf 4424137))))) (.fork (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 1084509830141125496230477217846)) (leaf 62129454227497)) (.fork (leaf 4440475) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 476933612333) (leaf 737863646672391243276268879882)) (leaf 125909315919971)) (.fork (leaf 4342047) (leaf 26941189365801)))) (.fork (.fork (.fork (.fork (leaf 54139323) (leaf 4563499)) (leaf 4596271)) (.fork (leaf 464449839883) (leaf 4260217))) (.fork (.fork (leaf 53332690051161) (leaf 117110136316053)) (.fork (leaf 4276567) (leaf 891386950410734484999266664520))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 24] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 8 4 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4260111)) (leaf 127008023044231)) (.fork (leaf 53565813) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 4522395)) (leaf 56892171)) (.fork (leaf 123709085556881) (leaf 4227453)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 123705863954585)) (leaf 1084509830362490931464203714614)) (.fork (leaf 64328477483107) (leaf 4571545))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 58384705)) (leaf 4522465)) (.fork (leaf 4432411) (leaf 85218258280459))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 35736342749209)) (leaf 140204578857083)) (.fork (leaf 92918464454791) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 4260137) (leaf 46173003905)) (leaf 671)) (.fork (leaf 4211023) (leaf 472235418401)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 469148033815)) (leaf 110512261111943)) (.fork (leaf 56187573) (leaf 466194883345))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 871577492225609516479219892256)) (leaf 136904835915977)) (.fork (leaf 54532587) (leaf 4211043))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel))⟩,⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 4407723)) (leaf 99509627953173)) (.fork (leaf 4489697) (leaf 4342113))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 23641312026627)) (leaf 452368769771)) (.fork (leaf 4538777) (leaf 113810124955783)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 58384671)) (leaf 4407743)) (.fork (leaf 50601672770) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 450892194535) (leaf 119311441666201)) (leaf 4391281)) (.fork (leaf 35737953558581) (leaf 455858856691))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 57990033)) (leaf 56171187)) (.fork (leaf 4334095) (leaf 141304224768245))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 53332555702301)) (leaf 106113677910169)) (.fork (leaf 130) (leaf 70926889607277)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 15971647750865510403)) (leaf 58383297)) (.fork (leaf 25840603750407) (leaf 4391257))) (.fork (.fork (.fork (leaf 136901614280873) (leaf 95115071037483)) (leaf 56859399)) (.fork (leaf 39033266823171) (leaf 70926620958809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(endC h 14 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(monoC true 23 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 466060649233)) (leaf 4506061)) (.fork (leaf 1129066605497276867736515969096) (leaf 8246941245443))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 1049843277800703140339202981928)) (leaf 250)) (.fork (leaf 4276535) (leaf 53328528777233)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 87421577420827)) (leaf 4456961)) (.fork (leaf 44) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 99513654485029) (leaf 110512261243017)) (leaf 4506085)) (.fork (leaf 141302345244833) (leaf 1143923699357457876775989264462))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 56154801)) (leaf 139103322218701)) (.fork (leaf 4210971) (leaf 4555199))) (.fork (.fork (.fork (leaf 55450203) (leaf 4260167)) (leaf 34637770743823)) (.fork (leaf 4227429) (leaf 133606166782051)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 2163392811492445440261135065858036871672676356)) (leaf 66527500640329)) (.fork (leaf 4235779) (leaf 139105066262651))) (.fork (.fork (.fork (leaf 109411004637315) (leaf 109410601984131)) (leaf 472369652513)) (.fork (leaf 615) (leaf 4391293))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 4276489)) (leaf 54876693)) (.fork (leaf 4276503) (leaf 43085619283))) (.fork (.fork (.fork (leaf 4292893) (leaf 88521357615247)) (leaf 53332287332425)) (.fork (leaf 747768376060085868192602570766) (leaf 54628696190)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 454113813233)) (leaf 130304007577645)) (.fork (leaf 53330676293663) (leaf 57826173))) (.fork (.fork (.fork (leaf 139105067229307) (leaf 54499815)) (leaf 56351433)) (.fork (leaf 69826572574767) (leaf 57596769))))) (.fork (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 127007486189767)) (leaf 4440573)) (.fork (leaf 106113677861009) (leaf 130305886822477))) (.fork (.fork (.fork (leaf 56367819) (leaf 4309347)) (leaf 1129071441495734758279361364040)) (.fork (leaf 4473315) (leaf 432904823479)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 139104664461493)) (leaf 134705544077493)) (.fork (leaf 136904298930329) (leaf 463107498759))) (.fork (.fork (leaf 53017886822) (leaf 172)) (.fork (leaf 53331750395977) (leaf 127004935774343))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 2 (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(monoC true 20 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(monoC true 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30238650327047) (leaf 39058595863)) (leaf 668530540958600925356459376646)) (.fork (leaf 4325683) (leaf 53002939))) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 4358443)) (leaf 95111044505643)) (.fork (leaf 1158785629363652716749034520660) (leaf 69825364353055)))) (.fork (.fork (.fork (.fork (leaf 4276519) (leaf 119311307448473)) (leaf 123705863954577)) (.fork (leaf 137997233119323) (leaf 70922862583841))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 70927023824991)) (leaf 58384669)) (.fork (leaf 101716973658265) (leaf 4292961))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 66526963769429)) (leaf 124808194449539)) (.fork (leaf 469013799703) (leaf 18144022454295))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 4268551)) (leaf 4456865)) (.fork (leaf 583) (leaf 99513654517813)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 53332287299657)) (leaf 822024830477183337389646970892)) (.fork (leaf 443643552467) (leaf 1193447346517305449837751713954))) (.fork (.fork (.fork (leaf 4227337) (leaf 473711993635)) (leaf 85221614641283)) (.fork (leaf 55401045) (leaf 4309289))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 27] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(incC true 25 50 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 50064736314)) (leaf 1015176725534081272640691126410)) (.fork (leaf 1044890912811712427400822308902) (leaf 66528440164439))) (.fork (.fork (.fork (leaf 470893077275) (leaf 4505991)) (leaf 91819355463811)) (.fork (leaf 58399683) (leaf 1242968575345848894931856703606)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 4358445)) (leaf 448073278175)) (.fork (leaf 53332689936415) (leaf 44025258081))) (.fork (.fork (.fork (leaf 58384741) (leaf 56515293)) (leaf 35737416605713)) (.fork (leaf 4342093) (leaf 42951385169))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 1257824460501553204927940493436)) (leaf 87420906365063)) (.fork (leaf 4276537) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 120406926254107)) (leaf 67626341195803)) (.fork (leaf 95111849844781) (leaf 452637237995)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 649)) (leaf 101717107974313)) (.fork (leaf 57613155) (leaf 1129071441200555326253214793800))) (.fork (.fork (.fork (leaf 4424097) (leaf 4473257)) (leaf 4309291)) (.fork (leaf 139100905971885) (leaf 985452865374135659451705769998))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 67, 115, 19] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(incC true 11 22 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(monoC true 21 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 27 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 451026428647)) (leaf 40134925950981)) (.fork (leaf 4374801) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 138005018534011)) (leaf 4325755)) (.fork (leaf 68727597867061) (leaf 4587991)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 447939044063)) (leaf 4325661)) (.fork (leaf 4522451) (leaf 140204578693311))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 4292941)) (leaf 767577834835439091427274276886)) (.fork (leaf 69827243729007) (leaf 945862961526514563876414799934))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 727958917284696616160911966214)) (leaf 911196408632676376074215096368)) (.fork (leaf 444985893593) (leaf 133606032564323))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 138005287166179)) (leaf 455590388467)) (.fork (leaf 935920755438411884356153589818) (leaf 1247918824308831417896466317432)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 58219437)) (leaf 114912858317001)) (.fork (leaf 127007083520135) (leaf 70925010083873))) (.fork (.fork (.fork (leaf 747749031476021552104815771662) (leaf 49259331630)) (leaf 99513654550581)) (.fork (leaf 35736342732817) (leaf 92919001391241))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(incC true 11 22 4 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (missingC h 22 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 4374837)) (leaf 1247920940039705215139034103928)) (.fork (leaf 42334217707533) (leaf 138005152948451))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 86322064891931)) (leaf 56138415)) (.fork (leaf 16079734143533146123) (leaf 29140078338053)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 92919001325703)) (leaf 51944013910)) (.fork (leaf 141304358969569) (leaf 4587993))) (.fork (.fork (.fork (leaf 47832447049751) (leaf 70926889590881)) (leaf 4391255)) (.fork (leaf 1104319288879598739917588643902) (leaf 4342045))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 55630449)) (leaf 127008023060679)) (.fork (leaf 4530727) (leaf 141303956119745))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 54843921)) (leaf 14844816416771)) (.fork (leaf 91818818592899) (leaf 467671458581)))) (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 99509359386645)) (leaf 99513654485013)) (.fork (leaf 120406926319643) (leaf 4456929))) (.fork (.fork (leaf 17043571204103) (leaf 125907840344261)) (.fork (leaf 4301323) (leaf 85214097530899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 441898509007)) (leaf 54494462076)) (.fork (leaf 22541129293831) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 475054334761) (leaf 46734412161093)) (leaf 42336097181701)) (.fork (leaf 58384693) (leaf 55417431)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 97318390276241)) (leaf 35737953542169)) (.fork (leaf 127008828317795) (leaf 4227345))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 34637770743847)) (leaf 54680061)) (.fork (leaf 70926889525345) (leaf 48933703852041))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 112705378295821)) (leaf 4440531)) (.fork (leaf 53330676293661) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 4489723) (leaf 443777786579)) (leaf 53331750412365)) (.fork (leaf 473577759523) (leaf 51132995575837)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 4292891)) (leaf 53330676293649)) (.fork (leaf 45636067449) (leaf 4243813))) (.fork (.fork (.fork (leaf 4538769) (leaf 33538661785629)) (leaf 4555191)) (.fork (leaf 4227373) (leaf 127008962797667))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 29 59 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(monoC true 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 4] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 139105067032699)) (leaf 52229017165851)) (.fork (leaf 732911281978543932467369525284) (leaf 4210983))) (.fork (.fork (.fork (leaf 53598585) (leaf 5021876)) (leaf 599)) (.fork (leaf 931005867408065628105368862776) (leaf 4456911)))) (.fork (.fork (.fork (.fork (leaf 772530199529286403885239697432) (leaf 103915728511021)) (leaf 46843117578)) (.fork (leaf 14844279480323) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 4424185) (leaf 1129071441495734758279226654792)) (leaf 851768033450220264447797690392)) (.fork (leaf 437603017411) (leaf 1084492905179650891422031331382))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 4489645)) (leaf 45501833335)) (.fork (leaf 457201197817) (leaf 70927023825007))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 4465183)) (leaf 40133315338247)) (.fork (leaf 841863304062539150880236142612) (leaf 50467438656)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 457335431929)) (leaf 85214231765019)) (.fork (leaf 128106594902153) (leaf 4276531))) (.fork (.fork (.fork (leaf 44964896879) (leaf 841863304062557166928214392852)) (leaf 48185458718)) (.fork (leaf 35737416605737) (leaf 4522393))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20, 12, 60, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 55531042054213)) (leaf 123705863938193)) (.fork (leaf 120407060602907) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 72018481422339)) (leaf 841863303177095435342177665044)) (.fork (leaf 437334549187) (leaf 57252663)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 46574649350)) (leaf 136904298930377)) (.fork (leaf 140204578660475) (leaf 37933755179011))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 112713163448397)) (leaf 24740957888517)) (.fork (leaf 1059748007188411278803332268172) (leaf 475188568873))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 35738356146207)) (leaf 52822711)) (.fork (leaf 124802288099427) (leaf 47245819920))) (.fork (.fork (.fork (leaf 42145980485) (leaf 53762445)) (leaf 118211393167559)) (.fork (leaf 46734143692805) (leaf 4243755)))) (.fork (.fork (.fork (.fork (leaf 53332555800661) (leaf 445120127705)) (leaf 461765157637)) (.fork (leaf 4489725) (leaf 4456873))) (.fork (.fork (.fork (leaf 4407791) (leaf 56924943)) (leaf 68725718491165)) (.fork (leaf 4571527) (leaf 100617327796375))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 53332690001999)) (leaf 137997233119347)) (.fork (leaf 4473317) (leaf 53746059))) (.fork (.fork (.fork (leaf 4243787) (leaf 12644987756547)) (leaf 70926889394241)) (.fork (leaf 85214097530891) (leaf 43354087511)))) (.fork (.fork (.fork (.fork (leaf 38118957065) (leaf 625)) (leaf 1158785629363639204299945443412)) (.fork (leaf 911196409186092210184164016208) (leaf 39192829977))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 931005867666333557036501762104)) (leaf 62128917192781)) (.fork (leaf 56531679) (leaf 123709622395033))))) (.fork (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 53286355050)) (leaf 4587989)) (.fork (leaf 68725718556701) (leaf 4243789))) (.fork (.fork (.fork (leaf 66527500640313) (leaf 4374849)) (leaf 87421577486363)) (.fork (leaf 4276533) (leaf 911196409186092210184164016176)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 4571571)) (leaf 653673446877058986333161201670)) (.fork (leaf 4374813) (leaf 1104319288916514748262167855166))) (.fork (.fork (leaf 135805190037703) (leaf 742796666782183246296282071052)) (.fork (leaf 99517413531813) (leaf 7147429601283))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [52, 44, 28] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12, 20, 36, 68] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87, 79, 127, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 708149458509379421723259224078)) (leaf 53778831)) (.fork (leaf 107211712913411) (leaf 88521357615255))) (.fork (.fork (.fork (leaf 4538837) (leaf 4325715)) (leaf 4456953)) (.fork (leaf 52212482138) (leaf 84122371432583)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 4243741)) (leaf 106114751766673)) (.fork (leaf 1049843277800734667185862017064) (leaf 114912858316945))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 118207768879239)) (leaf 4309293)) (.fork (leaf 665) (leaf 34638307647519))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 70926621089889)) (leaf 55253571)) (.fork (leaf 141304224751841) (leaf 4391243))) (.fork (.fork (.fork (leaf 51809779796) (leaf 61027123585063)) (leaf 74225826193411)) (.fork (leaf 4210975) (leaf 17044242358287)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 461630923525)) (leaf 141304224555201)) (.fork (leaf 136905775308983) (leaf 451160662759))) (.fork (.fork (.fork (leaf 40132468775) (leaf 4227381)) (leaf 136905641074869)) (.fork (leaf 4522421) (leaf 72019286777859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 85222151577731)) (leaf 46732801122309)) (.fork (leaf 4292909) (leaf 4235779))) (.fork (.fork (.fork (leaf 4424193) (leaf 4260209)) (leaf 911196409186092209084383756336)) (.fork (leaf 53332287348809) (leaf 476665144109)))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 114912724066501)) (leaf 114912724066449)) (.fork (leaf 4456839) (leaf 442032743119))) (.fork (.fork (.fork (leaf 4571561) (leaf 1105924)) (leaf 812149115899509319876720771140)) (.fork (leaf 80823433846787) (leaf 1138976170883411369896697168012))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 4522453)) (leaf 136905775440087)) (.fork (leaf 4587981) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 29139004465157)) (leaf 136903762026697)) (.fork (leaf 47830836371463) (leaf 69825498701903)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 30239724216359)) (leaf 111610833232003)) (.fork (leaf 53332555767837) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 4440533) (leaf 1247920940039705221737177612408)) (.fork (leaf 54303183) (leaf 931005867666333557035696324664))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 1 (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1223161534459014884902751813742) (leaf 58384753)) (leaf 68725718556749)) (.fork (leaf 7194383321030331514884) (leaf 57730333745161))) (.fork (.fork (.fork (leaf 42817151055) (leaf 4587987)) (leaf 4555235)) (.fork (leaf 76425118900227) (leaf 56335047)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 123709085556937)) (leaf 120407194820635)) (.fork (leaf 688339998553290462583100424198) (leaf 4407751))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 4276569)) (leaf 435857973953)) (.fork (leaf 455456154355) (leaf 66527500738633))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 62127843434573)) (leaf 57088803)) (.fork (leaf 44535388905489) (leaf 4506023))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 57629541)) (leaf 1084509830362490931463398277174)) (.fork (leaf 4424105) (leaf 4506027)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 53332287348821)) (leaf 62128917192777)) (.fork (leaf 53823291506) (leaf 4391245))) (.fork (.fork (.fork (leaf 70926889525313) (leaf 4407779)) (leaf 4538755)) (.fork (leaf 4309361) (leaf 67627683438643))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 87, 55] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [44, 52, 4] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 109411541508227)) (leaf 98)) (.fork (leaf 623) (leaf 471966950177))) (.fork (.fork (.fork (leaf 4563499) (leaf 106115557138605)) (leaf 136901614280857)) (.fork (leaf 112711552868493) (leaf 139104933028021)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 130306155323469)) (leaf 454248047345)) (.fork (leaf 4407767) (leaf 1223161534459014884901141201006))) (.fork (.fork (.fork (leaf 4391269) (leaf 136904835899561)) (leaf 70927023808625)) (.fork (leaf 792339658304644129070137081888) (leaf 56695539))))) (.fork (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 66524279136309)) (leaf 4407783)) (.fork (leaf 464852542219) (leaf 136903762043081))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 137997098901595)) (leaf 46440415236)) (.fork (leaf 70926084153425) (leaf 136905775325399)))) (.fork (.fork (.fork (.fork (leaf 727958917284660587363893002246) (leaf 34636696870927)) (leaf 52231030431771)) (.fork (leaf 4325697) (leaf 58384657))) (.fork (.fork (leaf 31339772813353) (leaf 452771472107)) (.fork (leaf 141304358985975) (leaf 16084238292916330507))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(incC true 27 55 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127, 103, 87, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 40] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 3, 51, 83] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x26e45588aad04c205f434a8b82978f2ec45198a3114562f1c5188a2b17760a1457f8b03178a179a5e3c97516022c1c14285e70d5e02a25e2cbb70d5e09145e1c957178315844ca4bbf917a0f625deca07044d2eee5d8834101521ce435785610bce26545848245176d2ee62d2856508322a2401a839504ea0b7c0958b41099a07ca5dbc92d176e27b44f78897094e01bc22b4bb796f62104075877300de225c4f984a697272df44dc826102fa1a545c44bb5975a2ec45da84f112ae158440380a917162654122806f1726129c5128b0305092e4e31b84f112ae1584054880717252ed65d88bad100e13c40548a29145e2ece1428aff0bcd2eb631b8bb184061f74122892d175e2ec44f789f317592ec65d882b10e221f7418b824512ea01bc56b84a6976303ac22b884116f627b444b8ad115a6129c4ba860b062e1c425d7c9f113ea2eb64d78b7b112e2eae3b988409753294c4be4ba785a20e5420c4ba5899a1dea5d0cb7d13722e045d0842d05a20d44130817d172e1a540958b8904ea153416f4ba3881e0d0407e87251366161c064890901c620aa5cec40f16162c145ce4ba18ca2140c5cf803504ea04ac2b28b9708320d441ca842d05be2dac1874b9f90921694461877b17292e764e480330b9a2e6e2f38a2505092e661ec84a6972f059422f8611099a2e561ce8b3b03e52e4e2f38b8b16122654253824500dd2e46123805a971b249c5c64b8f8c0a2e3639083ec97172e2c5128a2d050a2c044ba4b8b8bce2bfc5838285144e25d25c4cb6316ce2e1e2038aa90e652e165558aaf1707101c5b08732970325245bfc8db16fb26e41954b7b8d1215fa5bcc69b0a252dde198851296eb0ffc2894b73806e144a5b8c9850a252dbe331851296db08b42894b6b8a26246c0d64b698a260a5c0d64b678a26110c0d64b658a26209c0d64b638a2606cc0d64b618a260da40d64b5f8a2610543ae4b5d8a2602b43ae4b5b8a26256c3ae4b598a2618ec3ae4b578aea17ca5aac2150be52d4e37885f296a321e43ae4b4f83ee1d725a6c98d0eb92d2e334875c96931f543ae4b478d961d725a2c75d103210fa5a1c75d050e10fa5a0c75d0ea610fa59fc75d12f210fa59ec75d0cb610fa59dc75d0f8e10fa59cc51303a2034a59bc51306f2034a59ac5130036034a599c51313a2034a598c75d0eca0d8a597c75d08960d8a596c75d01be0d8a595c75d10520d8a594c93f0be52c9e24785f2964b221c2f94b238ad217ca590c3970be52c7e2f984b305252c762f988a705252c6e1f080d2963301d40694b179266034a58ac60f01a52c4e36080d2962310ac0694b0f81a625ac4104b0d81a60bec4104b0b81a6127c4104b0981a6224c4104b0781a615dc4104b0581a6085c4104b0381a60ed44104b0181a601544104aff81a626a44104afd81a61da41b14afb81a611341b14af981a603841b14af781a620bc1b14af5867e17ca579c36309de034a578c363030e034a577c36311da034a576c3630b96034a575c0e906c52ba641f836295cf14ac1b14ae583a60d8a571c37b06c52b8600e836295bf274c1b14add8d7a0d8a56dc363111a000256cc363041e000256bc363075e000256ac363009e0002569c3630d020002568c363063e0002567c47903592b3608881ac959721c40d64ac983e206b2563c39b03592b164c581ac9587199c0d64ac1861a06b255fc29d03592af63b181ac957711240d64ab9835a27942894ab7835a1b4c2894ab586b606b2559c1ad121a144a558c1ad0516144a557c1ad086e144a556c1ad12fe144a555c1ad060a144a554c1ad0f9a144a553c1ad0fbe10fa552c1ad099210fa551c1ad02c610fa550c1ad118210fa54fc3e905252a7603f8292953724f41494a998c3a0a4a54bc2c105252a563c282929527179421f4a91850610fa547c43f094a1d72546c43f0afa1d72545c21d087d2a2621f82570eb92a1e0d6812d10412a160d6888910412a0e0d6856b10412a060d68209104129fe4e3829294fb05a41494a7b918a0a4a53cc5ab052529de128829294eb1c641494a7387ce0a4a538c939052529be30c829294db0af41494a6b8efa0a4a534c293123a17ca533c5f70525299614982990be5298e14984450be5298614980d90be5297e14985190be5297614981b50be5296e149836b0be5296614989e30be5295e14986d10be52956149850b0be5294e14980cb0be529462088292949f13fc4104a4d832e2082525c8ff104129263a78820948f109c4104a45817a2082521c64b104129064d28820947f0c844104a3d90421c740694a3b904201f40694a39904224ec0694a378c36208251ac8210f06034a519c82101e6034a518c8210a72034a517c8210712034a516c821004a034a515c821137a034a514c821066e034a513c8210ff6034a512c82109ce034a511c82109420002510c8210276000250fc821112a000250ec8210af6000250dc1550525286645a8292942f165c1494a1584760a4a509c709052528461e68292941f00044918820941b0004300882094170004153882094130f8c0004a0780f20002502c9370001280e309800094031a5c00049ff865a00024fec7f7000127ee000886506c527e6000854f06c527de00087cf06c527d600088a506c527ce000858d06c527c600083c506c527be000806506c527b6000891706c5) (ReplayFast.packedGroup 6 0x16cc46787bf08c6053c40986a5007234f613383ad00d134ee5e58d39902600e269bc26700d134d61ca8b7f012d34ce2d988cf08c6053c3528d2f04ce0a840344d3189fa1a0a697c989171e1992696c7550f9134ae4ab84f108da235c694c05f10560504693c76b1a4b14242194d23944a2c2c2f3882b192e1dac236850911ae3486219814100bd347e5b28407174f21dc5be8ba70ac9335666a825a9a3b2bf45988b3716ba06da68dc0ef120934665128b0b0bce20ac64b80e308da345e4848d158e4a03242c389b29a271dec2814d11825621da687ca251616179c67d882a99e301ac4d38cf10e0934362b288769a172cfc151819d0ab61c1c66f4ce99a06148c4154d09951e2e042e98a890f7e241468487bf120a07645478b810ba62a241258ce910ed342643b81f319d22cec38b80ef073933a62b286e1173e1d0c28186b312da11c41878b6516d233a2683ca7f1472223c3808d05842224c45334d038bd234064bd822519ff1a341f78bac99fb26bc44b4cfb992e11b439289b30b0e032448480e30e0e07e42ad8595089e1dac1ac85090eaa10cc3e481410786017c0ba85b5128e0b2c01986af081e255c0938561171622f45cc8975132a091466382a299f3053c03488cf081233de429880099eb13f40d74cf39976269a678c79905f133be1df876699db322c5f3818111ca01a43d080970d922a5460d881499d730ac0d44ce9880e1ccc64c85b899cf20ac0e0876b1035337e66f89ed112e115c5da846d0e4a26cc2c380c91212038c4154ce5956e0f22671c84514be0ada56ec51115ba0a3a670ca7f17be258c1084cdf96f621040758bb508da1c944d9858701922424071882a99bb32b44ba4cdb8e4a20ac4d980e30b0e24240644cd995a2129a66bc5610e720a1266ac9b30b0e03244848cd381c620aa65accb513d5334664082a1111630a40a54cc586ca33140d04ccf985a3174176864106aa01a45918c43004e17ec147806b0dae1e643824ccd8142332e1c1835e975f312440e4b9993ee2e645d74cc9982a0acc3c083be97170d0433883a70ac2255c39c86af1715331e56a8ad9176d331647e81c69987048c3c94cc186ba27aa65fc38307e132f627e852099770be465cc79903dd32de0f787990a1d32d61ae801497772b6c56c897513ee28b45d784a717760f645c588bd0d5e32c43384cb3807a1c1c1cf82a315aa2b645db819d048a2f4423687251366161c064890901c620aa5e1ca25144e179c4ba86af178532c64ab8560995f2ec4278846d033932b64ca8244975b067442c8189175932ae59f8b43073a07cc46180ee9953101c16f8b7d194f0b441ca4ca599321cca651c2a3174b2cfc5a18ba49943098416883950832159443b4c9f88e232762dc8406993707e404e880110a61c7c4d5896d0a0616945e4845f06a210b41db85b308c61a9439a8119054532664dc869496fb2df40be4b7f96fe023a64bc80717592ec60548bb0992b1a244694c938112250a648c625058d323e3c68466991b150c0f34c8b871e00ba644c9c50d55321e2768184990b23ac2e44c8384d21cda640c40d014931fe4aa863298fb0b943d54c7b890a047a63cc3a1007d31de4c8866c98eb0c443ec4c738982055a638c8b70b3131be11f870c98db0f4c0364c6b81ce20e2634c527039d319e1ba801698cb273435b4c638696202a630c8f90bb1317e13c874898bb108405b4b8d89e62e3262dc18d171931664798b8c98af173c5c64c5584e22e32629c73f171931465c683eb0be5313e5c680850be52ca65948b8c989b14fc5c64c4b83c62e32624c38b1719311e0158b8c988b27045c64c438d4e2e32620c33d171930fe4028b8c987b13ac5c64c3b85522e325c7cb8d0eda2e3a61ccb8d106a2e3a61bcb8d0a4a2e3a61acb8d039a2e3a619cb8d0d6a2e3a618cb8d06922e3a617cb8d09f22e3a616cb8d0e5a17ca615cb8d07ee17ca614c5fd1719309e1528b8c984b1a2424c836298471b745c74c2187522e3a60fc043171d30764cc8b8e983719d45c74c1986362e3a60bcb8f00620a4a53fca7f171d30565c786ad0525304e31a8b8e98231eb45c74c0f890e2e3a606c121171d302e43f8b8e981307fc5c74c0787462e3a602cb8d0d722e3a601cb8d069a2e3a600c80d171d2ffe5c784fb17192ff65c7819317192fee5c788fb17192fe65c785db17192fde5c7874b17192fd65c68423171d2fce5c780b917192fc65c7896517192fbe5c7864517192fb65c7849517192fae5c789a117192fa65c7826d05252f9e5c7873b052529465288b8e97cb2e3c1408b8c97c710bc5c74be181862e3a5efc96f171d2f763e08b8e97b7255431980cc97b318c4274853b0e3e0954429814f1002222c5ebc40900d12e8e5d1812697ab1e8c1514bbf86ba13525c0cb8116fa26e401a854d05a20b7c130817d0d2a2e125c8c781171e29fc53d8b9097770d0456d8ad915aa2eec39c89750ac227dc5d78671177e129a5e8cbad176213c44038957015215844ca8b8a97a721dc328850317922d145a18b3f0aca10645e98b7d13722e045a28b4304c205f45e28695061e2e1421682df06a2153422f827502562f425e9c2d1006a0e5413a82df02562a245d2c39d174a07ca5e8c4cd03e52f264248b4317912f3e1348737165a2cc44264bcd849607ca5e5c8491793230c0f94bc596fa)) (q (ReplayFast.packedGroup 6 0x31745f389ef13da294c4be84350eae0a242f582d312960fec1318571139e0d4c306880312a61ac42f686550a360844670840b190e175c4808dc915122a845538aaf172e30041a88c031a722e7c6bb819d061e10b41db85b3119e118c0a786a504ce01a46518d1105422a245cb835114562e7c6bb830f085a0edc2d984630d4a1cd46a486c3007204642ca889f1b8e13343bd839d16aa2eb4544839d171a33c401383551a4e096a6e3cbad144a07cc415876b0a1210cc25589b30e4a096c2368355176a325c0c084570bce269c44b87bd0fe60b6c25e82f50ee211526e4ca2b13e22f6c55a8dc91456347c1878a8b1a1a2e044f68dc69b9337240ce809d1002214c38f89ab1a92140c42488c30e2e169422f86c300722a2c0f98dc517022d0416f85a508be0d44060821902e60b0c014809d1002214c51589ed1b820c3c64d842d0b2a0edc2d988cf08c6053c352826700d2227c6e1840716fa0b441ca87431abe1e826cdcd9b1a0a138c6d18d7513fe078451c89fd14fe2f9c29e8a670b1e098c24d8211190e33843208c5d1b92169422f835113fe078451c89fd14fe2f9c29e8a670b1e098c24d8211190e33845158d9b013a2004429871f135634146d184e305da190462e8dcd1b960c3c4b68c9b085a140c3618595076e2f2c01c85b3119e2d04231814f10ee0b7c35286e104ce257c03489cb113e11c46e18c9c9b9b1c5c424819d0a0635226e5cb6516d6101c16f88770b721b846bcc4711b03272c4af4d279a4e26ca69cc09d1002214c38f89ab1456140c69c896d061e36046bc4d47876e351a6e4c2a3179234e26e3cd5f0f41371637088769a9328ac512865112da0edc18785b31616118c2f3882b0d4a325c39a846d02321c942ca89b30ed6349669284aa9abf014c22d8d5f191631d46a481f49b872eb41508c5b10561dac2848433095626cc12d83550302269c17c896703de33426e0c95f13962a342e287a302a628945858b0d161e2d942f3882b080e325c2ff8b7d08da0d6416886290e4a1d541ca89b306021d0c255805f086616d446b850905960d543b58bc3185616541228119176e239c3f9806919da312416d889f1b7f244c6d580509a4f12ac693882a9b7b20042044dbb86a21b0c2168039076e0834467814e9b73356c6db4d0594fe28e46824db79b6e2f641cf4db785462b5466f870717b200f26dacb97173e34f46bb830e9b67135c3c44d3f9a7e0272682c58b096234126d8c7331b5f1fd43974dad95422a940024dab817e36a609f83649a9718c4274853b01061a1417e8503102625b401c89ab0e3e095442980f7029e200411a8d2f0812352a6d3cc7f1a39335666a8bac9b4b0d743264d77955e2d945b484070e6635dc43b4da38f7e24145448b95155e367c281896d061e2d945b484070e6621dc3fa86e11b431cbc4af886310112e560ec8717049603bc5ca4d9f970a11c4359841915122e7c2b28876970b138c1fc85b90fea2e126cecb31165a2cac04e880110a61c7c4d587bf0a06204c3288039076e16cc46784630f12053c35282351a5e099c6a5c1ef00d2259c4da8d4a9b3729fc51c8a9f0bae366653382110b1e1c5424d4d9788e22e0e1fc85b90fea2e0a6caccbf073133c66168cf09b2731e43774d9194fe28e42b883c71a0935d665082df16c635d443b4d8f99420b7c43b8b631aeb15946ba84069b1b1d0c3d04d8b84ce1a9423184d7041a053a6c4c2cb0d5d361e0a7806909ae099c23186a49a3f2dac68f82de9b0b1b0c3284d8389ae118a6c0c09d1002214c5868b0f166e2d945b484070e6621dc64c85b908e21acc20c8565173e140c32883b7119e34cc0a7839903de0bd44b387b902e230a40408ae9184935fe3cc86fa9afb1a9469b4d7b84f625a26bccb3716ca2da46b984070e6621dc5cf8d77993215946bac5b9083211c43594d49990635226b2c09d1002214c38f89ab12da0d44361842d00720edc2d988cf08c6053c35282671ac935ce04e880110a61c7c4d587bf0a06204c3288039076e16cc4678d3308c6053c0f786a512ce099c17c8d6580d20a846b24d718dc21c5a6b7c4190ac9343e5868b0f1a1e0672669ccd3121135b6628886a975f30ac5d74d5f98f6014c6af80ec9a1b2e042e98d0c9ad70e0c15f4d69859605046b3c05f0b69359644f82129ac705046b0c05f11ad357e56288f09abb320c0854d5b92da26aa6accb31165a2cac56d8ad90c6213a429d80830d0a28ac2818d391a1e0c3c17e896d102626ac01c871f04aa214c0a788011a5e10240f7806912ce227c6a54d398a0619441db85b308c61a945988b2d165602746998267100207bc034885312ce1c7c17c89ab04261efc44f8d389aaf320c0f64d5593ae354e15c8d5182ca34466888275170300d45c08b9305a1353e60385809a9329646a4845f0b4a21dc5dc856505a22dfc2e98b7d0f42101c22d80ed18a22d5c6a6c8751926025c629886b08e6259c2878c4d019d352e17c82129a93027440088530e3e26ac4b683510d8610b401c83b70b66118c352826700d2227c02887bd05f20bd44b380db03de3474699c09d100234cc4294d478b6604642318d458d4a1cd2694cd290b6934f604e880110a61c7c4d5896d06a21b0c2168039076e16cc4678463029e1a9469e4d438d4a0edc6a0c5b308c534fe400850310a6194438f83b71356) (ReplayFast.packedGroup 6 0x34f269fcd111b3628ac3208c790bae258c69f8d09151236d2684cd9b18f2258c2eb8d551aa619045158c9d061e09fc10c809d1002214c6848641041a053c26b84630d4a099c3db80689a1300e4010842d076e16cc4678463029e1a94133888b00d134de35284971a6d2b1664486a9158a079264ec09d1002214c68f85a508be0d440608219193a00e43618651076e16cc4678463029e1a94133888b00d1371e3b3817f077d32766c587b700d1366e4ff81e1147227f453f8d9b0e8e08442c5809d1002214c38f89ab145631e454e8a9f1b4627fc51c89fd14fe08442b882d30f862a2a63cc9ff03c228e44fe8a7f0422126c13180450b1e15c41698891086a28ac42a853d14022f9c4f78a670996294c4be8c790f4a1bba6cdcd111b361e9404e880110a61c7c4d58a7f147228ac0f088550a7a1ed432089ff13fa31745f38c9d1b8e2a245508aa7155e368c6848b970b160c1c40f8d0506a208446708c0114b211d46438c031a722e7c6bb830f12da10b436183b7007216cc3c48cf30469371e0f0853d13fe27f45f38dc714b22a746c882d30f862a2a6e3cd531a22366c3d2809d1002214c38f89ab14fe28e451581e110aa14f432089ff13fa31745f38dcf1b8e347c187896d1b1e138c2c58d05042211d46438ba11942363c271881f1a1a37645a0887705be159420c839505a22dfc5be840718a22d5c3d0845b01da322c6a64dd99a2202744008a2b1a3e0c3c6c784e3103e34343208c5d03e6133422f8351085a0edc2d9878919e608d2650c03900421b0c216845f076e13342d988cf03e6118c3c4814f0d4a08d443b8267177201a416882a109b621cc5be8213080e0be462d896703de33425d0ca2b1a3e0c3c686809d100227c423a8ba11aa6354404e880110a61c7c4d5896d1a1a0084361842d0c220edc1ce85b3119e2cf45aa84630f12053c16f86a5046a019c5c68ca104ce138c03487a1103e136c22d8c8b19e12e8601c8a8b10ee1f0c4b98ba105a6098c1db860d121e16cc5ed87891bb208d26e3c5a508be0d446cd87a5013a2004429871f135629fc51581e110aa14f4176864118be27fc4fe8c5d17ce371c6ee8a2b013a200442985a508be371c1a8871f1356317c23a8dc31aca28ac04e880110a6169422f8dc706a2030410c871f13561efc59b8b691abe140c6ce88131b9235cc32882a300720edc0ce85b31b821e246514d65861e25b421685030d860edc5e48bcb007216cc5a084630f121a9411a82670fda01a44398d650f7a0be417a89670f720fc406d82bf03de34cc57e8c7f036e320c1d2879310ba2bcc5a68c25131e0e126e1ca2b013a2004429871f1356370c515809d1002214c2d2845f1b8e2da45ca8dcb19321ccc55c809d1002214c38f89ab14562e7c281865112da0edc18785b3166e37242318789194635ca6e1c30f12da2e7c2814ddd9a0e36446828a6712960b4c271822f125e1f0c004826107f62ad416889d915163774515809d1002214c2d2845f1b8e0d4406082190e3e26ac3df890503b201dc5b28b6b1abe372c20382df10ee3674409824b0b72011c151803903e6067423882eb13960d1c05887971b853776187896d085a140c1db8849179616cc46787171682118c3c4814f10ee0b7c35282350dc20e54133895f0e8601a44e5887308e235942dc82f9080e259c6288b5718b611cc43587a11926373264eca7f147228ac4ff8a0113fa27bc54f85d7193a08426edc87300a133ce04e880110a6233c0a785b308c61a94133806905421fb43d08dd908b631fc6458cf31a65376604e880110a6233c0a785b308c61a94133806905421fb43d0845b01da322c64989a70f7a0be432682f512ce109406d81ef044634cc02e83a51a39375e16f8877072a35ba6eac96703de34ca6e9cda71a65374662c8c51185a116c0768c8b192601ac435823706ba0b5a6e7ca39145628044fe89ef19c2258c64ec57109360b4c1318891008a364c2654dcd876603b26afcb6b05be2d942038b7d05a20e5443b8b371456027440088530b4a117c6e38351018208644248bc917961c5c0ce82a31b961b84271895f0e8606ac4e586291b8600e43618651076e16cc4678d3308c61e240a781ef0d4a08d44b3826705f201a415084db10e6084a6e1c82b16162c3c5868a8d1b821a9439a8267023201a42ca889f1a461dac1aa8509185633b4219814100be16d41658bc3048a2edc16d87f300a231246cac42919ea244a6e0cb39166e2cd40b982c30052118c31084d7046a053c3f68dc10b2a04644738069054221cc6978d950f2537064158b0b16d22d9459c8b35161e2c34691876b06aa142461584330282017c2da82cb178609145db80930fe61e4c62483f105ea0d7c1e0812f1226017447a88e5192615b25cac09d1002214c38f89ab0f7e2e544824dc786a21c7c4d58b33061e25b421686c3076e00e44678529029d328e352823504ce21cc0344dc996722cdc59a809d1002214c38f89ab0f7e140c409865100720edc2d98d330f120e6411a82f50fda0fc40eb801f0201366e04e880110a61c7c4d58a2b03c214f44ff89fd17ce366c52c8a9f153a364468282d31b461f0c5454d9b93b6027440088530e3e26ac51581e10a7a27fc4fe8be71b3634444ed809d1002214c38f89ab14fe28e45158a2503c2215429e87b505da190462f89ff13fa))) (q (q (ReplayFast.packedGroup 6 0xbf448284db054234ac1aa8c2b147231846c78c8919560a8c2ad870719be044c109864d12d202fc614842504f623f443087e706ca02045738b15103a2c8c1a24d8f9b1e14a401c4d399aca31e44b18d3918f206746888c5d0c821ed46cd8d65190e258c5448b97154e2a945508a8f1456343c1878a7f13fe2f9c6748d270796276c65987a50c6213a429d80830d0a0bf45d28d1112c6321c54487b505da190462e8d4b1056342c1ce877b099a07cc5a182a30ab61c1c66f8ad115a62e825d2c0390d86204c4b68d9f13560c1c38f8c0110a603dc6018801046a102403482a109b62e94151855b0e0e337c569811304261ef417c896918520bd44b3827b01b607bc3f38dbe9a73053c0ce8d111456366c687830f15122e5c1a8842d076e233c4298801154e2a8453f87b505da19044ff8c5d17ce33a46938d2b0796276c1aa8cb30f4a30ac318840909d201a429d80f704aa08d44d584db12da368c28186c3060e2e9401c8c010546300c2ad870719be34e408984cd1b9207ca5c1c4e3170533ce54f85d718f134f62b288769b6336c44314cab951232aa5d2cd1115122e926a5cce9079632cc5158d0f061e35646a54d0b944a342c5688ad319f6220c2f34d8f951228ac687830f173e363c28189db12da1e944d5819d19d234f41e5814f19e632ca69eca2b1a1e0c3c6748d3d079600e46ec8cb29acb078429e89ff13fa2f9c6b28a59153a364416987c3151535960ce8d531a2235945468c7912c6321c5158d9b1a1e0c3c3da82ed0c82317c62e8ce91a4e0f2c4ed8cb30f4a18c4274853b193a35cc67483cb1966366c69389db0f4a31e4687864118be31746618d9b190e343c0fc85950f6a0bb462e89f11a9a0a8c2ad8ca09987053c66182a30ab61c1c66f8ad315a228944158cfb1106179a6b9c039004210b41db8d731a1e07e42ca8a2513e227b46a682a30ab61c1c66f8cd515a22b4c1aa8c49185237046ee882b03de33ec4b385e702e212f40404dc1985231245698ad1144a0b7c6e082d116fa101c62d882b19f6179c25e8081119a05c417a89670ee2036c4ef81ef168e0c2c3f98c7f1b8606da6e0c3950832159443b4d73829e095446789ab10a603dc4b68801046a1b0c204845f00d2133426d81f3168621cc151855b0e0e337c66a8355185631246e44bbb92be272c16f4d2b83f2165422783590eaa1f241e184d919aa34ac16587070ac2156c1518cc7195a2eea6dfcd2f0102263c0db4d959b2a269a6e3cdc7012d32765158d9b1a1e0c3c67483cb196618c4274853b01061a1417e8d2713b61e9463c8963190e0bb43208c5d0b4a327422f82a30ab61c1c66f8cd506aa30ac6248dbf1b3631743208c79190e258c67483cb19663274151855b0e0e337c5698ad1174136fe01c88130d862f2c4b687f313561c7c42980f7100208d4204809300d2136c0c08dbe9b93060402887f31b29367600184890da9359663c8963190e366c3da82ed0c8231746b2819d1942156c1518ad915b62e826b2c039033a34445158d0f061e317c6748d270796276c65987a50c6213a429d8d65029e09544d5896d172e1b0a6a5cd4b1abf0a8c5c9c55b0e0d34f667483cb196628ac687830f193a0a8c2ad87071a7a352a6b2cce9079632cc5158d0f061e07e42ca8a2513e227b46ec8d4d0546156c3838cdf19aa2b445698355185631246148d6505a22df45c9840718a2316c4158cfb0bce12f404088cd02e20bd44b38771083a036c4ef892503de30ec0a5830b17d6019c63f80b3168e06dc2708dc29acb30a45698ad1144a20ac67d85e7097a02040b8896703de377416f83950832159443b4dc3880611526eecb5916ba0c2a6a6ca3915b22b6c5958b31198e25d46978245073207bc4ca82f512ce15843a881711a560d546148c4901022c545884dd98c6213a429d80830d0a0bf440985a51792117c3bd82a30d860e742ad896d16aa019c5c687071356335438f835510a603dc4008235081201a426d802719e1330e31884e9144a2b6456d8b2b165a2cbc5e983b7119e214c07b8801046a10243f6806904261ef441582f519f60fc466185e69a4f07e42ca8d3f0e0e156c1518cc7048a2f442368d270e4932863838cdf15a22b4c512882b19f6220c2f34ba1944a20ac4418cfb0bcd33ce31882550a7613a269cc45f06a210b41db88cf10a620046748cdf19aa0f2c1aa8cb318563124318840909d201a429d80f7113e095411a89ab022625b4281877b073a2d542fd8027042633c44b480bf171e09ec47e87e706ca020457389129b6b31445ab8c5b10d6334416b8d0986ba155268ec489000532de65b8cd09a97140c4b689ab0e3e214c4008ce919be33541e58355196618c42048c49185213a403480f7113e0a8411a81131a96084c63f87bd12d20bd413d80db0fce34744c780809a7b169451c877b033a0e7466f8067171a2b445698c2902960e6417a875111062c426c7ccff1136032448481c9079632cc69f87070ab60a8c0ce8c9d9792356269fccff1136032448480e31055366e53f8a3903c227fc50089fd1b36321469f8c810e8e08442b8813305a60fec3e182950a2e279c5528c23151534fe6cd8c85013a2004429871f135628ac0f088550a7a19044ff89fd17ce34fc52c8a9f1262341c6c88d0512960b4c2718da308ca002455a8ac5193a363c18785a508be) (ReplayFast.packedGroup 6 0x138a6d1caab1b453716687809d1002214c38f89ab0f7e204c01c8cf31945358e2198d6306a936e61c180a09aef2da46bb4c9d8b16285c51c8ce09aef35dc5548aab0e660b7c64c8d1f872a09841684d779aee347a693cbdf1472285c53f8211190e027440088530e3e26ac3df8a2b0a06204c328896d00720edc18782ef0b66233c59b814f08c61a9413380691b33222c6994d0f98ce343a6c0c84911861c5c0f98b4110ee0b7c6c086e09b9b1e8454c8dcc9a1f28ac687830f19e6190462e8c61142e2f7c53f8a391b3200f42ad8631054613a45a1853b033a020c693868513b60bf453789051a16328c5e68d4d10ee11c43708b85171210643a18565179232746dc819c993b0844447894b135a23440bc87a09b3333cc6308a1717be29fc51c87071a7e276c5378d0b1b32212438b8c9d1556175c5c48211111e252c4d688d102f21e843a18dc4993b366453f87071a7e276c5378bdf142e33cc6a5819d19d2327466a8c711a9e0bb4695835519be342c51c8a2b13da367c41580e31a0207040bd8cfb03aa08442b882d30c4e14d40048ab501f633bc561885b066533ee383819d19be0bb4695835514fe34fc4ed8a6f17be285c6798d4b19d2327466a8c711a9e342c6cc8d9f1056038c68081c102f628ac63089ed11a21a1c16986270a6a002455a80fb19de2b0c42d8332994330844f34d99833a33a41e58cb31456343c187863109d214ec041868505fa204c67987071a7e276c5378ca3007236646508a25105633ec6e04ca398c2285c51c88d919c2370e468888f0b2226b26e0c8830bcd33560ce8ce9193a1d9c6cc8ca1144a20ac67d85630bcd352e6308a7f147212a417f894b04c6223c1dc8d4a9b73321c3a38db8979b2f340ec4db999d20f2c6598a2b1a1e0c3c2818db91ab136665688ad91b3132865698adb1b33357c66f4ba988e20fe42dc87f5170d353643b8b451686076435984190aca3532683cc61142e2f7c53f8a3917ce27bc6838ba9086a0b4c34385711a95341e6308a7f1472341c4a589ad11a207542988d989a9b32ac16f89cb03e6257c661c6e1049535ce38f80f6993b07e4459823919be156c56a82a29a9f353c3b34dc9973e140a6dfc2d300122ad25d0c8490a05353e1c88d4e9a17318453f8a390dfe162c6a5c8d103aa08425d2c58b0421363e5c484190aca21da6eccc8106cd33c62fd8cf09a7b2a245cb83510ca210b4281830f1aee2e7a69ccc8113cd371e2718b890f7e24140ec80770e86371c5b28b6b080e0b7c43b85b9008e11c46764dc7861e25b42818ccb9092371438b4ced939602c25bfca8b156a19542c481b8999f13f40de4dcf897e1d9a6ddcbc90a0534162d2845f0d86204c3288bc91a8f351c1514c8f991e1caa6c8c5b30f1208d26b7cd6f10ed2966415876b0a11374604b840716fa18a25ebc39300b933c662a86a319e136de16d80509af32da45b5873305be21dc3fa86e107f235e2688c4710e661fd41fc4b8989c6098416886b3072a11c416f83f90b721fd45c44dd788be35442d2839d167a375a63ccd750b4a117c1a88651085a140c18788491b961c5a679cbdf03c228e450b8a7f19e61d1c108857105a61f0c63c8a9d140204cc1fd8295151636b66408dac9a07148c6814d018346340267fc89b19fd354e6a9802097032e042e94bad84b62eb25cbcd11172d35566aa827e9aa335443084d9b9a2213326b2c64d06ba088a679ccf31aca366c0f0864113fa36dc5eb819c9b6f06746b28c851456366c687830f03c2215429e864113fe27f45f38ce9079632cc6db89ab12da374452c89311a0e3644682894b05a6138c23280091aea2ad42d28ac508be36ea6e8cd511a22354c5158d9b1a1e0c3c3208d6519d20f2c6db89ab12da32cc31884e905da34ac1aa8c491856349c4ed87a51ba2053c53f8a2503c2215429e8c5f13fe27f462e8be713da373c6dd845f0c2216942668d0d1aea138c0d58d050aa6333c54681f3168621dc1518bb90ab62dfc3838cdf15a22b4c3f9882b19f6179c25e85b10072008421683b7119e214c07b8801046a10240498ced08aa244c6658770999f354c6ba84e313063264320839d167a2cfc5aa887705be0a8c2b2855b083208e41ca82d116fe2df42038b6118b21ccc2d88039004210b41db88cf10a620042048069199e191c6e34bd79a222a245cb8a2b1a1e0c3c51c8ce9079632cc6db89ab12da368c6dd858b19c136ee3618dbb0072214c3db880117ad37460ce8d65190a28ac6cd8d0f061e078442a853d0c8227fc4fe8be719d20f2c6db89ab12da374452c89311a0e3644682894b05a6138c23280091aea2ad45628d389ba335446cd8131041a349c4ed87a503c2215429e89ff140227f45f38c791b9e321c69c8d0d1aea138c0d58d0508ea00e4361845f0c223744546887717722dfc04b8c1b102a21d43d04dd19aea138c40f8d0d073a2cf45aa806710ee0b7c2b28419072a0b445be84071ba21e8269cc5a508be1b0c10680389acb33cc5158d9b1a1e0c3c53f8a3903c214f43da82ed0c8227fc4fe8c5d17ce35945448aa1154e34e452c89311a0a08446d18b85026626ac23883fb0e3e1acc1bb8853083230044008c031a7a06746748d270796276c65987a50c62102427480690a7603dc11a8255029e37645158d0f061e33a41e58cb30c6213a429d80830d0a)) (q (ReplayFast.packedGroup 6 0x2e2e5878b0d16162c141a08b8b178622f41428b990e722f044ba4c9980c22fdc3f74b7d96d22d941308b7d19322e1a68bc0e31a2d350e5d884f108da0672686c7db175d30d621d8c351221368e6388c151086303c2c04d7f9afe07ba6c7cc671b1d3466459876699a314a46684d0b84c218a2651c1810fe6244a674cb2b165a084a64ec2f513be2d1a64dc175128d363e6c78d0f0c82326c03482670d4a118c2d983b7193a35dc5e982a314560c3c6aa821902e60b0c01488e7023233a46514d8f993a343c5158bdf142e027440088530e3e26ac6c78cf31a1532766878641193601a413386a508c616cc1db8ce9193a212438b819d013a2004429871f135633cc50b8bdf145616945e4845f05460d44060842d04320c3c0b98d191b460b0c01488e7023222cc3b38a791a15326e64e8c9b1aee2f2415185a508be0d44060821902e60b0c01485c50f4606745128b0b0bce325c2368725136620ac6748d0d14de29e43b384bf0ed6142421984ab13b534365158d0f013a2004429871f1356327464d88490e2e2f7c50b8da319e6342a64dcc9b1a1a350c53e87a09a872f7c50b8a2b1a1e027440088530e3e26ac64d8d8f19e6342a5eac30f1aaa08640b982c30052171443d8bd50e6a2f4c6a14ba796c22d9c2038ba705bd326e515830f1936332c6438c9d173e36042388d0f013a20044298a2b061e169422f8351085a0edc467871f1356326c6748cf318c2285c5ef85d70e8e07540a78ca31a0e342c46884e31b8e2e0c37a85b911ba101c1248db519263732665cc9d19962e7c5ef8a39142e29fc108858b17121d0c447894b135a33a46798c6119c223445378a7913b61d9c4598d3e9a4b27bc6c94ce182f21e82682c3b91a471c5417f4ca394de29e43b388b31a7e276a5cfca89173d33a664e88490e2e0674687809d1002214c38f89ab0f7e0bb45158ce906aa328c6bb8da31a46162c2ca8d0519c223d401c4ca39a1e027440088530e3e26ac5158ca31a1a363c5ef8a1719e6342c53e87a09947328c6878a2b061e169422f809d1002214c38f89ab12da1b0c47a803899c328e450b8ce0994728ac18782ed19d20d545d689b31a1e027440088530e3e26ac6798ca3142e28e42c58ce09947363c64d8595194629bc415876b1a4a276a6a4c433095537162368c970bcd33a664e88490e2e0674687809d1002214c38f89ab19e60bb43208c5d142e2f7c53f8a39145628946748b0b161a2c3c5998b371aee179c41585a51792325c22f82a308da0d4439280c1136608640b982c30052368c2c58dc50422352404e8d770b4a117c1a880c1043235e403482670d4a118c2d983b70ca21b0c01c87471b1535266a4806911ce04642ca876b0a1210cc2558d0b14de276a674cd0f013a2004429871f135633cc50b8bdf145633a46a68d0d1b1e342c53e87a09a93169422f8bc9164630ac6a4828f06be1b5c1b282f512ce23f43dc81ef017e30945e58747113e34cc01c8d85076d2f2e6db8bca9af320044298d770b4a117c44587b700721b0c32883b7119e1d1c0a74da389c6368c6bc8aa91b95371650b8a390b1633826c7cda31b1d2ee601385fb134d376e0c08dda972f2a245cb4dd79772375a6a6c09d1002214c38f89ab14560c3c4b685a508be1b0c47a80389a9306045e54ce9993a33a45158d0f013a2004429871f1356368c5c488490e2e352453e88770dc21d0c3d04d4999e6328a693c589052933a650b8a390b16338264ecd0f013a2004429871f135628ac281896d061e35dc64e8ce90a0619441db85b308c61a9439a8d0f013a0674515880110a61c7c4d5896d061e34645b48b6516161efc482864118c228e464483450a96259c0f78d270ae2223c2c582d31296138c6d180090952352455487330fea0fe42388d4d05460464459876714f23712674c6411a1e140c32883b70b66118c352826700d21cd404e8a2b1002214c38f89ab12da0c3c59987bf1026067467483cb1966241462e8a1717be29fc51c80390f6e33bc5548aab174a04641518b431ab22f325d2ca2b1a1e027440088530e3e26ac281896d061e2dac6778aab05be2da455487330f7e06746bb8c9d120a076403b8877008e34646798c61142e2f7c53f8a3911661d9c53c8ba50fea0fe423889cb01621e842eb81791b860842677cd0f0a0619441db85b308c61a9404e880110a61c7c4d587bf033a28ac4b6830f0e6a35dc64e887b10562c34585890519e6285c5ef8cef02320a8c5a18cc719562f341228dcb1786138c16585b500be050421985090ed612fc3b38a791a1533be5158d0f013a2004429871f1356140c4b6830f16ca101c3df819d1aee327448281d900ee21dc02382eb1a322dac5b48cf3142e2f7c53f88b30ece29e46838ba51b46371c16f834710c61cbc3fa873301f61e843fc8d4b19dd36de0c08db6974b1d9c53c8d0a9a93343c04e880110a61c7c4d587bf120a33cc53f8a2b080e2ad42dc84711a9a0a8c08c88b30ece29e419a8d0701f633ba6bbc87716d615946bb8418993b23d42818a2b1a1e027440088530e3e26ac4b6830f0f7e204c4828a1717be29fc51c8039193a343c04e880110a61c7c4d58503033a35246e28a6f13b532761518b4319562f3464e8aa9016a2e946bc4d599af2162c10882771ab132765158d0f013a2004429871f135625b41878dcb193a) (q (ReplayFast.packedGroup 6 0x16441188ce49d7b16444478cee9d7716443b04eb98b2219da75bc591026d33664ba8657074e05726e5c9750cae372c66c4b6d8f3222a45b64eb58f32004c5a34eb38f32249461d4eb18f3215445904eaf8f3209f45884ead8f3219246124eab8f32111a754c4011be93a9e3e98ce49d4b22b46724ea3829a3392750c70319c93a7e36c8ce49d3b037455a4e9b8a362ad274cc43115153a5e1838c009d2b08bc5334e93878e299a748c4b114cd3a3e1be8df69d1b228c6fb4e8b8f7633ba744c57119dd3a1e2c58cee9d0b231c51b4e8382da28da740c4d1146d39fe0a38b6c9cfb0c245b64e7b896a2db273cc09b022d39de4168b469ceb0f3c61d4e7390ce2c82738c199162139be2f08b109cdb240c5884e6b855e27e2734c5df1849399e404895e9ccb267438b4e6383b22412730c8010139397e22783589cbb20c42844e5b881e049a72ccdaf020e064272bc75506012eb64d98bac9ca713147294e55917a394e1ec8b7a990331dc2e18c9105f2143c0288b4f122133566448cd49bb731dc6ed4bb998ee2ee2678cc77151a2d546784bd799122f5a650cc811941394664188689c9f32040024e4d9912017263dcc7b0599392e63d87929c93300c0534e47990a169a722cc850499390e642816698db31b408e4e4198da21f271fcc6d0abd38f664884dc9c77320425b4e3999221d6a71bcc810fa138d6640814a9c6732041854e3198ca0202717cc83109938b664181dc9c5731dc1d84e2998ee269a713cc770425389663b80509c4731dc2b949f993f21152710cc91136d387e63682409c3b31b40ac4e1b99161ff270ccc910bdd385e64880ce9c2b319c1a24e13990a1772708cc891385383e64481e49c1b32242a04e0b99120e32704cc810361381e64883269c0b32443484e0399261b92700cc890d5137fe644802c9bfb31dc2d74dfb951a20526fccc6111a137de51d880e9beb2ae43cd4df398f61cf26f8cc2d00d537be63b86ea9bdb317427b4ccb98c206825cecc15173935a65778c5f0fd5325e6388c9699df29fc6774b9f98d62e7a674cc7719d12ebe6358bae9bbb32046ee4b9198e22e42697cc811a5d30d66488c3499cb305c6724c999922326263ccc81104a2ffc28b4d0d964a343269ecd3d18f137066e083bc9717053c4678852973b31c402d82590b01375e6148dd697672e642b08bb3059606725c9cc6d0f4d33ee63684829bcf379c1ac87550f920f0c0ba819d128e2e642b08b0b160a28a4517828519f6179a68bcd170e0e20ac0fc855b0b2a2e4c5ce876b048a049c2848b8b086635a40ce4b9d90562e743b58ccb0f21368e42b8a6d1b4537ae25d88530de61c7a6f4cc2507061ee26e6c6cd13c20e0c3cc88230aa22c845788a530a2933f663d810093e72bc428a4cd98c160ac422b8cd913e627bc67e4cd999b2373264dc7550f920f0c64d4ddf80520b0c5bec173172f08646aacd5501820d445cb82d116fa117c6ef85a49bcf2f242ff882a9a07340c4154de586a210b268bc82b1a2e32ba5e8cbd10cf221da5e8c93517a1378e34280831bc314ec5eac4e90c622eaa5e4c153172b2e545e48d7517a9377e6ba830e972b35dc5e44bd18702178c09c8685010614ec2748631175706745d583cb03922424064858713661c942368bd1048a2e4c4158d03073e0f2a5d5c03d0e0e0e7c5d54cdf99be1c1c2ad8adb05452ed60ce8ad31769337e0ce8ad319bd2eae5e182a2970b1acc5c284709727331c15149fb93f62e4c5d549fb95b20a8a656c19d15a22ed66e6846d17692eae0ce8ad119bd2dee5d58b7a9a7b2aac5598d3c99c32bcc670856095e72bcc65689fb13de2bf2579c9f71b8225d257ec9af176d37066e08afd01a623241b14afd95fa20843ff80d295fb000447183629b83370457e80010b820d8a57ec8210676034a6e0c0d302de0d8a67dc0330e71367e648828c9733331c1228adb15b219c44ca88bd173225d2695cad51b9a2ed4236819c9a9f0acc53c83bf149e33563ba88d90059352e63d85449baf32045988b2b0262315c3e84b9788be2e5c6eb8876995717fc1ac4d7595662ac45568d749b8727c44f7868705a6094c51b4b9b98da22e25d8cbb10509325e60a80fb14da08826a1cd43033a11b464b85e7144a18f41424caf833a2c2c582846d195e325c5cd4bcd8766116a6acca6d182a1fe41d987770442348e69183de9a03038c6804ba599222ffc5fa89b699df28e41084cb3950e2a0454c85070995372e4ca859e9b0b252c3808a66979701641de89af192935362c484ac9b1731b42cd4d798f7e26aa69fc71f10a52e7e52882269a6b34d416f4cf7813a1c7c67b4bc78ca20edc2d984630d4a1cd45b489f9054604640ce859519be1c1c2ad809d1002214c38f89ab12da0c3c5e38b9f105534366358d0c99c328a45178bb301fa1c944d9858701922424071882a9793169422f8351018208640b982c30052171443d87a30e6a0a8c3528bc908c6140c2d98651076d373607584571082225c4f68b7a97072a246bacd7517132e9c6524b85970a2e226e3c7150771341e2ad82389b0326cc3924b9f8ed60b2c665c5091a4334842da4adf98ee269c56f85729b43101c39987f51b412ece1a089570e721abc5d94b87952e0e1c0764ca7965e2cac5ab86070f5d2f165598bc5194e0b7a5e0c1f90b292f0e56a8cdf0339) (ReplayFast.packedGroup 6 0x3b1c63f4e459a72393c21c8e4499f336245d84d879e62371457f8bb0972f2e5c0e186c91b0d2eae5d580110a0e33e25eccbd917553f5e5dd8d709fab34fc5ea81131b793f4e6428e309fa330847d64fcf971636f27e6c6031c153f2e7b880731b0939766588e5d1a423f2457f8d889f933ccc66b4fc795323a427e2cc4b15b93f0e6e28f31144a2ec27e0ce5b13923cac5128f2e9f7f27c44fa8fbd935e3ce26f1cd791bc634fc7308d169f7721d47b14fb993062a7c32184c71d3e2fdc7a84fb78bae33927dacc231ec53ece1c38e9e9753138c5d44fb195123c9468d4faf9b363c8a7d6ce4f194210e463f4fab99a634527d4ce611f3d38be3ce8e2e9f4f35c4733cf8715662ac45568e6717762d8c5b38db09f4b2a045418e0f0db638327d1ca8715022a642654fa1946237145158aff1e622ec27cfc1f91abe16547cecd291f193e6e5cc8eb49f2b3e546544f9394562ec47c98a311e56335c5cc8d451b1216546944f919a4235147c84f9995622ab47cbcd0b1ba23e565b08ca495af2e5452c8d21146228ac6588f8b9f1636226e5cdcb15ae195c338815c95af2b4c56b8bb69f2732ac64d4f918b2a29626e6cb551b993e3e6218f3e9f1b28c45158bb29f173ccc57f8cd69f1328d45198dc1192b087c64a4f8795622ab42718d969f0b3e145198a3114563ccc6c48b09160e2bfc57e8cd719b93e165198a2b19622ec45818b0119ba2bf27c1cb23164e358c6568bb519b22bf26cacc77185636526a7cc711912353a64ac9af00b2325272ac059094e225c4ba83a71ca9394e02c84a7112e195c0208e529f03305463883910b0136de2618c771b6d37ee5f48715001e37ea7bfca530e2a17ac4be4f7d97d216244ec8dfa9ef72fac2c486e70cf935b655b813f129a35b24f9c4890ebe27ca7bcca53018e06944be4f7794a62504485897c9eeb2d7c28e88f701653dce5f5862f009619f27b8ca530c5e10d44be4f6f97d216443638dfa9edb2adc3cc84731ad93dae5af87990e8a02ca7b4c79901aa27ca7b3cbe9037e37ea7b2cbe906a637ea7b1cbe9035637ea7b0cbeb041619f27afca53051225f27aecab7021a35b27adcab7012235b27accab70c5a35b2662c44113e532ce3948a19196531865928c6b18962bd46158c610cde12bc4288cc5051d328e6158c6b0986328a6dacab70c0e36d2647cb5b191d3d5e63a8b2d0e612ef65288c6b1779332653d8c7119913d5663a85589b272a1c6c94a1f98c6287c14f4f53982a31c437c4f51982a31c402d4f4f982a31c41df4f4d982a31c41104f4b982a31c42c04f4998d208aa7a3cc6901fd3d166388b290a0931be63783ba9e8731bc37b4f4198be2bbc46a4f3f985631ac40e4ceb98d633aa79ecc2b18d6244a56ecc6b18562b7279dcc6b18560a3a511cc6b1856144263fcc7f1446260279cc059094e225c3388e5497b7288c5ed4d25950e34925bdc9af112e24b45bd4df1951a04fc4588df09e6f2a3424485931be1352654687990e0a37c272bca8d02a237c25e4c82b03822f242ff86ce9a0320ac68081c0995720ac5e48caa9ac3276c1aa8e571ac12eb64ed83551a922eb26b3c9db1cae359a6c0c9db1a92360267fc9db019233fa696c3551a5a0f0c26c4f3586aa2eb406485869b1306746c485e69b8b37140ce4c9b99360672799c19d05960d02798c19d08da13c2797c2850b9a049a6d7c2df080e025c3998daf1e5e041c27a4f2f8f662f42676c2df19da1e8268fcd1f05bd3cb616f834705d535461ce80390ef6204a6f2c39d061e35446f24d03873a00e46a886c29a27344c1ce4d1b9a360e726a9c30f0072354c2164d73861e117c6f24d5b9ab60c3a6f1cde305fa0c3a6d9c14f046a2e5c6d94de19bc209540a74d83829e2e5c6c14b7d96fa188411a4bd5846a35cc5ea4ddf854601a46ef88e70231341e15187671a0e340a6a2c2a31a8a0462795c0330bcd36c66d884069a17342c04b4d559aaa15e425d4f298de612ea6dec0691b7a2eaa661c877198607ca5c0c8770f422e042b24d719ae221da793c877008e01da792c8c303e5366e6cd81f29e4700e422f86c29b9f00e44248812972b2e546e74a8b8e2a25cc5454a678e2a163c5334f218e2a0f7a78fc71500893c7638a87ca980316241bb8c009e3716241144f198b12267a78bc5890bd93c562c480989e2716241894f118b12022a787c58904653c362c48832968f04fc28f8b469e1704fc4f44f09827e194a783c13f0b8d3c1624481c5168d2c862448109164127e6244892b13f13096244874d18493c0e244865e9e0312242094eff86ba0b8408b4efd86ba0dcc5a34efb86ba18244fc4ef986ba02ec6124ef7818e20ec6004ef5818e05245334a37818e1f9451b4cef818e0bdc6774ef3818e25da778c0c70cb93bbe063821a9ddb25040628a8a9dd725044558a6699cb250425c8ce49dd325041244ee79282196261dc51d047a30ea588c51d0a022c42772c51d07ae27e2771c51d032a3092770c51d12e13b7e28e85849dbb14744744edb870611fc08b4ed987061d445884ed787061dc44fc4ed587061a7a769c38309453b461c189b09beb18bc16c8df49d9f18bc3e18a8a9bef18bc1a78df69d9b18bc1298a369d9718bc1a14ec98c5e2242763c62f0eb13b163178534956b16441b68ab49d87164400c8c009d8316442d68a369d7f))))) (q (q (q (ReplayFast.packedGroup 6 0x356c69f8e6103f2165452c8d21040a3e7281ad0391f52348481a90571aea35dc81c8fa91a4229642ca81f91cc234fc6ad905920ae35d46bb8d6f20722d1482d8ca91a3e2e9c6528fa91a4229642ca81f91cc234fc6ad901f17a60edc5c2891513063c045c580d71bfe2b3c7a78a7b170140d61398bb4994f2a6422d4f0195ea398469f8bd3076e35046428adb16622b6459586071a5e21bc23b83991e022c446b58ca7162a2c6c2578bcf20bf35f41978f28a0b7415c81c905d20b634847d4505b84e62ed282ed05d14f62e0282ecd6f170a260c82e8c8720b63d445fb8a9f1d3d41766b78d7720ba417c6558bd3076e2e144c18adb15b214dc7a88c0d1f5234846968a590b2a07e481a82051cdd417e2e8900ca0bb35dc6ba8d5b1a7e39840fc859514b234841028f9ca0b735dc6ba85371f52348452c859503f2398469f8d5b20b317448064fa9840a3e7282bd0571b7619441db8d4120723ea459982051f263e746ad8d211a7e39840fc859514b1415e2e89000a0ab107c6108e9ea0a73ff47fd8a7b1b19414623b8e36a09f2a7c74f503b97ea3a1a81fcf5114e629646b14fa9840a3ea40fc8e611a7e36ec32883b71a822d147fe8ffb1f622eec81c8f931ab62d945b48ba91f5207e47308d3f1b7640e432883b71a823e4c6ad8cab19362da45b29049168a3ff47fd8fb117762e6481f8cd71e5640ec7d481f91cc234fc6dd90390ca20edc6a08f931ab632ac64d8b99207e335c7958983168a3ec48268f9d1a423ff47fd8273176a11a46648d8ca077329464f903b04e62e5281dcb6916ca190c81d503f9f5207e47308d3f1b7640e432883b71a823e4c6ad9049168a3ff47fd8fb1177640fc1398b94a07f260c5b48b65204a40fa826cb6916ca412e8218d1e9f5336ec81c8595209234fc73082051a2e36ec5e18f9f207232145968adb16622b645958e6d1db235ec1cc8d2f024a3ea42998fdd095e389a821d04319513e765cc9047196141268248b0b1f3a356a824cb991962296469090479b1228947e450459ba2342c821caa91949410650d89631d0d40fe81f8f4f1ea629745fa89631d0d40fe81289151306286c4b18e871bfe2ffc5fa8acf1ea2329452f8fe9193d40f653688571e9d40ee8128915130637fc3018a4f194a3d3c7a98c9f14be2fdc74f50258a6e0cd4746cca5193d40b63c08cc9149e37fa80eca990a5d40e6174863d160a28e45e18b9912ba40e46558c9b15fe2c147998d21176a3cac5188a59203a16540fc8e611a7e356c6dd900d170629ec5c050399cb6405c81c8c65160a34ac8168a39160a35d47468d7514722c145a18b3f1512366c6898d5b1a7e39840fc859514b234845d98a1520453a367468b451ade347c5c289830dfe29e450a8df9204a2ecc5258f4f0a6e0cd45c44e8da01a356c69f8e6103f2165452c8d2117662854813502d9b763ec4800902d1f1a3a346ad8d3f1cc207e42ca8a591b0140e668c8bb515ae07e46908e61176634fc6ad8dbb206235bc5c286ff207234ac08d8d80a07328546fc50359cc235046428b4516622cac6d28d091a5e2e2c299884b1afa40d469a503796862cfc8085035965a2cac33788511c5540ce54c86ed08b532ee65d8e26a06329f45c0502f8c82159c72a4d4f945e285453c8c151a9e28bc5168a1514f230545258a4d03f63d3c10f813d05fe3b9c5f38f7114ce188c8174d4f9bf21a1c37a89ad1dde3b9c0438f511a9e2fcc4988fcaa05f24c46ff502d960a34846e38915205a29642ca81f91cc234fc6ad8a83150237fa816cd210f0240b45828ffd1ff62d147308d3f1ab62f146c6502d83f2165452c502b9b563cea6e3cffd1ff6399c80e4e8d968a3ff47fd8bbb14f228e47c68bb3145a28bc746811b10ae40a47a7813d05fe12a43e28ec51b8e3c648028a6514ae284410f8a070ace28140ed8df7159607f416a8dbf1d7e308460c8e46a053138c29b83351b2d409e6b78b850dfe34ac8028d80a04b2d146b78d1f170a207c48a89831aea29e46908a590b2a07e47308d3f1ab6407c7a78fb9174e32945678acd1bfe24c40768b809d1b260c37f8a7915b62b545168a2f200a215c08d8a111e9e39543d48a051d19408e6b78b850dfe34ac8028d80a0433db42878e169707407c6dd891513062d0c59f8f4f08d2293c6ff86431706366c689501f9b762d0c59f8537066a2e0c6cd8d12a03b2c145c28d6f14b236ec2ca8d5b19ef33dc0fc501b9a423cca80cca031ca9405e56d8cc715aa394e66c89f113ea27dc72950159e66296469050139512366c6a850119512403e6cd8d12a01b2d0c7d750079cc22854803500b9af6317467450079ade2e1437f84db1b22401c5c050099a422f067308bc114b13ea65e983b7178637845c58fa91ab5401e2408a7d1bf140165379003823637e27d8cffd16862cfc7d850019ffa2d0c7928dce9fff29dc202852e9ffb2f0c6bc8de31a7e3ea27fdce631686330a79bcb5500ce3cda7fcc5290fda39327fbcb09160e3ab27facb3b1a253fce6ba85a49fe329dc53d8bb51ac53fbe18c8fed87ba39327f5c9af00b237047714fe98c8614dc74f4fe79abe334a7f2cb03160230927f1cb411b353f865158a311b122ec27efc3911e992ed65ca8a58995b34ac6568bb51d593f766de8d3f0ca2356c1db8d171fb735046be4fd99a72393c7228439063a) (ReplayFast.packedGroup 6 0x389a5e7c1f90b2a296469088831f3940d66dd8d7717a60edc81c8c85206941c6838906713923cbc5e78b991f9234845e0905717323f2469082731769415e83389c920e23cbc5e790571b7619441db8d411b8e08147c94dc79b8e415c6dd8b9920e23f246908d5b1a7e39840fc859514b1371e82b8b9920e23f246908b451ffa3fec5dd90591306419c66b903916163cac6558dc720ce41c44e48f2f0ba22f3a6e3d001030640f46b35057a0ce27248388f2f179e2e647e48d21207231f46428b2d15b62b645958d751aee29645e98595076e07e46a08e610ba204941028d3f1cda356c6bd900d1c4e232c6be5071a0e20ba482b5071a0e20ba45e750719cb63ccc690863d17692f3e81c9057202e2f0c5e79071179e36ec6e38c851cc234fc8248b9520ea2364800507183f2346480b903911b223d48004bc19f6240dc8358d3f178141d67308d3f0ca20edc6a08c7d0f620e4c7c98d5b16662cd472685832016097c7ee4bcf9732371c7e48d211aea35dc52c8bb50b2a07e47308d3f1ab641a446c900ca0d32f4c1db8d4118fa321456d8ad90f6239b4805825f1af9371e6e38bc320d235d45828e611a7e356c46c895d201941a60fc863d1a31371e5e18dc71b762c145cc8e611a7e356c56b874111b240026e3c1f91a321d0446c9000a0af40e47fe8b9916862cfc82b8a891f6240dc6cd906b1a7e39840fc859514b234847998fc91cb6405c4ae88d91aa1415e83389c920ae3cbc72d8f331956371c5368d669b8f2d1458290671cb62bfc7958a311e66348452c859503f2398469f8d5b1b7635bc68f8dc7130640e44ae900d0306028c7a78f510a6211a45fb8e9f1711415e5cc90571f9241a45e78dbb0ca20edc6a08b451ffa3fec82b90172072398469f9075179e321481c9071202d41d67c98d5b209a05e46c6506983f2165452c8d20a0bf1fe46ebc1df1d1941c658b8b1b1cc236ec32883b71a8231f45968b2f1656097c08190711af92f3e5cc90571f92348480b903918fa321456d8ad91aee29645e98595076e07e46a08bcf1aee2e647e48d2114b216540fc8bd3076e40e46429034979f39b46bd8c5d0f0e33a46be5035962e2c6c7308d4118fa2cb45978b2b04be040c6be90719b22416e725825d1b4a31747135057a02e40e40bc88d9170225748005039a072415c82d9071170641c451290671cb63ccc7958d2114b216540fc8e611a7e220c81c9057206a419c8388a251cb63cac5858a2b1ab636ec799905b20e640325c1cb451ffa3fec81a8bbb202e29e450990190dfe1bd44d68b8520b23b9c6b78d211f3a220c80090291ea22fd44b18ebca0e72d147fe8ffb1776348482c898320e62e445c05073968a3ff47fd8bbb1a4241645fa9040a0e340e45cc8fc91a4241c481c905b20ae40d48338b451ffa3fec5dd8b991f92348482c89c91e5e405c7308d3f122a32ac8398cab2072416c82b903520ce2d147fe8ffb17762e647e48d2120b2260c4e48f2f202e398469f8c5d14f2335c6428b2d165636ec6bb8d6f17a60edc6a08de7201a407c7a88c11181a34d46968b831e562c5458d8bcf1852417c6eb4bcf971614cc46f8d7d1e5221445e790691c5541ce835906d1616356c5418a81178a220c8008dff0f023632838c1f90b2a2962837ce31171e385a836d067168a3ff47fd8bbb17323f2469090590dfe335c8318f2aa0d735d46bb8d5aa0d335ec03d4b8394f22e0a6f3c8831aee2f4c1db8d4118ba2cb456d8ad916563cac7368a2d145e35ec7378d7d113e389a833ccab1935416e82d8d211bce419a831cd67142a4012737c5670c82087a833c1f90b2a29626f3d0391cc234fc6f38b451ffa3fec81c9057206a2eec82d8d2120b21bfc6dd8bb520ce405c737901914fa2e02737cc5d20ae405c81c90351b7635dc5e983b71a8235bc7308c851732335c47a900d1cde35f42b18d089bcf19448248de7076e2e546a085631f25379e7308d3f168a3ff47fd903920ae40d45dd905b1a42416437f8b991ab62c2c6f3904d1956326c4e490631956326c5a28ffd1ff640e482b90351776348482c86ff144a3cac72d9017203229bc6b3506399ae3cbc7959017145a418c10f8a11200a359a684ccab193635dc5e983b7165a2b6c56c8b2b1cda3cac6bd90071c4d28365068adb15aa28b40fd8e549cdf2f4c1db8b4515b62b642998615171634d42b18dd71a1239ba833d0391956326c4e48e5b1e5e28942b18f2aa0cb13941c3884f1f2d418e69090591ffa3fec0fd8d8d14fa1bfc50a8df8a0c31bb407650599ffa3fec5c28e671ade29646dd859503f2398469f8d5b16ca2da45d4505ba0722f0c7c68f9d1616416c81c8f9d16162f4c1db90571e66396c80b8b1b162a2e647e48f8d206a32145e18d2b168a2cc459586ff2032297c53a90592082258c5ff8be517c2158c5da8b951a32358c0fc8e611a7e2e2c8248dbb1ade417c6eb8d2f1a6a181c3f18e9f1951416e5c28d6f1b76356c69f8e6103f2158c68c505f9cc234fc62483b71a82321423b83991a6235ac7188bcf1326417a82cd0591106403282ccb0b1786356c69f8e6103f2158c68c503597862e645598fb1206e35dc6b78d5b170a34fc37f8e6103f2165452c8d211e663f247ce8e5b202e406453c85631a3140665098a29144e2b6c56a8df919e6406282bd03920ae35d46bb9035206e)) (q (ReplayFast.packedGroup 6 0x356c5828b6516d2335c8128f2b207a353a506cd3f1cc207e47cf8595141a34fc73081f90b2a29646909023176528367d88a0d14b234827c6cbd320ea405c50a8bd319563e346908bc1206a40045e9907520da405a7c6cbd320ea2e647c68fc917662c146ad8d3f1cc207e42ca8a591a0a409c80b4d0592ba4002506cb451ffa3fec5dd8a15176628348148d4f200a341481e4a0d945e29e460a8a150dfe24546fc9005149a28346a78e0f17ce0cd429b89311d3a3de4748504997323e347e48b051ab52b5e5e18b99172a346456b81f91cc234fc6ad8b05209141b64ae906ca06b41ac81a8a58a0eb419c4e48e5b1e5e3ccc5828aff1a423cac518907497a72f4c8398e6f19d2405c46c900d11ea2f4c737907319d2405c46c900d14722ed469088831f3933a651290671cb6406c795856317292f4e8398e6f17a636ec6b78b850dfe33a42b18d2b172a2ed480d901914de36025e9d073144a39bc83390171cb6406c7958563172933a65128dbb1ade2e1437f8cab20ce2e646588f2b1b12396c80c8a6f1acd41ce7378b9920e62bfc7e48d210ac62ed2839d073201a40e483389c9173233a4839900d17a6236473790171cb63ccc690863d17692f4e7378bd31cb63ccc690863d17692f4e80b9073201a39bc6dd8bd31a4218f45da4bd3976635bc5c28b131aee2f4c1db8d41122a40e45e1863d1a3207e47308d3f166241746be89a311163ca45c584510922383a598cd6f170a1bfc50a8d7717a60edc6a08915165a2cc4595903120ba37e46be8c5d149a401c7138e0f05f212446ea4ce999ae3cbc80b88d920ce3cac7ce8dbb1a4229642ca81f91cc235dc5e983b71a8241746be8ce918ba34225d3cdab1bdd33a669f8dbb1ade2e1448a8b45206e347c6bb8bd319d2180c2288ca51e522e9c33f86431a6a26ec7004ce99b7635bc5c289151aee2f4c1db8b45206e347c7078e110c8612445d38b8b194a15bc4708d34a0e739bc6f3895d1cde3e7469088f51769379e5cc8aff0f623f245da8d209cdf36ec6b78b851cde403480f8de712c640ec80b8e5b20e63cca6f3ce6f201a379c57f906713923cbc80b88d91b7640dc6b78b851306407c53c8b451a3e3d3c48a90391c222b3c6528fb9174d41ce6dd903720e539be4418de798e236ec6bb8bd3076e35048338b9919622b6c56c8de7144e28945148a391e5636247368ed91cb634846bd81eb1706405c52c8e1518fa16542d881f91cde35f462e8ce89bcf379c806901f1b7635bc5c28983195640e4833907111b2405c72d8f331e5640f46b35071a01a407c6dd8d6f170a24545a290371a3e419c7008e1120e2405c72d8f2b0c0632943218ba6a0e3407c6dd8d6f170a260c81b8b451a3e29e47a78acf194a3ee45d34de7a0ce27245cc895d1f92335c7978d21202e29642ca81f90b6236ec8338de6a0bb28b45178e6ea07340e482e90711a4209cc5da5071a0e228e47d49039a0e228ac81c8e5f19ee402c690905b1a422894513906715b6331c7958e5b19b241a40fc859514b1402e72f905d20e228e45158bc31f3a2c2c6ad8d3f1cc207e42b18d18a0b72c2c83acd5b14b240d669f90350b2941a67308d3f20d623648004cf79cbe41748388a39144a289c5159039190a419c5e18adb198e33dc7958e5b19b241a473090751a7e2e54824506983f223d468c4cf796161ec46ad8cf71a3140d673081f89cbf41748388a39207232146dd8d7717a60edc6a08e5f1b7635dc82e90711472289481c9067206a348452c8bb50b2a1ec40fc8f2b20d2416a81ad05d20e228e45138bc315b6331c7998f9d1cb61ec466c8d19206a07e272fd00d1196397c6908a59176a16540fc8d7d0ac635dc63e8adb15b2402c7364e5fa07241c45138adb198e3ccc72d88d919b1416e72d9016a0bb41c451c905d178234847d4905d178234847998e5b20e228e47ce8fb1206e41ac5138a2b20722b6c6638cd90f0e3f7463e8c8520b6040c5ea505da0ba07e42ca8e5f20e240e478090092002060c5e78b451ffa3fec5dd8a391f52348482c898320822fd47a88a6d1acd41768388a2b20ba40e478090092002060c5a28ffd1ff62eec7308d3f1ab62d945b4904d1752260c8208bf520a63d42804d05d179e41c451c906b1a7e40247d44f018ba22f3a82ecbcf20e228e45a28dbb1aee35bc82e8b8519523ea46908a590b2a07e42e8900d208239845e983b714722f847808b8a979f41c45158bcf1b8e40e483b8d171ab628e40fc8595203641e47ee8a27198e2b6c66c8c7d190a040c5ea905b1f3a2964690505b965a2cbc5958b1b162e416a83cc7872071406e72d8a59203541de32883b7168a3ff47fd8bbb144a289c5158c8520ce2b6c6638e611a7e356c5858b33166a2d945b48f2b1752396c66c87871afe40040c180a3207535fe5098c7d1662075481d8e8719262f847268d7f1a65371e5e790711472289c515903918fa32145968adb165e331c8358d3f1cc207e42ca8a591a423ccc7ce8e5b16362c5c66c87871fba415c3de8cbf1c96040c5ea5057965a2cac62e8e26979f41c46dd8d6f170a40e45e7900d0306028c81d90171cb641cc799503b930629e4509903b1ea12f3e8388a39179e36ec6bb8bd3076e35048388a3914522894513903918fa32148338b2d15b62b645958cc711063cac7368e5b1af633647378d7d18ba) (ReplayFast.packedGroup 6 0x3efc7378dc515fa286437f8c67200a05e45c0507d88b2401283dcc4315b92dfe5388ba9103e405c26f852f19c62a5c54a83b316fd41de6049076a0f30ba41028f92a0ef23bc5cf4dc7848e0acc67c505388b20f6c67c4bcf8eea1c4c76050099852046c3c790091c6205ac79481bb08a237da804cc63131e37dc2288f289f032da45b28da195562abc6d08b319cc62a246618d71166141ae5b48b65175235e46e78b6b20d635c45dd8d51951235427c6c3911f1a3e02780cc29054238c458a898f1f26369c5898d2ea0d3393c6028c231a362d542fd80271cad331e17482051fc1416e6d38e32a017321469f83b7065e14cc7948b8b131e30a47184daf983a36ba67bc63d0ac63f8272fc651076e35048388d5b161a2c3c57e8fbf1a1235142ca4fbf9f7e27dc66e50719f0a348452c8d450b29342665890071456289452c8d5b1a422c2c6c44dd59e9a3bcc7b35007a00e356c5188a591a423e2a803cb051a523f2282ed0311fc22c24583905ca0632c0c580905d9f7e2eda598cb3b1a3534ae2618bb91b6e3e6a7cecb571ce53e2e7c58cb099d32cfc6ad8cdb195d32d657a84af0cde32d46654a239886288a737cb851add41ce4df8add19ea395a511ca231f1d409e79f8a2385ce288a682cb411986398a836cc9f0046342a811c88b05422b7a5d9cb550bf637c27b5ca251abe41225f5cbeb1ed5353e5ac8b5f1ce93eae7d58ad8a0c7336c56c4fb199623eac7984baf91762eba824ccdb1b892c466698f3495ab26bc72a4edf82fe34425e1cc071f0135466e785a51e4a2cec6a84e9795422a9c74b4b2b82fe329256ccf311761379e7a58f8d8db63d327dfcfbf19b9404e6af8ce11b9632c46698d151e61372e7df8dca967f336c7d04b439abe334a7fecffd16862cfc809507598ce41d282bc79f17072a747b1502585de3a1a527cb2113e7294c4f94b2f8fb63cea833ca9d1f692e6664c8ac719c53fa627283b301d92e261f284cf17512b3e5f98bf11d21297e6108ebe9ea7286c5368f511e9e2fdc5fa80fb19de3a246df8bff953e3a9a7dbc5d714362fdc5fa8fb71d15382e6cb8a7b182a3b9c774901f1e9e03b45f9886d1dd532d665a8f3e9b2f138c0ef87f91b2d407e2718a7b1ea22e740ef8d96a073077c3fc8dbe9f2b347c19a85371f2940de5398c0d1739410e68f86170b52410a6ddc2ab1bfd41662b78e22965b314c7b650018c863a7a81ac7a51bf12d163218a9f13762d125e0c8d920092b5e56b8d1e968b306474f4fa998323ea256bc2bb049e410a6bfca1b1afd3ea634e8e9ea033347c1f284cf208540360bc9004a0eb41d48068a3920323ea4690827315ae2d147fe8ffb17822eec2e8903520022cb482c8983195641045fa8f5114da359a596ca2b14b216540fc8e611a7e356c5b28b2ca01b40346dd8d6f170a24545a290371a3e41d451c901920723ea46908273176a407c4b18e0b130641045ff8bf51ea23d4c52f8acf1fd22e22806d0190ba2403283ad07520322e641398ad6a037405c2db901aa02f13941c38e8ca037384470086030c863a325ccd0751732406c7e48d21206a405c8008cd7203240e41028b451ffa3fec5e08bbb20b224544c18651076e35048338f931e562cbc5a28ffd1ff62eec5b28b69209a40945274b2f9ab634fc73081f90b2a2962527cd8d1992293c2db8e10965b2da481250178ba2406280dc2e920312f4e09e8ee70c46384470086030c8636fa83acdbb1ade2e144c18cab2032419c5cc85d105d209cc1028fa9201a335c6908f2b176a407c81e8d66a03340642b1901920ea28ac5e98b0b1ab634fc73081f90b2a28e480d9017162e2c6c5968b2f15ae2e0c63e88d90206097c5ea8fdd1c9609746d28a1b110640046b78b8520ae2f646bfcbe10e8e3a1a80cd075144a2f4c8338b9919623cac6c48e5b1a42405c81a901920ea28945cc8cb11b12419c7958e5b202e28e45e98b8304be34845e0903511b240045a28ffd1ff62eec82c85b11afe07e42ca8a58a0332b5c80c88d911ea400280cca25173232c46c48d21168a3ff47fd8bc11776416437f90671e56396c80c8a7d1a4228ac7c68e6103f2165452c4f8d968a3ff47fd8d21178234fc6ad904d1b1935fe5158651076e398469f8d5b16662cd46bf507597a640e47fe8ffb17322d1483a90171f1a2c2c57f8fc91a422f045dd903520b224546f38b991f1a2bfc7e48d2117a640d483a901715b22364441900095b32e6457f8fc91a422d147fe8ffb17822eec82c8915206a2c2c81c888320023e946ad8d3f1cc207e42ca8a589bcf379c80088d9141a356c69f8e6103f2165452c4adb892234e27c6cbd320ea405c7c6825f02f2040c46c8c7d0ca20edc6a08b2d15b62b645958bc3206a40044ae8f931fba31742d88e2708521ef476f8cbf15aa398468b8b10978734845cc8fc912ba2e048004ad58ca20edc5968b2f15aa34fc6c88d5b166a35a47254f8d9f1a39840fc859514b22f0c5cc8d210c7a3f227c6cbd320ea405c5e18f8d2072419c7fe8ffb17322d1469f906b20923ec46908bbb20b21bfc48a8a0d1ab62c1466b8cab20c63caa506ca831502383a7c6cf8d20d623d48004f8d9a7e39840fc859517322964690863d1f912f0e5e99075202e285481c8bc315ae3e3450690671ffa3fec5cc8b4520d63ec45dd90491a4241644c189151f4a))) (q (q (ReplayFast.packedGroup 6 0x3ffe54c87291ffd3e066bc8ab31f02356a804c9ef2012398469f8651076e35046a285951a1236ec67b8b1f0b2a3e8452c8d80963f356c657859514b236027cdc0271f3536ee32883b71a8240c47c98d5b161a2c3c765cfbf176d3f4e3218bfe99ef19441db8d41212641e48498af518ce40247308d3f19d235e47318651076e35046a285951ab62c1459a8b3916ca2dac6578f8117622ea452c8d211e4e36247968cf71ac630ac592824304e617446248d1920d629b442b8fd3207a04f417f8ee71d963c843118dbb163e332c3668015197e2efc6608d0d15d61fcc7258efd1b22373461b8df6963f31f43478d9119da2a648304df398862ca461586cd002a37346608c9d0fe63cfa67bce611a7e356c5b58d791f02398c7938f2d16ca2ea46338ce90ca20edc6a08d4514d609cc2e88d1920d6303442b8fd31e9604f417f8f2119ee33b26ddcc5f059236442a382ab1b7624043218df3026a36c2709cdef1c252b1684b8f509a9f373c7228fd6a0133c048494cf7953216dc297847d1d9d3f4e19a85371b612f4e54c85b701d937de09e85471bee2f4c6318fd29b77151c6dd4f019abe0ba47d54df7813e0aac6fb508d8b6e14ba662c6d7198233147584e45968234ea717c17b187a409a7d6cd7b1c49336e6d18cdb1b89424e8498fad212628a45128651076e35046e28d450b2a38bc7308d3f1a1229647228dca9c5f3dac8494fad9ed6398472f8d3e9c8b0bb46c78c491ac5352e0898d4aa127424c7308d3f1cbe424c7308d3f0ca20edc6a089ef1a8a16546848dcb1c8a3eb43208e610ca20edc6a08d450b2a29647c987b51f4235f471782ed1ac619441db8d3f1af23e9c4f78d411a8a1654684903114de27fc5008c4902b6309c5808c4f143233a44ae908d1b9e3c0432883b71a8235142ca8a591a4233da780cd19098e37e462f87a51b22044c26d90691716222c1508e2708520be46988eab19723c027d6c59514b236047d04e4593de424c7308d3f0ca20edc6a08d450b2a34246e58d5b160a32bc5d88a591a4236241768641140227fc6b18d7d1b0234fc6ad8d791cc63e047938651076e35046a2859514b234846848b6517522dac58289ef1b9628646748e451a7e356c6bc8e631f023c9c32883b71a8235142ca8a591a4234245b28ba916d62c144f78dcb19d21a1c37a8ee71f5a1a1c4f78d3f0ca20edc6a08d450b2a34246e58c49161e2c347df8bb716ca2ea45b58b232012353c6d78b8b00f6319c69f8d791f022dac5b28b37166a194456288f520d53eb668c9053207a40e46764e459c8a31245878651076e35046a285951a122c347df8bb716d62cd459989ef1b9628645918d4f1b5e40142c1877520d61edc44f8bd69c8b3464829900502f233b268dcf1f05fd41a67d08d15150e2a045429069190a346c7d250699892056c83484a91786339c335817b1c623b5c4664d1b98f2349e693878aa0d33ae475d84cb1c9e41a454e8bef180a3dd40138d1a9c5f27bc7308d3f0ca20edc6a08d450b2a34248188d7d02b6309c5808c4f1af229647d38fa115022a1467486f5135a015c7778ee71d763c6404382ed1ac638bc68c8e4500222f8c7278c7917de30146118c851a36009c7ba90689c8b31246a08d7d02b629bc6138fa11a2a2a045418e611a7e35e45c5888b18ce2c4c4ae8bc31b9e339c46c8fa51bfe19ac2308e311c8e05c46418eab1972369c6994f75989230ac67a8d3118763cf471887d71ee938be32883b71a8235142ca8a591a4233da707c3350a6e36fa562ceef010e12445628e0f1e52263c7174e0f88a2237c7074d4f9af2398c7c08f2716d605e46764d999cc22e2c6a08d991af9402659188bb189230a46578d1516d619444458daf0fce38c463388f50cd641ac8048ce6a127357c84a89fb19be422c7df8afd13de372c4fd8cdf21163efc57e8d5f1f56345c59f8d5b1bc62edc6ba863d1a0e0bb4588864113fe3f748498fab14022cfc34386f5135a015c7738f191b863aec7638a6f184e313c632885708b242445e1903d17ee3044680895d1a9e321c4948de11c8a36b47d683351569353e0bd866b192622ec6248de3170a138c6a78b1f211205ec64987e7064634747838f0919463cf47a18851172634ec6198cc9066a14dc6b68407012e1ccc3d08bd11cb218fa844d0891c61424e4ae908d212628648028dc519a6345284eccf5213710a47128db7004e39da84cc8d91bf136be68e8ca315ba009c7824ac59dde021c4d68ebb190a191c69c8ac5194236ba84bc13d05fe3dc4533509599a633fa849c4591b8a334c68a508d91b205e45c28dcf1b1a35c2732cca31a75422664286471a162f646f18d391bb212445528dcf207242247324d4f9856409c1af8cf51a9e36e47698b57211a3d6a848ca6f10ae423e22c8f4aa11b3d0c6198b92a117357c7d850899b1a34146764d4f998234746a78e7ea10f357c7d8508594a63312841c1031cdf12046fc4d759aea35dc6ad8d3f1cc2357c6698e6f19fd420664286471a7230748224e6f9aea35dc6ad8d3f1cc2337c6af8cd31a2a3cc46588fbf19c239bc57f8ad9210208146e550819aea35dc6ad8d3f1cc227ec6878afc9cdf35d46bb8d5b1a7e39846af8cd31a2a3cc46588ce11ed62ec473782e91b9541fe0118e8c9cdf35d46bb8d5b1a7e39844fd8cdf1abe334c68a8f311962) (ReplayFast.packedGroup 6 0x372c5b48d5b0b2a29646908cc69f1b301c7c6508b9f461e0475c84651bfd2f1e6dd8bc71a7e39844fd8cdf211628ec5a18afd1f7e357c4d78ce11cba289c5d18e54968734fc730908713de422c5a182051b952d0e69f8e6121162bfc6878ad9168634526baccd31e69422e8458d3f1cc23dac6af8fab210e27bc6ba82e91b953f7620f8fd09b1729146c54d759b7634fc730908b1abe2cfc6ba86411fba34fc7308f6b1abe3eac84382ed0c7a341c3da89ff1402190450c895d1cbe425414889830dfe317482484591b8a334c68a5049a09229e45888c491a7e39844fd8cdf1f7e2edc59f8b67206a2f0c7a58bd51faa34045fb8c1109b619ac0bd8e6b1892378c46c81d5163e35447ec8d351bc22f6442882a11b2939ae6fc8c5f1dae39ac1af8ca31f363cf272fcd3f1cc23dac6af8fab0c7a341c72f90951a7e39846af8f6b1f5618f46838b8512ba29e459f8de31432342469f8e611abe41247b58fab12ba2cfc34386f51dce3d3c6e18b851bc6353c7078cc91661342658f90051b8a334c68a4e5f88b237146698d14963f23640bc8b1e9a9f2e146e78d4f1b2e363258fcd8d1b9d36ee6dd8b1f1cc2397c69f4b1f963e2c1c5848dbb15fa3efc6af8fb09b772c7c32883b71a8227bc6a285951b76398469f8d091a0a08146e54d05963e19441db8d411a8a16545858dbb1cc234fc6ad8a591f42360468a8b09160e34247df8bb719d2286462e82ed0c8228046b18d7d1a0a1bfc4c182911cfe2c6a682cb1f16122c1c32883b71a8235142ca8dbb1cc234fc6848fbf176e2c2c6ad8a590c8235f47d082ed1ac627fc5008c5d1b022acc5588aad1af2398c50c8e671a0a3c9c7968db118a241a258dc4bd14de1654633856316362c5c81a8d191b222f0c08984db19ce05ec77d8ee504ba10a4725852d1c4d3e966428e7f1a4e3e92834cb0b1a7e356c6bc8e631e4e399c6828fa7097a31245378ce90b2a2c1c32883b718ce158c4418b171a32373c46c9085206a364408984db20d234146248e6301ea426c67a8ca3198541a68348b8b111627e484d50859a7e35e47338d051f0e2acc4d68eb91f4633b262ccc591a9136ee6dd8205163d373e6b88dcea027306c7b34dbb9b76343c8094d4f9aa2353a6ddcb1f1abe2bfc56c8cd31a292c7e58f908b9cbe34fc73089fb19be2bf48458fbea0f32a747484d99917e05847584d3b94da2f0a780c987173d2cc66c68b30963f2c7c7808651076e35046a285951a7632bc52c8d809a77356c7d08a591b012c7e32883b71a823c046748b1f1a76366463385d120f235141398d1913de16546848dbb18562c946248d5b16662cdc5b5898314da2f0c6578d1519ce05ec68686d719820d7c6dc8ed319ea10a435d8d1d0fce421283fd04518223d445ce907e972726fc4728eb4a10b005465c866b0e1e2bd48428f43172638fc6198c2f18623ac471888bf16aa19cc6658eb51c762b945a4879507ea384a6cccd75163e19441db8d411a8a3c0469d8ce91af2165450c8be7130619441db8d4118ce09cc2e882e920f234646ad8c1516ca32bc52c8d63206e30346cc8ca5213a2f7c8208e871d2e353c2eb8c9ea10334c438d4d9994d6303442b8f4a9a773c046748d5f13de19441db8d411a8a16546848dcb1a763c0432883b71a822c7c4f78d450b2a34246dd8dcb1f023e4c6ad8caf14b233a46af8b33166e0bb46b18c491a422dac5b2815b18ee39846bc8a190dfe35d463390351b22044c26d8a0113fe363c5d88d89200a23640ea8d9918ee319414889831b5a39948404d999716366444582a1197534ee3208d7ca13b2ec46948d88a10334648488bf718223f62732cdad1892056c47a8d4f1cca420484e49f99a6238c27c0c651076e35046a28595160a356c52c8fa1184e056c5378ce91abe39846bc8a190522260c37f8d7518ce25747c09035187e19ac6c8811305da358c0bd8a011cfe38c43f38d1d13f2328c62f8d3a9cff2a045428c85111631e45c54e45a00a37e46c48cf317613e066338ce90b2a2c1431e8d5b1a323e845e18ce71a2937ce61584af15ea16745948b271be6332c5728ae31f1e0d7c67a8cc1085242147398b550ce63274849c1811bdd402616d8e2aa0c32a64538906099b715bc62b8e329e0334fc7308d5f212a34fc7308f6b1e0234fc7308d5f19b6334c68a8dc51ed62cfc6f190871f5628644f78b1f0dfe35d46e590091a0e1164802895d11b2354266dccdb1a7e39847b58f00a093215c8244cdb9a7e39846af90951a7e39847b5908713de372c6af8fab19b62cfc4fd8cdf1f7e2edc58f8d752012341c8498a1918ce260c5378bc31a0219ac61f895d184e056c50089ff1f0231dc6f18d3f1cc2345c14889830dfe4244802903d17ee304446c81d5192639147ec8de117b236d47188bbf1cfd3e066e28cd31a29424e3208fdc9a7737e446c8d3aa06b29bc0819034a01318f47d54cdb9a7e39846af90951a7e39848438d5f163e27bc3da8dcb1306336c7b58d5f015e3eaa66dccdb1a0d2c7e58f900921263e0469f8e611ed5424e8499009144a371432883b71a8235142ca8a591b012c7e72f8d3f1cc227ec66f908b19ef3efc57e506b98d6303481f5093a01228946e28d1517be19441db8d411a8a28648498f6b19a6398469f8a2b1ab6174483589631456319c1398ebd1d1234642548e0f1ea5)) (q (ReplayFast.packedGroup 6 0x3c8c6ef90171b920454671805319c2329460f8c9e9cbb3fec5b58d771b7642748268d8d14b216548458bbb1af216945b48b65161e2c3472e8fd51ff639745b58d771b7642748268d8d211632145dd8d7906c2207c2d28b6916ca2c3c5869017174604c48454ba3a08a2e8c77c80ab1f4a2d542db8b451a26327c43a8b9919493f5679186e9075a41146ef8fd504de3b8c4d78e031b913f566bc8d770b4a3e945aa8d13033e3eea7c0c69d1f01380e3648fba97473fec5b58d771b7642748268d8d1af226bc5d183711f752e8e6bb8dc91b7539767fd8b6b1aee36ec84e904d1b1a422c5dd8d790b4a2da45b28c7300ce344c7dd8131208941261b88be30922308c69c4db39b0635f265ecc491e752b6e5f1801115b52e5e6bc8b6916ca23845a28e8c95b730744258adaa11735dc6dd908b1b912f562ce8cf0a1173fec5b58d771b7642748268d8d21162eec2d28d1717aa2e5c63e83030d1e3c8c65e8ffb16ca2da45b58bbb202e35e440f8d171cc204546718ce11846307c6d98c9f00a6329265ecd7d1bbe2df42ca8a5919792e5e7fd8bd51aee36ec5b5909d209a363454a908b177635e44c18caf1a2a345c5b48b65161e2c345cb8ffb16d635dc6dd909d209a363454a908b1af2360c8248ffb17aa2bd472e8b6b1aee36ec84e904d1b1a35e440f8caf161e2c3423e81151bbe165452c8d211ac636845928c4b13ea33745db8ba3048634746608583002a397c66582c91b0241845be504993ba3ed25cbcd451afa165408a8a591a4236844fa8cdd15fa2e5c7b18bf718ce375c1398e7e997b2d945b490171af2207c65790611b012f567fd8cab1aee36ec5d08f2516d642748268d8d152a39748458d79161e2c342e18bd50ba23fec72e8d771b762e8479285c30b3a12bc16d8e25085233d458887bd017e32f409f845c997b32f44d78b6b213a41346c690490b06397c17886d515ea422c2d28b6916ca3c8c7018d771b762e847928a951af2207c657846f1faa0a446a08d831aaa308c0e18be311be124469c4fd59a8a165452c8d6314ee11f42db852e9c0730d47018b2719960b245718edb191a1afa5eacead176e1b5c7df8da11a4229642ca8d451b06308c4ee8f6308fa2f0e6968b25189619bc79d4b119896328a72fcffb16d635dc84e8bbb0b4a2da45b28b351666324c80b8e5ea0932c3c5868d7b184a167416d8e24a0bf2da45b2905e9cbb3fec5b48b6516d635dc6dd909d177641148268d8d211635e45878b0d1cba3fec5b48b6516d635dc6dd909d177641148268d8d1b9226bc6bc83711f7539765db8fbf1b42348452c85951a8a360c6e489dd1f752d262df83b30eed397e7268f229f03327c2df8ca4a1173fec5b58d771b7642745dd904d1af22da45b2908b1f0226bc72f90451b1a0dc47dd4e5f989a397c65c8b3718ae2ccc6148e329cbf143c6bb8dbb18ae2e847928e5f1692367c2498b6916ca397272fc4930a1e315c5b48b651cba385a5d1ccaf191611f408a8ddf0b2a29646b18b2515b939566cf8b491c2d397613985d11c053e067fd8d771b76422c7c08b6b213a2eec5b48b65166e2ccc5878b0d176e30947df886f1b4234bc6908c7314b216546ef8e5d208a315c6148e329cbb35e460d879f170533860cf8b829687306c82b508b9aee37246dd4fa596722ccc57a87ae9f0312bc59b8b33161e2c347c0859d05423e927c0cc2510de0a84697509d951237226d0ccb116162c148234d799af23fec5b58b6916ca2ea46d08bba9f772a5460d8fba9a373fec5b58a89209a2da45b28c8b0b8641146c68c1b152a3d8a7d2cdbb174235dc65d82db1e49418642f906099772cdc5998cbb1a5d421662a86e91e6e1b5470b4dcb95e6372a79cccb11cfe345479849f7967635dc7924b3f9ae635bc2d24f9f9e462d046cd4f6b9ed6357c7d54d7193f6337c5db8fbf1abe3ec27feca891ffa3c9c6dd4ffb9af23fec6dd8d711741378e5858c9b160a3f0269fc9c9193732ac64d4d799af234fc7308de31f3e2cfa4fac9f513e226bc4fb8f3899db27ec66f8cf69b9f35242874f879e1602fa5d3c2db0986288c0c08ba69faf2a247eb4b21985a2d545904f91945228bc7c88f8a9cff334c6a28d18963f38ac4578e249c3b1e3c70e4f279a063c8c731cb3b1b35415654f90549dbf138c8368d0b16c23b7a674cd0b183a327c836841f17fd331e6108bfe962f12bc57a8b171995375e53d8b9d1bae3d427efcc071fbd401e50a88d90e2637e26adc9971d613f666d68fd8978f08046d34dbb9b762da45e38d5b146a19441db8d41145635142ca9007198e33a41028dca99d336ec5b48bc71ab619441db8d411a8a165452c8fa11b02331c6dd8b69178e356c51a8651076e35048388a2b1a8a16548038a591a4241746748d5f14323e846bc8c5d14020bb43208d631afa158c68c8e611f4234547318f2716ce2c7c37f8983052239fc58d4b1f978a220c58f8fa11a2a2acc7338f871b9e33b48428fa51f46346c58d4cc79b762da45e38d5b146a19441db8d41145635142ca9007198e19441db8d411b762da45e38d5b1a8a165452c8fa11b022f1c32883b71a8236ec5b48d5b20e235142ca8a31145642744ae8c6719d228d48038a591a4241746af86411afa18f468c8a01143235e47318f2716ce2f145598a8115063e0458f8e671f0e373c8458cec998f) (q (ReplayFast.packedGroup 6 0x375e36b8f3a960b32ac5858d671ff62dac6bb8dbb213a41346c68a7d1926319c5858d21177635e440f898316d22d945828bc3208a19ec5da8dd71e9e03ec6528c9f152e28540bc8acf10da03b2582cffb16d635dc6dd909d209a363453e8c9302f236de6bc881f153214ba5dccffb16d635dc6dd909d177635e45b48b651772125c8228fbb1b912ee65868b0f0b0630946bd86fb15822dac5dc8db71d692c2e7fd8d771b762dac84e904d1b1a319c0bc8ffb14fa2c3c6d089f5161a337457e8a11176e35dc6a28ac116d636ec84e8bbb1af2245437f85a516d22d9459c8b3516162c146fc864118be33cc6ef8bb11b1212045be811309b6392c393825d1b4a34ac64289f720363c8a560ccab1ff63e945b58d771b7642745dd904d1af21bfc2d28caf16d22d945878b0d16162c145608d631a5a29646d0859513ea33746e58d4515fa28445cc90451b1a29f47358c7d1a3632ac7d28ac11a5a36846e58b0f13ea2c3466e864115f9346e6ef8c4d1b1e2ec46c484db113e2df479184810eea37e2735ccab161e2b046968da113ea2c3466e8afd1f4a372c6578d6314b2165473586411bbd39ae6558ffb16d635dc6dd909d209a36345b48b6517762e648228b0f158234b46d089f5161a337457e8caf1ac629642ca8d451f4a372c7358ba11af228046e48f251a363fec5a68ffb1aee2c2c5828b0f1b4227d45868cdd15fa31346c78bb11b12280462e8a7d14222edc5b5909d17762e846bc86ff0b4a2ce459a8b8f18aa344c79282db197610a43de8d31197e38c46338ae11c962df40468e6e969b35dc5858b05161e36844fa8b0d19ba2bf46268d8f176236245008a7d14222edc5b5909d17762e846bc86ff16722cd46e48f2505b632ec05f87bd1e1632fc71c8b4d18f62df4046848118ce37e25cccd771b762e646e44fa9952e3ea25ccccab1ff635dc6dd8b0f158234b46d089f5161a337457e8b6b213a41346bc83711f76363265dcb0f1b4227d45868cdd176e0b6c6bc8d1b02b63892560ce6b158239ac5868b0f15fa3efc6d08d2114b216547d28fd519763fec5868b0f1aee26bc75686fb1f4a3f5453a8b6b1b7642745dd904d1af2207c2d28b6916ca36345cc8a9902f214bc72f9017113e3c8a65dc5d51bbd422e60d82dd06e23d8a83bca6b20ed2b067d28ac105da372a6e7cdcf1c2d2b066d08d2114b216545608ffb1aee36846908a590b2a35144f88fa516d636ec84e904d174235e46f18b0f161a422c6c68b99157a31741768a01153237247928cd91f6a2edc6c182db054232ea560c41b1bbd3eb67d686d4957b3fec6bb8b6b1b7642745dd8d79103e16945b48b6518fa2af46dd8ba11aee2cec7924abd9a262a542979017113e3c8a845cffb16d635dc6dd909d209a29dc6c6501d9af2207c349901c9c071e542e18c349cd73fec5b48b6516d635dc6dd909d177639ac8228fa51c06422c6d08d2114b2165455e8fd508362b02701cffb19562da45b28b6b1aee36ec84e8bbb1cd641147d28caf161e2c346b18d2d14b236842ca89f519ba372c57e86410c8e377a55ecfa5211636846908a59157a1652845cb0f161a27d466e8dcb05da2bf2560c6471bbd3f566f18b0f161a26bc5cbce5315f92af62ea86471bbd39ae7fd8cab190a3e945b58d771b7642745dd8d7906c216946f18b0f161a39ac6558c851f4a36ec6bc82911aee169455e8a590b2a35145cb8c131a5a36846e58fd51e462b6c6c1888b0c82377a5cbccab1aee321455e8a590b2a36ec5cb8ffb1aee32145b58dbb213a2eec5608dc8972f34b45cb8c1b1b912e5e7fd8d771a8a35046428b6b1b7642745dd8d7906c20a442d28b6916ca27dc7918adb168a2e5c6c18c9f1c0a329431c816b1aa939ae4d78afd1f7e394c6d08d211a5a296460985951a8a17546ef87b711163c8c6c18c1d1cd6422c71e4e6b96d22d9447089bb1d19422e16e8dc89fab1edc3208dde9c8b29bc5088d790dfe2c2c5828e44a04b1c4c81249f79f4a36846e586410f6e377a55ecffb16d635dc6dd909d177632bc6b18ac11b913e967fd8b6b1aee36ec84e904d1f4a3632560cc131af20d845b48b6518360b7471e8e071582329464f8abd14023d8a7d2cffb1b7635dc2d28fa51e4627dc5878fd51a4236844fa8b0d19ba2bf48458b6b213a2eec6bc881f153239ac5388e0308b61ca46e48a991af2345c5b48b6506e23eec7da9045092e1ba46d94e6b9faa36046574e039ff62a645b58d77213a2eec6bc8b6916ca0ecc6e48ca506e2327c60f8f629f4b3fec7ea89f716d635dc6dd909d177632bc5b48b65202e16dc6c08a711af2207c6bb852f152a37224fbcfd51aee36ec2d289f71ff62da45b28b6b1aee36ec84e8bbb17864114179908a93ef3c8c7fd8b6b1aee42745dd8ba11af2207c2d28caf16d22d946c08a990b6e29c44fb8fe91a2632945488fa5193d2e6623e8dc89f4b190c7d94bc390ea372272ec1151b913f566bb8dbb1b923fec6bb8a590b2a35147ea8e5d1b062dac6dd909d209a36348458c8517762e846bc82910b4a2da45b28a9518463c945d18ddf13ba3eec7b18d1b208a11f424b8f23178641244d74bc399562c3c5868ead176e1b5c7df8bc31b412e8e6118a95102e04547b14fd59ff62dac6bb8dbb213a41346c68a590b2a35145dd8d79103e16945b48b6518fa1a3c18184af16fa) (ReplayFast.packedGroup 6 0x2ccc6898b55171a37c42fc810f1ba52cce0a28b8510ea363259bc145170a2e0478e88a11de238f474c88751b19331e0a28b851cce326c1db8d4117023c744508ef1190a0eb471e8d7d0f3e3a6251ed075028a2e147338c9b076e35046a2859514b228f46588d811e6128f683a8145170a399c64d83b71a8235142ca8a59147a28646c08b64947b28f40a28b85189a331c6c6508597ee3a9a663cdbb16d239840a28b851702399c44e8dbf153e35347ea8f5f1ef634446f08c9b076e3bc40a18c1514f6365c6c28cc717fa2fa45c590391a263c8c4df82bb210928f651e8bac96cb26bc67b90311f852da683a8d5f21292b065168ac0a0732a7c0a28b8517023dec77890290c863a9a51ecc67028a2e146068b811ef635343e2901f1b1935e61278c53189a0bcc72a4de3970a2cec6b74fd5a0ea2e147338c9b076e35047c88af299ef2c245838cf695833e2c4fa4b819b762a247facde11fea35ba7bdcf7b177531fe5b08b631a222eea7bdcb411add2a1e5408a870995294e5878dcd955a2ac47464fd795062a047064d779aee2d045bd8fd7151234d47cc8c9a9a731d1c5f08d38a0b30a8482c4b7b9b762d0459d8d131bca2f146f04d73945628c46b94fbf9b963efc176820716f52f2e83a8a591a42411c4fa8af31b960bb41038bca9ab331c46ac4fdd95562ab47ee4ba78fe62c8c5d34c2d985a37327e8cdad155a3f425e6ca7117993ee653c85371f71415e60d819f20ad409650990249f1b29b47c64b2f98922c945974ad59b822b5282eca3520b93da65298f68944328847bd4f61954e3d827b9ca211ee52fae57d8bea950b2a145528c7e97b72a945428bda9e4b35dc5c08f249adf35dc6b78f249c8b2e042d24de19ade1692794cf291bc140b6159902c97ab12bc5ea4cb5964a32d2841ca1521053fa65388fe8a04b2f848125035942a40d27dbca9f1f6d40ee1ed903a9f672a5c7d94fdf94da3f7a663c41f198d288e5918a229f1f2c8c7c74fbd95e63ef2818caf320613cae72d8f2b1a7d32be3898e86a08f411c6584e639f4a398c6f2500f9b762cf45a0900e9fc73e942d28fe3195235ba66ec4e31cce34f2586d04d15b229646b1504d944a29646b18dc4a13b0edc5c54d77974236ee83a8dba96d730440bf8c969e572bfc7954f2f98223d3265ec993197934b64408ff8a0f32fa483c4b3f89223832825c1790a5d35ce7958cd69417283c5058e90a1172a748454b0f961e2a246b98fe320962cfa64dcb0f167d3f0664d8fc09aa72c3c51882b31aa53fee58786511aa63fcc7914de5961e37926c6cd8d1ff5399e7338ffa9cdb2c3c7364ed9961e3b62795cc9b1e5532ae6558d2c9cf72c3c73d4e7d961e39f25b6cb0f16d939c65878e709a7f34fc7974eaf961e3aba7d2cb0f1ae535866558d609acf32ac6b34bbb97763fea6d0cffb1b1a410c69a4b0b95562abc7cb506793ba419a587d075161e3fec585859514b234846d08fa51b962dac6bb8dbb213a41340bc8d8c961f319c5878b0b0b2a29646908da113ea2c3466e8afd1f4a372c6578e451b0137262fd8d4896172c2c6bb8dc91bbe2b046dd8ba103023c92585ccab1ff62c2c5608c6b1b923e947ea89ed18ca37b40e58c4918ba2c3c6f18b0d13e233645db8dcb1b4234845b58d771b7642748268d79130628f481c8ffb1aee37246ef8b6916ca2dac6dd909d17762cdc822864716163e947ea8cf508522c3c6f18b0d13e233645db8ba1166635dc16d8f24a0733cf465e817b14d22c8c6b38bc91b1a2ed41c89039180e3d3259bcb0b1b923e947ea8d771b7635e41488d45166e360c67a84291bbe2c3c6f18b0d13e233645db8ba10b4a2b6c79187b716660b6c7924b339b92377c62e8e2b07ba389259bc6d7197237246ef8b371666222c1508d2e9b9335dc6dd8dc91ff62da45b28b6b1aee36ec84e8bbb168641145608fa516163f546248c5d161e378c58689f119b22edc6a28ba11e4a23943f98f3d0dae32e45828d8318463fec6bb8d7916d636ec84e904d19c239746c64b05966e2ccc6148c57026238ca5a1cfa516163f545008d79168635dc6e48dba9e6f2e3479b5073989631548394b0b9ff635dc6a28b6b1b7642745dd85a516d22d945858b051e46417c5dc9017203a39746ef8ffb195636ec6bb85a51e461a4c5b28b6916d642745dd90171a422b046bc881f13061bfc50a8bd317862c8c6b38bb5098e3d3c2de8df897873fec6bb8dbb174242742d28f2316ca2da45b58bbb202e40746bc881f17a63c946468a15178641146458ac11df21a4c6a089150dfe28f459c8b35161e2c3462e8f3b0dae0d7c7568cbf135e0b6c3f989ef13e2363c76d846f1aaa319c6fc8c5f1a962df4841883700a628dc6ff86431d392ee67fd8dbb1aee2dac84e904d1b193be66bc89831806310c5da84c71ea1417e6558b0b14de359a582cffb16d635dc6dd909d209a2c1453e8d8c960b3fec5828d7715822dac6dd909d209a2cd45998b0f161a363482f8ef9135e19046ef84c3113e28045dc87b71c99417e7fd8d7720be377c1118b6b1b7642748268d8d160a2eec5b48b65166a2ccc0bc889f1c9a125c8228bc31ff62dac6bb8dbb213a2eec5b48b65166a2ccc6db8f81208a125c55e8e4ca0bf3fec5b58d771b7642748268d8d161634845dd8e5d065236dc82f88f517693e065b48b651f01)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3fac20d8a011efa308c5c58e611b7a27ec2e182db0b42388a7add075189a2d5c6298b37076e345c7ad850f1fd6395420d8c850c8e04c48248fce956336ec6358b85170231fc1d98a991bc23dec22d87770b6e365c79188f5166e0edc6a085d11561354650c8a011b0a2fe47be4db79a2a42146db4db3a0ea0ecc54c8b37076e35046a2859514b234847998e5b1faa16fc3bb892f00e235345de8de318363dbc50089af17fe2b5268bcb571ed92e265c28b8117123dea5f5cbeb1d65397e2e18d6e9a472e145c08f7b1b2e30445678f4d1a461dda63dccb105d2372a6eac0fb1ba931665ab85fb18b139be6dd8b85170231fc59b83b71bc22b846028c1d18362e2c689892116a63522570cec31c4225647b94cbb97ce27c47ea8e670c1a24bc7668a171b092d363cf8de299bf337c71e4d1b849e2cb2735cd15173342147e1501b970a2e047bd86170b522ea26e4cb5518aa37224fbcb8511ca35ba695caf715f63aca73cccf51cf1369654a8c1b0eee388478d80709c972cdc1db8b8517023dec2718c1b1846342c0988b8a942741d459a8a6d166e0edc6a08d450b2a29646908eef1de637e481e8a13152d2b3e43a8de2957b11f46f14f81a0ea2cdc1db8d411a8a165452c8d211e66396c7ea82ed040e2b526eaca951ab12a6e54d8c1f181a2e145c08f7b1b2e11f46ea4db79e623f0c6a5ccb12061317e68a8fc2966b41d459b83b71a8235142ca8a591a42116459cc3db152d3b8e83a8d2f166e0edc6a08d450b2a29646908dcb178a3af45818ee29df32e145e1c1811add40762a48ba8977341d459b83b71a8235142ca8a591a423ccc72d8fd50ace190456a505f9612394c5db4e5d856640f2765cf6f0df9337e60d8de293f741d44fd8cdf210e3b2a582c52f152a378a5a1c1151bc534be83a8b09160e3b8a6e9c7130eea361a6f8c2dd201d2cce5ef82472081320e5a08f249cc7331c7314ff59fea36ea663cdbb155a3fd26f1cdbb170a378c6f08d129a8f41d45598a8914b2398c6a34b37970a399c64d50399ee2361280fcd631e6232c480f903115b12ffe5138a2d152d299683a8cab1fc22c3464d8d479a8e16525ddc6b317022eea7b3d0751cfd3a2624584171f853ebe7d78dba9bcb2ab45078de4a02340446dd4e8ba0ea35125e2d0471b952ac683a8a991cfe3cd453b845b02f23ce46e54aad8d662ab45588bc516c62d9c7464a0f8d66366c7d28bc516c62d9c5294eeb9b1a39145e28fa49d7b2c1c5808d299a52411a66ed0751abe3ec46764ab9955e2ae481bcb8517523dea554cf4f20ea2b342348aa9182a40dc4c182ff09522e147ea8cdd1e4236341db8a9901da35040ea88471a8a425c2ca8be717f6296475e8d211d2940de6dd8acd08d22abc5548c15206e2e745fb8bf317ea30447758a0f1452410450d8e8b1d0e36343bc89311d2239147bc8f231d1216547b38a59155e2aa459e8ca91a6a2da44df8bac9ecf344c7b38f2519162d046548b691a69283e40f8ab1141e299450c884701da3a546908a591d121652507ca0f15323a445058f771d0227c46b38e94941f36ec5588e451d123c942ca8b3b14b2344c69090791d2a283c7bb89f11d013bae83a8bf315522ac45c28fd519ba36341db8a991a8235142ca8a591a423a2c5608a371d063a042d18f7f01da211c7754ef193e227bc55882b3048e3a0251ecdbb15322a747228d12a03f358c8268f3116122c1c6588eca952f3e2c8188bb11b1242165848b071d9533e6245841719f13a2683a8ab11c8a3e941db8d411a893a564d78f8b19ee40c467c4e8b95322fd450d8e8b1ee2183474a8e889d17286c54c8bf517e63bac77a8e8b0b463a560ea80ec9ebf3d7c74a4f1d982a05140a18d4d170a1f145c08f7b1faa3c748428f5f152e363453d8d971532407c7a78bf308d2361450d8a3c952f05145c28a97191636346a681451faa42147af8b8517023dec0388ef10286305453d8d97153214bc4238bfe952f2a5c50d8145170a36346a681451faa42147af8b8517023bc40a18c1514f62a645ffce9917d2361254bcdbb028a138c5c28b811ef63c7455c8ba91bc22a5c7918b691a16304476f8d4d0f8a28f45228f4d14f6363254bc2b3048e28f25b4cc4d18a62d5c1278453165a143c1798e16a10b05145c28b811ef642146cb8d8ca10b3c746a687c501f629b46338f4e9e3b05145c28b811cce22746df8f1d210a2da46a687c5028a2e145c08e67113a36fc78e8abf18ce40f2842c5d714793c765b48a6d028a2e145c08e67113a36fc7bd8d4d0f8a3c748428a3d10ae33a46c68d97152e3a8a530ccb11b9542160a28b851702399c44e8dbf210a05145c28b811ef629845ff8d971b1942166c68145170a2e047bd8d4d0f8a3bc46cb8a97210a407a5ffcd4d0f8a05145c28b811cce22746df8b6914da33a47788bfe99d32fdc55d8f4c94c305145c28b81147e399c5b4889d1b7e3bc460a868b064a0e447b98a61183e3a62530cef102863b0c5308ea6947b41d40a28b851cce326c1db8d411a8a165452c8d211faa22745608ecc96d331940a28b851702399c44e8dbf1ef631fc2718ef1153e2da451e8edf1a1633a46088c1920722ffc6438779166e331c2698f671d31331e6dd8145170a399c64d83b71cc22e2c6f08f23166e331c6a08f1d114201246be8e430542320c3158e211916) (ReplayFast.packedGroup 6 0x2b042548a6d182a3dec7ea8e6709c6342c76f901d18222dac7ef885718fe3a547428c9f17ce288460c89ff180130762e8895d178940765c28b811ef6138c6858edf1e5d36965c28b811ef636946cb8d8c9af30bcc5c28b811ef635e480e8c349b4b12a46338db2a0133c2c44c4db394da2e145c08f7b09c63d447a78fb701f631fc64f4bdd970a2e047338963048e3d4a64cca6d170a2e047bd87291686365c582505b9d5632e482d4b4d89c62e145c08f7b19be31fc64f8c19153e2d344dd86431d4637ec6f14cdf970a36346facb4d1bea337c5a686fd15c2378a66fccdf17ee37d439485bf15322d3464c8de3158e067c7b7892f19c537d639485bf153237d45a68b851bc218547918de31836067c7b7892f0a5e29ec47a8bb9966e0edc6a08d451a3242526facb4d170a363454c8b49125e2b846f14b4994e22d22570ca9d15c136de59b83b71a8239fc79c8db69edb316c41e8f6c9ab32e145c08c7f1bc22a646ac8df51e462ee45c28b8118fe37846fa8f23153235645ee8c77170a2e0463f84e31ef62fbc6858df515320ecc2df877700e23c6c78c892f0c1a36cc8048da51bc536ce5c28b8118fe138c7bd8bef1a162a641d985bf0eee24bc6d98b37076e35046a2859514b230745c28b8118fe3f5454c83b309c63dec5f78d0b0b7e1ddc3068b37076e35046a2859514b234845608e671d9a251463b8df500e23c6c78c8ee9125e3be45d28945166e0edc6a08d450b2a29646908f331cb63f5456486391bc6306c7b78e3d06e227747218ad505c6066c6338e8e983b407c4d78ea91bc52f767308d070e821ec47b54bb9966e0edc6a088f51a0e3ce46be8bb90ba2372a570cc1b033e3dba66fc5bf19bd2ee64fa8bb8a01329fc8048b85170218e46f18c1b1ede38f457089dd17ba390a754cc1b06e23dba5d2cb85170231fc2df8a990eee01c478d90091e4224bc3068b37076e37846d28c991c422e947548dd3190a2fe460e83d10e1639bc5c58deb1b220be4490855718ba38aa6faca99170a2e0463f83b309c63dec5f78d0b0b7e1ddc0388f1b125e18346d98c51166e0edc6a08d450b2a29646908fd51cce37d42db8b85170231fc2718f7b17de342c2df8a9907661ddc0388f1b20123c84162892f0c1a29fc4b18ab115c2306c6f14df595823b344a286031bea256431c8f731bc635bc60d8f6f1c7a31cc1b8819f13ba32144d78cdd1afa407c7308c4913263be46f58b8b08f6316c6148e2b1eea10a2558cba5147e2b246ff500997d2378a511cb37076e35046238c4b1cfe3cd2667cc4b166e0edc6a08b850daa001c2878d1d199e3b846928d2f195a345473f8b2314463d1463784e11add349636a8d1d170a2c446b74d138daa34745918c5d1e75397e5c28e5e97df2e145c08c7f153235646d98b37076e35045f789f71e6a344c73f4bef9b662fbc6268c6518a62e145c08c7f1532356459b83b71a8237846928b57189a314c3238e170daa35ec68e850f1eda2e146b78319166e0edc6a08d450b2a296480489931e7a2d447155009a03e056c8044d259a4a2a645c28b8118fe2cdc1db8d411bc2334c6af8e611afa1ca45e6892f1e420b145588c8505e601340988f231bd62e2c27280e5167d349668a8f351e6232c44fa8dbb1a0e35f43948bcd0c1a24bc0388f211d923ae478682c51772372c5978d1d0daa349470b4d13966e0edc6a08d450b2a29646b18dba9a4b0bcc0988f2309ca34926ddc5631a8534967988cb116ca2cdc1db8e611a4a2e2a558cab1189a314c59b83b7170a378470b850f16ae345c18c86071b9e2e2c6e98c231edd356607d8d58956331346298b85166e0edc6a08d450b2a29646398ab11b7641d46398c4d18a62cdc1db8d41170a37841b885071a262d4c5d58dcf13ee1a8c79a8d7d1fcd2ac64d78cdd203e39844fb8ab118e631346298b37076e2e146f0819f120e374c5c58b531c952ac66be86471326385c36a8d1d1af63cf47158b511add392e0988dce9f3f3e7c6dd4f91a0ea3e427b5d0751ed535c683a8d709e4f3c9c6dd4f39a0ea3ce273fd0751cfd2e4e83a8b92a10f41d48434df3a0ea37ca6d7d0751b5d41c683a90709fef41d47fb4feba0ea3faa7f2d0751fc9340e6818dba9bd341d46f44f239e4636ea6a2d0751a8939de83a8e76993b41d464e4eb5a0ea3ad2782d0751e092d1e83a8b469cd341d47344dd39a2636ea612d0751849377e83a8dde9d5b41d47564d5fa0ea357a683d0751a0d2eae59b83b70c8e04c45d54befa0ea36cc5c28b8118fe0ecc54c8b37076e3504649901b16e61ddc03885a31de6325c6838e7f1e72398468a8f3516ca314c6288c5d14022fba692ca01143227b424884cb1a4a1dbc6ff8e0d1ba614cc6f64bef93ee31345c28b37076e378c6b78f7d17de308c7258b8b18523dd448f8477000e38cc71c846f1b4d3dd66158c3b15f63dd26d9cdbb20ea2a645c28b8118fe2cdc1db8d411a8a37847bd84e31b66342c6298ab10c1a24bc0388f211d8e3aec6a682c520ee2ef46f18d6f1baa3d6c629824f08a6345c2878d789eb73c8c27285b7189a3d6c80d8b731a0e346479c8e611a023ef43ca841b140235f47be86470b86308c71c8cb717153d6e83a8c4d18a62e145c08c7f166e0edc7ad8c870632181c5ec8b37190a013470680e5150a3ca44ee8c7897b3395436a80071af6)) (q (ReplayFast.packedGroup 6 0x41642718b8517023dec5678d0b174a2cdc1db8ccf1cc22e2c6c88c57110234dc78588991ff141666838d251cc234dc62b8b8a9c033c8c2db86431bc635bc60f8a930a923a846728ec90756364c2658a1b14323b344d78cdd1c0236dc7308d7d190a185c5c58d9109b630d443990590da9421e6839087031e372a801cb37076e3f3c76f8b850dda35bc2a490031e16226475c8e61171636444408ff89d73333c68350039dbe2cdc1db8d41186a397c6de8d7d1716341c6228c571ca92f3e61a8a578a9235ba752d029125e29c454c852f1bc6307c7608ea513aa3df282ccd7b20b1333e3d887411ed5297e20f8a5ea0532e146f090291e4623d46674ec598323afa760ca71153207542974ab582f63cf2667cb851dbe2cdc1db8d411cfe34546f09029199e3c8a692cd07166e0edc6a08abd16863492667c88312ba3f0a69bcba5166e0edc6a08c8b168634dc70b4bef94e23b7c6018a23157a2fba692cd251af9299676f8b37076e35045c287410f623dac5328ccf1af9317e4ae8b37076e350447a88831cfe317a692cb37076e35046db8e7f1a4a3cd27e7c4970dd23f3a814cb851702399c81484e5070e2ad2814ca710b6e3f545608e672052258c7608a99170a2e043218ab51fd2168c77783b30c1a3b1452b8ac11faa399c5e7900294af28ec76f8b37076e35046a2859514b2348452b8bc51b9618f479c4a57966e0edc6a08d4504e634641748faa9d8b3b144a28ac1166e0edc6a08d450b2a29646908f331cb63f5452b8a1915aa0b8c50381daa053319c6f185b71532399c5c28b8120522ad47f48f21058a168c2718f7b193e3ae475b8a7115823f546ff86030ede3b046c98a1b099633bc5498bf51ab140a654c8ebf183e378a6cbcd5f19a5291e6ab8e469c0338045238e0c96eb385c5ba8e389dbf2e145c08f7b1cce29b476f8d9720522f7417f8ef31e42363454c85b71fd214bc55a8de315223f4a5eecb8517023dec6cb90291dbe2b047ea8e671cba2f747604d97970a37847918d8d170a2e047bd8d9719313db67b6850e9df32cdc1db8d411a8a165452c8ef9203d2b0659b83b71a8235142ca8a591a42289c5604c999dbe29b45c28b81166e0edc6a08d450b2a29646908f7b1faa399c2718a991932168c7908ef3203a29b478e8b37076e35046a2859514b234847998e5b1faa2b247058ac91932168c7798a991dbe29b460a8b37076e35046a2859514b22f9c50c8d851ede29b478e8c0d157a3c047a64f6f9ac63dbc7988a2512ba2ec27b7cc990b463bcc4f88fd51dbe399c7608bdf17ce30547b78ac90c1a2e145c08fdf1ee63b0c7ea89f11cce3b0459b83b71a8235142ca8a59181a358c8268f31196208146e54ec3992e3b0c55a8c1f1bc5382e4d78bff203e382c56a501d9a1640745b58857156a306475185d715823b02564cc990b463bcc76f8fd51cce2b244d789f118ce40f46d98ec0966b114c68b4f6f94da3b7c5f38a99182a28646c289f11faa399c0bc8f6f07b611647604f6f9de63bbc5368f6f1bf12b2664c85a31de62a6476f8a6d182a2b245f38a191b0a3be40bc8b351ede284a564c9f7174a2b247714f6f8aa63d3a77cc9f7174a3b8e6bc86d5000e34745978ee299332a6476f8a6d170a2e0459b83b71a8235142ca8a591a423ccc72d8f7b1faa138c64c8ef919322a645368b8517022cdc1db8d411a8a165452c8f7b09c63dbc55c80fb0766348c3bb80ed1a16322c55e817918a636946b18f3119623a246e54f6f94023b7c7338b8517022ad464c906114da3dbc5c28b811ef6399c55a8d111532378c6b78a911d7e321c20f8b0509c62e145c08f7b159e342c2a48ba5157a322c59b83b71a8232347748eff174a2cdc1db8497113e30d42878f0b1a4a3aac65c889913f634cc5e38e4c9dff35f46de89fb1b222e2c3f987ed1102024c3748eff04463932774cba5166e0edc6a08d450b2a296480f8d751abe39846be8d911716125c44f82db11023fe46b29058960b07540764ef9935e33745ff8e611afa2b545648e3d203e3be454c8edf14da2e145c08e67159e2c145a48de3156a307c75f88111edd3be677c8d0b15363ba271ecf1d1c17303455e8bbc95933f545c28b81166e0edc6a08d450b2a29646908f331cb626bc5ff8ad514da3dec50a8179166a15745648a991c152b2637a8df895372cdc1db8b8517023dec2718c0518ae314c5c58c9f083e3afa6d2cb37076e35047748d7d1abe421c6698dcb1a2a3a22774cc4b174a125c70b86d5000e349468e8ee30cde2c9479d4f6f95323b7c6f18c1f1edd3b7e5368f1d166e0edc6a08b85170237847bd84e3125e3b7c6c68a991b2e3264774892f170a2e047bd8d8d1b2e418454c8b37076e35046a2859514b234846d28ac1095229b47ea8e671cba16dc7f48e95146e14bc74e8de314321b7c3278a930c86364c2654ee99e462e947748c8b1cbe27dc3bb8d7d0766357c66e8de318fe35d41b88c9f181a2e7c4a78a9a9dd312a45c28b811ef636346cb8ee918ce40f2774c92f170a363464c8b37076e35045c08da51b0e34546698d5f1afa35142ca8a591a422a5c7bd8d9720c239846c8811309523f7c6738edf02b6191c7744ba5970a2e047bd82bb049e2ea26bccb851af235ba774cb8509b638946b780bf1e16380a76fcb8517022cdc1db8d411a8a165452c8d211b4a) (ReplayFast.packedGroup 6 0x2a842488e091b5a14cc46f8c731afa37ac4c98aaf19ea395c2148c551c5611ec8084aaf965e32f46e58a6903f62dc27b2cffd1eca34545d48a891cc60edc6a08aaf15562a3c5dd8d471bc61bfc6298c55193e40446528549057630d436a8d1d165e372c6c08a15184205e42b3907d1afa3d9c5918cbc9ecb3d945978dcb1efa34545d48c4d1512398c1db8d411a8a16546a38de30cc22a9c4c98cbd19e23cf45918ce718d239fc6c08c07001638727bec5671af92f065c58c5718523fbc36b8d1d0daa2fae70b8e3916ea2db46288b7317d60b3c82d4fef9a2a2ea46a38d211512398c1db8d411bc61bfc5978dcb142a344c2ae8a6f0ace35f465e8b231cfe308482981791bf1344e6a38d8096e328543ba90989caf2a3c36b8d1d19ea1b542148e171c722dd47158b4f16da40445b88e569bd33a944d78ba9189a31e47308a8f1a8e34847998e5b1512398c1db8de31962411c7e48f311bd234bc68a835f034e2cbc5cb8d1318ae314c62a8b8b1cfa404481285491fde3ff2689ca891cc60edc6a08a8f1bc6385c5ba8e8d1cfa39fc12783db1fb93a966a38d211512378c75290471f92319c4418fdc9d4b3a9468a8d131512398c1db8c791cc2397c5c58c291d4a34546a38de318ce41046c08c671432351c6908a891bc61bfc5e08c89189a2b4456988bb1efa3b6445d8cd3143239845448e63076e35046a28de313061bfc1028dcb0c822c6c6be4ed99a6e3b6468e81eb1c622b9c7c78d0d1c292f0654b8bc11512398c1db8d411bc6260c1398e7f10ae33246104bc19782372a689cffd18f231745f38ba9189a2a2473183b71a8235142ca8a8f1bc623d42e88e7f1b96305474b8641180e35f46898ce69fbb41047934e4f9512378c1488aa5154200443a38e4e9d8f15247f7c2bb1869344e67886d71a3a3d9436a8c5318aa2db480882bb1c0533c65d48f3d09c2227c67890109ecb2a3c36b8d1d0daa385c5ba824f16d92ea647289bf2021397e5448de305222a9455080110922393a7beca891cc60edc6a08d450b2a2a3c6f189830fce05c468e8b931e763cf4591817b1cfe3e346734ea59512378c56c8fc311063c9c8208713040a372a63cca891bc6357c7d88cd319da345463c8d071d4a28647be8a891bc61bfc51c82e912ba361c6e58f2711b241f27becf6b15b22ccc4418ffc99cb19046e54ea59abe425263ccd5f19a634546dd4e8d951e2eec5578aab0c2e16a47464b87955e2aac5478bbb170e314c62a8c9f202232942a48c7918692e1e70b8c79990a39845448e63076e35046f18291154a0bcc32381311e4e35f45c58907092231e2610ca891e4a391459d8dd29b472e044c18da29a4b366c7d24da59882041470c4de996122c1c6f44aed96122c1c6124af195e22bb47584d3795a22b4c7364d799682317e7318bef941e35ba6f2cb371cc62a2482b8d771bca366c7bd8f991f493b7e4f68f3119622d925cbc9af16122c1c5cb4a659e623a245304e018b861a8c6f28d6ea05329645c081451a2a358c83b8ce69a772e044c18d3aa11f301c0f4908e97032e146c68b8517023dec2718a99205224bc7008c7f14ca2e145c08e0118fe40a44978a991dbe37845f78bcd0b6e317c7914a659a162b3c5a44bef9c022e145c08c7f1bc2322c5f78c9309ca3c8c5328d7897df2d0c55e8c8b1c022fbc6298b85170231fc1d99029125e29c454c8de101da2f4c0bc8f2314ca34dc6af8da51ae929965d28b43157a38045b08edf14ca3492700d029125e29c454c8edf15822e145c08b37076e35046a2859514b234847998e5b1bc23dec7ea84e3193e380420f8c21170e1a745678ea4970f342c5c38edf19ca3df459b83b71a8235f444f8b37076e35047be8d7d1cbe125c7308b8517023dec5d49029125e29c454c8edf1a8a16547b28b37076e35047be8d7d1cbe125c5d28b8517023dec5d48d13170a2e047bd8ba91102397c24b8ba50daa3c2c6bd88991fde35bc4398e229a2730d42a48d6e9ecb364442f86ed08b62af45118f651a4a1ec468987411619339668387b10e823daa5c3cf230b6e2e1c1c386ed1d4a3a846728de31ade322c55e8b431d8e3b241d589191526288c6c98fdd09962f8c50a89af19ba36dc80f8e611afa264c7c18d910c8e136c8158dda9ecb2e945c28a5718693df62718b8517023dec64f8e011842107c814892f028629c454c8ac1166e0edc6a08d450b2a29646908f331cb63f543948b43120e116c3768de31efa3d946fd899b093a3b1c2fa8d931fa2132c5fa8be3142a26bc56a8bbd1df138062718b8517023dec64f8ba9205224bc5388a99166e0edc6f08fd51c02324c1c38abb157e1a747918d0b2006324c59b83b7170a322c5a18fcf179e2cdc1db8b431f9e3b7c55e8a23191635046a2859514b21b546928d7b199e39846be8b8b113e344c1508adf203d400e801872908b61bb46f18d6f033e3df44cd849d1b26132c50c8cdd189a0bcc7308b8b1b22315c29488810fda39548048e4ca00729c4814892f1532400c22d885f02f22cdc1db8fcf1dbe350462690871cc235f45c58d911cbe315c4408e171e1622647fc4e0189c62e145c08f7b193e3a945a19029125e41842718b8517023dec64f8ba908ca2a6476f8ac1166e0edc6a08de11faa399c6458acf1a16380455e84e3170a2e047bd8acf1a16288c59b83b71f9e))) (q (q (ReplayFast.packedGroup 6 0x3a92559ca891bc6260c5478bbb143a2c2c60880f1148a3d347a88a99182a351c690881f156627d45798dcb142a05e41ed80ed1d2a361c7418be71b0221b45334a059512398c1db8d411a8a39fc68c8f391a2a2d945028d01201a34545b28be7151e2eec50e8b0b1512378c6098d8b1a2a289456c8a8f177628745858c131512378c1b08aa31542308404a8e071c421f8c4ae8ffc9b17298c6c3500d9e6a2c9461e8dcb143240346c78b64a01b361c633900c94c729fc5ef8e96940b34545b28be7151e2eec50e8b0b1512378c6058a05151e2eec50e8b0b181634545318a7f1b0e362c8068d7518124252502c9ff1d2d40365448de30dfe2c946108cff201a372a553c8bb0fe63cf2522ca451ea131e662681311c2d287650e89ff18f128265978bc49a973cc46a58ad8943b31e45fa8a1d16ea28245448e63076e35046a285951dbe34545538ce6940f2a2473183b71a8235142ca8ebd1a8e34847fb8ead1606411a553ca891bc619845538aa3140a281a5bacd471a423ccc72d8a891cc60edc6a08b74941331e450e8d471a423ccc72d8a891cc60edc6a08a09154a32b45f54aa5954a2f945048d471a4231e46cb8a97145e28747998e5b1512398c1db8d711cc22e2c5f18ad51dbe35046a285951752407c5fa8de31306324c7468fab14e6291481f4aa5954a33b46208e17186a31548084beb93fe2dd656a8f911f7929165228f4c975328246768c4118f22fd46a38d211512378c4c18ba916ea34745f58b0d1bb2365c6498e8d1e4e2a5c7d582b31ea229ec6104b759752282463c8a1d1a8e34847998e5b1512398c1db8d411a8a16545978be51b2e2dd45048aa5188231e45fa8a1d1a8e34847998e5b1512398c1db8de31306365c54b8a2f1ae239845c58be315aa2e1c76f8e8d1b0242447d54b75952e372c51d90471d7a2c0c79bccd9176d2f965528ced188231e45f28a8f18ae3cdc70b8b751c720a6c4378e7b059e369c5b98e32941331e44ff89ae995b31e45fa8a891cc60edc6a08d450b2a351c6f1814519162ea4610901f14ee2ef2552cc79154a27fc4d74aa58a1e2a946a38d8119593fbe0928e30954b001c63c8aa513fe3faa552c0071a621b5468e8ced188231e45448e63076e35046a285951a8e34844f68edf135e34545768fe519a635c48238e61154a351c69086d513da26bc5768fe5208e35c476f8d1d1512398c1db8d411a8a16541398ea51fde081c80f4aa59a322a947f7901e954b29b44f68bf517ca2a246f185f11306398c5518aa51412317450282071c623a94633803b0ba23d446f58f271aae1ea47284f3798ae33b46208e391e6e40463ca901099db31e40988d9715120bcc793804d0262321463c8a1d1a8e34847998e5b1cc60edc6f185f115462a946768deb17162f8c6ae8e9499db31e47308d5f1f6227fc6764d97943a351c6908f331cb62a2473183b714522f7c5f08ad517163b7c7308d971a29301e58c8f449bb32a3c15d824f1cf538261ea8d1697333cc465890311731387e3038d169f572a2473183b71a82351468c8f3920623eaa503ca071c3d3a966a38d211e66396c5cb8bc4961b347467a8b0c98f331e47308d471a423ccc72d8a891cc60edc6a08de30be20a445518aa515423a94642804d05e6191c0988deb1e4e35f45c58e091bb20bbc1ab89af1d2a2ffc6aeca2f08a22b541b78d5c9d4b3a9457f8c0718f23a9464a9031135e31746138c4d1512398c1db8d4117522b9c63c8ea5192a40c44d78e611512398c1db8beb1716397c67b4ae79e7a2cbc57387f31b9638c4808864102e237246be4c07980e31e47528c95206226bc62e8c27189a39845448e63076e35046f185f115462a946318c791d4a325481889af1512398c1db8d411eca3d9c6be864105d2372a631ce31162625746318ae9131e3c9c6f58e5f08a22e2c6ae8c572016416c6be82f91ece0a847154c079b8a18f45e04f6586463c2c0b887e718f23a9464a9031135e309c6268e611512398c1db895d1e4e397c5c58c5712523cdc82d8f651c7132567528a3916022c0c6a38d211e66396c5448e63076e35046f186ff19623e447c58f31145a32546588f311a2a2a2473183b71a8235142ca8ea50c7a3ce45f38de3182a3a5c6038ce717822ea44ae8f2718ce28e46a38d211f16309c6278c4d18f239844c18aa718ba397c5c58c571a263dd481e8007192637a264ac9af192a2bf475686d70c7a3ce45e08ba9165e394c0fd8a1508b229e46fc88d919ef25747fe4b0d8daa37a2752cd471a423a945868cb1208e3cc42b18bc0961b2c3467b8ea50ac62f0456c8c4d040a363c6e54bc19a8e2a2473183b71a8234546b18bc11cfd3d9623790109ecf1a8c2e19010961b3a945448e63076e35046a285951f862c3468a8bc11ece3a945448e63076e35046a28595161a09cc5218dca978329445448de3182a303474b4a439f7e081c1768dc09b172a246f18661154e2a8c5218d8a981330245448de30cc22a9c55188ef0f1e2e6a6f4ca8f1c2e30d462981051cf92fae68e86d50dae2ea46158c4d151e315c6148bea9d4b2ea46158c4d18f239845478a891cc60edc7528de919ee2d947de8bc11d4a37a45b28fbd1752313463c8d471a422a2473183b71a823d945448de318ce35fa7b2ce951eca2ea46268c791cc22a2473183b71a82378c14886ff154a) (ReplayFast.packedGroup 6 0x26bc6fe841b1e6a334c6af8e6118ba32145b18b67143a3e7c5dd9045189a298c6bc83b716b22d745c5900b18523ca40b84dfd96c62d9c50e8f9f1776411452689af0a0e313453183f3206e24540688d79076e37f462e841b18ea3cd46698d5f1cc22e2c61481311bd62d6c5ae898f1c5a42047184deb9bd6403c54e8f63183e327c65280e518ce3842520cb8b185231345ad8b5916ba04c471c850f1e5332e46ee83191c6d2eee5b18b67206e415c8074a4d943a3e7c52688bb18922d8c5b38f7b1af22d6c5ae8bbb1916320c80b8b7f1e5229041978c7b1cc237ac805898f0fce233468e8d6b1e7e2bac7164c7b9abe4252520ca1d1f3e2eec6458b6316ce320c80b89af206e207c54c83f319c6141c48a900f1ec6307c64f8ca51596319c7084f2994c628747cf8d79190a01340988a411e512eee50e8f9f149a22ec6248a631af22d6c5ac8f3b1a3a1b5471c8e19190a01340988c931e5229045dd8c82948326bc6bc83b7171639846af8cd31a2a3cc428383f316c62d9c81b89150c82403c54e8f63183e327c65280e5148231ec56c4a4d87e62d8c5b39037103e29a46418a99202e2eec2974a63a01e2d8c5b390371746320a504cc4d16b62d6471c86d51a3a3f945768a0899cb3a547c58ce4943b2d8c5b39037143a0bcc8229057201d28765b18b67206e28748229057201d2ce65b18b67208a40dc4c18b2b182229e45028a451671287650e89af1af20edc6a08c4d0ba2298c36a80071fca2bb47f58d450b2a296469085671789298e6bc83b71a822d8c5b39037103e2d6c5ac8e391b3e322c649867b19062a643948ca70a5e29f47458dcb1a323ec2585cfff190528766bc83b71a8235142ca8a591a42190460ec88318392eee08a900e994f2d8c5b39037103e2a6453d8ca70a5e2b0c836c1df14052cae5b18b67208a2cac8364c2199ce39fc1ed8d3a948338445208e0c9407329464f4b758632345a6bbcb811306347c69a8b6b1949346e7fd8f991a362aca7d3cd450b293f8e5b08b67195140ce5c0881f206537366be8d5e9ef737347bd4a5394a63dea5d0ca8917423f8c21e8a86974319445d084e31f4e34f263fca8918fd41b68368f7a9b432a246d0507fa0fe3dea5bfcf7b15122dfa7caca891f2941168228f7a95af2a2456b5065a0ca3dea821ca89208540665449018a02f405c7bd4ca9951232a26e8cdd11ef5327e64f8f7a9d332a2474c4a8b95122a2a767ca891d9d3bb65448eec9a3f2a2468f4a219512288274dca891d353a765448e9c9b7f2a246df4f979f2e3dea685cd0b1ef534d65448d34947b28f46bb4a8f98a62d5c2298f58940b304453c8f509f9b180c7e687e11c21351e2eb904f9832413a6bbc5b71fd13e667bd8f991aee366c7d2509d9ff63f6484e4ab395123f8a7bdca890d663dea81bd03715132a245598d471a42158c139863d17892a265448ab311ea3c9c6a38d21140a2ffc5478b751bc61bfc6338a031842426650a9098984329f46104a8f956631145028a8f1776351c5448a1d1616298c6c78c2114fa348454b8a111bc6207c48a86ff18ce23d4793884f0d2637e45268e11153205dc2974a63940a351c6908a63152e352c5088c2102f22a246a38de30dfe319c8028d8094c72f9c5448a631bc528164d782ed0c8228145598a8f1512398c1db8d411a8e31146c78ad91a2a358c6698b231abe35f46d785631a6d281631e8ab39512398c1db8d41156639fc79c8d1516ca27fc5448e63076e35045478bbb15663ce473f8d1516ca341c7308d451a32281450e8b0b1bc63a5c6018c1318163cd46808fab144a371484284bd117605ec5d78d1d0fce393c5c58c291c6208346338fdc9f572a2473183b71a8235145598d19151e2eec50e8b0b1d2e39fc68a8f311762300c6138c0b1a023eac3358c131e6a22ec0bd8a05175e34743f3895d1e4e3ce41748dcb1c622d946838e611bc60a4456d8b8b111619046be4e9798422a2473183b71a822acc79c8e7f1a2a2d945f38de31d2e29fc5448e63076e35045478bbb156639fc68a8f31176228745858aa31bc60d845508fab1c0a381c71087e312ba3ff2702cc271566341c7308a891cc60edc6a08a8f177639fc5028a1d1616378c1b08aa31542025419c89511e6a38146be88bb189232146d787e71c6225744c78f270d3237aa559ca8f177628745858d471a422a2473183b71a82378c1b0898315462a846088ab31f62357c61080f114f638847a88a45191625447c58d7d147e2acc6588f31151e2eec50e8b0b182230545028a891bc63a5c5e08be7197a26bc50386d69d4b33d42148e289567351c5598b651d4a29b46c04ea5951e2eec50e8b0b18222a246f18983184203c46338f50956730545478bbb143a2c2c6088a891bc62f9c4ff8e9693eb019c6a44a05940a27d45028ab3151e2eec50e8b0b182229a46a38d211512378c4c18cb11e622f047528cb1151e2eec50e8b0b182229a46a38d211512378c4c18a25147e36247a8846111063ff2752cf8b148a03c461049f593ea2acc5478bbb143a2c2c6088a691512398c1db8d411a8a16546a38de3028a3a945478bbb143a2c2c6088c151512378c5f389ff1d2d3a964d78b75203e2ef404a8c2095672a3c5dd8a1d1616304460a8a691a8e34845448de313062c9461080f11ea229145598f8b147228fc1ed8e9717ce)) (q (ReplayFast.packedGroup 6 0x2ef420d8ad49eff3dfc534852f1b0233fc30685a31e423b7c73f8f711de60b1456a902d19753dfe5a68643182e2e146c6872915322cdc1db8d411a8a2e046f08fd51efe183449785a31e423dc452f8ebf1de60b145fb8bfd183e374c5b28b851b1a2b047ea8e67172240b47664b6596aa34645c28d8d15322cdc1db8fb119a635d468a8b9916ca41cc50c80671b0a2e2c53d8b669eff2e146c6872916862a6459b83b71a8235145c0852f14f6346484a5039966e0edc6a08b8115823f54733860d0b463bcc81c89631d9a3dfc5c28d8d170229ec1598aa89eff39fc67f5039970a363459b83b71a822e0481c8a7b1cfe33fa81ccf21058a168c7798b851b1a1ca459b83b71a8235142ca8a591a422e0481c8fd5170218347b8892f170a363454c8b37076e35045f38a191b0a305473f8cfea07326bc6db8aa9205a091c54b4e3d970a363459b83b71a8235142ca8a591a423ccc72d8ac11faa29dc20d89af15aa38f46db501f970a36343948b4315322cdc1db8d411a8a165452c8b811faa407c79a89af1cfe2f9c50c8a7b0a5e183481c892e969b2e145a6819f1fe93a4e50c8be717022b047ea8e671d9a3a0c7bf8e92969b138c5a68d0a9907294c7314aef964a312c4288c611e762bbc75686d69f0f3e1c714508f94f2423a5b1cb6319052d9e7308d0696c72d8c5b39017208a33ec7988cb116ca2d8c5b39037201e0dc47dd504b94fa2a648255017a02e3e7c58e8a629f3f220c7cf501794c62d8c5b3901719f625747e150179f3e405c59e4a6394c63e7c67d8d7914c625747cf4d7991063f0a531cb6316ce405c5318d79076e35046a2859514b240dc40f8a990b6e14bc5348a711b3a2eb258ecb6316ce405c59e4a6399f63cc46588b6514c62d8c5b39037052235e41db900f10ea411458e8c850c8e04c41798dbd1f3e41245c54b1d96c62d9c8078875208a2c746268dfd191633ec7988cb116ca35e41db8d41206e260c37f8b5f16b62d6471c850f14063f0c6e28c4f184e25741748eb318ce36ec7cf8dcb18561a4c5088f351bf239fc5258cc8940733ec7988cb116ca2bfc1028ad91b1e372a58ecdfd19f635e41db8d4114d229c453d8d9d1e6a36ec73f4d9d94c635e41db8d411b3a35f46af909499f735e41db8d411a8a165452c8cfb1b012cf653b8a9916c62d9c81b881f0b6e37f42974cfb9a2a33ec5b18b6714c635e41db8d4119a6357c6be8d450b2a2cf46738b1d1b3a280c8224cfb9af20edc6a08d151a8a165452c8d6319f62d742b18fbc96bb2d746348c3f14d6298c6bc83b71a82334c6af8d7d16c62d9c81b814516be2d6c5ac8b411cfe30345cf8c8b1be241143238e390daa001c7818edd1dc23d243358c6d16323d0a67dcce719f630ec5b18b67206e260c7ef906d190530ee1398e7e99f735e41db8d411a8a16546738a591a422d8c5b390371306290c67d8e7f1f1a3e7c441895d1795280e6418a0316c62d9c81b881f14e22a64807887518362e0c4ea852e963b35e41db8d4116c62d9c81b8983164639fc641906d1fbd2cf65318d79076e35046698d5f1afa264c6248c2b1cc235142ca8a591a422d8c5b3903713062d7c5ad8b59167a191c4288d9d1c722c7459186d5000e39fc6418d1d187641b479e8c27185205ec5c58a0915da414c81e8d7f152d2cf65b18b67208a2cf45b18b67208a35e41db8d41206e207c4c18b231cfe320c5958b6b194a327c807904f10ea3b0259ecb3d14c635e41db8d4119a6357c6be8e2f110641fc6a2859514b234844ae8bc5167223d473f4b3d9f3e2d8c5b39037168a327c6528b6316ce40dc40f8b3d147a320a717cc4902f638bc6668bbaa0ff298c6bc83b71a82334c6af8d7d16c62d9c81b8983164a36741398e7f14da319c83f4d9d932631245ad8b590c8e214471c8d9d1e7533ee31e8563208d37f623e900e9487290c6e54fbd9af20edc6a08d450b2a296469082730c7a411c5e2820705da3ef25aeca6b19a6357c5b18b67206e05145ae8c3f14d6298c6bc83b71a82334c6af8d7d16b62d643238dfd187e2d7c5ad86d5000e3b747708cfb177639045768fe515f242341398d79076e35046a2859514b234848238fbea11b2bb45b38f429bfb367c71c8c931916320c6fe908d1cfd2d768228c13201e0b745de8c1b05ba298c6bc83b71a8235f47308b6316ce40dc5ac8b5d20ce422c5c18b8b1fd631cc614888b20a142366418a99211937f65358b6316ce40dc40f8983028a30347a68b9f129e403c54e8776a11b2d8c5b39037103e2d6c5ac8d9f1c72324c33d8c8b1f3e42346414bbb96be2d6c3358e40a0db2d9c5b187f920d9280e5b38b630b7e1a745014a639af20edc5b38b6314c62eec8228dfd2062357c50e8e611916290250ecdfd16c62d9c50e8f9f177641146268a6307e635e41db8d411a8a165452c8d21206e207c5af8b5b16b2357c7308b8b185204c45268b6316ce2eec8228c4d206e207c5ad8b59185204c46ee8d9f19262c2a526cddd1b3e29346498c2b19062a64653852f1a3229f45948e751fca2bb41398bc4a0633ec466990311cd537765ac8b5d0a1e32e46ee83191c6d29366bc83b71a8235142ca8a59203d37f65b18b67143a3e7c6fe8b6316ce2eec8228a4d135e298c6bc83b71916106c79a8cd31abe29047304dfd9bfa405c6414dfd96c62d9c5dd9045149a) (q (ReplayFast.packedGroup 6 0x29fc60a8dbf170a36342db8acf1a163aa44fb8c4b1dbe2a645608fd51cce3bbc51b9099210629247aa8cd509c6305c64f8c7f17022d5c60a8dbf170a36342db8acf1a163aa44fb8c4b166e0edc6a08d451e420b14810901b1aa133560768ac719aa03e41628ec91e3e364c2658c871c22406c5918b2d1bad384659b83b71a8235145c08d1921292e6e2d1808701da014c5668ac715963d545cd8dff1c2212447238bdb1aae287c810901b1aa13a163c58e852042406c68c90949ef33de47af90970b46021c28685bb0dc609947538e9d1e1a03b45548ded00a62b1c5658d8f1eaa37fc7088e9319aa124472381bb180216241358e48980328846004cd58c0636fc5678edf1f9a291c66a4d519a3242527b8cbe71b7e2e146c685b715322e047ea852f0c1a24bc0388f711aa23fd2754cb851b1a2a6459b83b71a8235142ca8a591a423ccc72d8de117022b047ea8ea914a229dc55e8d4d1d522cdc1db8d411a8a165452c8d2115823e0460e4d4d9e4616dc6df852f0c1a24bc03885a31ee2353460c8bf1177a2b546a88ff498332e146c68b37076e35046a2859514b22e0453b8f79135e36045cc4a4781ae2f6c5234ea9966e0edc6a08d450b2a29645c08bac9d4f2e146c68a990c863a9c60f8de2a027138c5678d0b174a2a3a567cb851b1a2cdc1db8d411a8a165452c8b81159e29dc5d68acf166e0edc6a08d450b2a29645c090131b023732809cb37076e35046a2859514b22e046c08b98959f2e146c68acf15322cdc1db8d411a8a165452c8b81202624bc6f18ea9135e36045cc5013a02630645f88bf91f9638245c28d8d159e2a64297877713aa2b1c6f18ecb1c41404e7048b851b1a2b3c54c85a30a5e27548098de298332e0459b83b71a8235142ca8a591ef226bc6c08b989f97138c63f8c9f1f96306459b83b71a8235142ca8a591702305c7bc89af1b022e6260ccfcb09c631fc64f8c191c122e146c68acf1532168c75381d50a5d3de650c8be7170a363454c8b811faa3de477a4fcb9f963c6c59b83b71a8235142ca8a59170236046e64fcb966e0edc6a08d450b2a29645c08d81173137365c28d8d14f629f459b83b71a8235145c08df31a3242526f9cb631e6232c46e58edf166e0edc6a08b81212a37cc6e64f1b89c631fc64f8f1b166e0edc6a08d450b2a29645c08bac9e37306460b8e09170a36345678a99166e0edc6a08d450b2a29646908f331cb62e045608fd514a229dc6098f1b170a363453b8a51182e2a645c08fd5113a3f2c0a14f1b977a2e7c56a8a1913fe3d7c78d8c011c420ab45104e09970a363427185bf0d3a382276fcb37076e35046a2859514b22e046c08b37076e35046a2859514b234847998e5b15823f5476f8ad50c822e146f08e3d1b7e29947914dbf970a363427184e5070e382663f8c9e9c7b2cdc1db8d41170238f47048e3d170a36346df8a7709c6361466f8d0b14462ae45c08a69169a2cdc1db8d411a8a165452c8c451f8a36045cc4e099cfe33fa7e2c9f718a62b445698fc50dae3474704800d1cda2ee658c8f44988b2e0459b83b71a8235142ca8a59175936166c28c451c7a2e045dc4d859c7a2cdc1db8d41170236145c28d8d1b7e29dc59b83b71a8235142ca8a5917022eb45a68dbf203e138c63f8c9f170a363453e8b4315322cdc1db8d411a8a165452c8b811bc2293c5aa8dd3033e307c6fd8ea30c863c8c6c08a64949f30ac5948dbf001a2e146c68a7d14d22cdc1db8d411a8a165452c8b811b02293c7988af514c1361673f8cfea03f2e146c68a7d14d22cdc1db8d411a8a165452c8b811e8a2c646c08fc31e6202bc5304dbf970a36343948b4315322cdc1db8d411a8a165452c8b811faa399c297860d125e3dc46df84e319be342c5c2901f17022ae459b83b71a8235142ca8a591bc236142718cdf1a162e146c68a9916861ca42979039166e0edc6a08d450b2a296476689f71ac636ea766c4e319be342c5c28d8d15322d0c394852f2072311c5c08ab916ae3c841628fd50c1a3dc42d18b4d1582399c63390211d9a29fc50d896319de2fec77a4d859e462da44fb8bac9b7f36fc60b8d85135e36045cc501f9faa2cdc1db8d411a8a165452c8d211e66396c560841b091a2b52810cc530c063f346ff8c85190e40826c2cb851b1a2a645f38a191b0938f65c28d8d0e522d0c54c8de11cce138c6388c1514f614bc306892f0b463c8471e901f1bea2e146c68a9916861ca453d852f125e2b847fa4df59a1627dc6fa8ef31faa2e047b88b851b1a29ec60a8a991582399c5f98b851b1a2a6450d85d71dea2ff475f4bf39d0629145fb8bf31f9537d664f8e9b20722da47914fcb9f963afa5a6cb851b1a1ca45a18a991bc22b047ea8e6709c6324c5a68f23174a342c6fa8c7f193e2e2453d8c110a5e24bc2d18f211d8a3bcc2eb8a451d052e2659b83b7170a37845a68f231712350473f8b8119fd2d366498b851b1a1ca45a18a99166e0edc6a084e3169a2ae466f8c5116ae342c80d90391ffe14bc8258a5514b629a453d901f1e7236dc61589f71b963f1457a8cc4969b324c5c28d8d0e522d0c54c8b37076e35046a2859514b234847998e5b17022b047ea84e318fe327c60b8643169a406c7bf8b851b1a2d0c54c8b37076e35046a2859514b234847998e5b15823f5453b8fff125e01c475f8d4d17ee) (ReplayFast.packedGroup 6 0x31fc7d28eeb146b378c6b38a990e522f347318ce114ad3e267c48f85177a32aa7bdc4cf07ca3dea63fceeb04e632cc7c48c7f196626bc5158a311e5628d45198d730ace2e5a6b9cd7316062c045db902f19b131fe2b38dca9cab315c3748e54993f0e1c52b4ac189be41946074f798c2e16a47bd4ce1983e33826e6cdcd1dd5378e08a8e629ee3377c2ca4ca197c63282763c59514b23482650c41f19412e9668e86d519ea2e9473e8ec717dd27b64f68eea9ccf23645378c151f2a131c83c8f4f0aa637e24f6cffb135e284434989ed09ca0e1c52b8fa515322a1c1b88e629c432a6454383711cc527b67318ffb0d2626bc5378a951fd2303c54889ed1f4a295c7d9c6431f652a2616d8b1e9dbf0dc45c14acf8eea401262fc18118bd29fe60a8d1914fd37064ea8c0e984b26bc02c8dc118493f367cc8b6300463f8a6bbcbef151e15246414ea983be1fe452b49f79f16372a847c9f7211d412e754904a96c72d8c6bb4d0b9a163f32502c9f7140942767308acf213929164fb8a449d833aa4760507d970241f2797c9f71e5d42665c0909896933aa45a44fdf93ee3f7a775cb631dd534e65678d3899d327dc6744fa99f522cda5b5c9f716d52aa64fb8aa89faf342c7eb4e5d93ee3972599cb33166d41e683c8b369417282c59b5055a0aa2cda824cacf20912b6e5678ada97072e0c59b508ba1162cda833d067166d415e82b8b369f773eec59b4bd39d522f4a5d1cba3166d40968128b369b432d8c6d04ce199c22cda83bcedf20ed41ae4fb906a97272d8c5c950619d5241827c6c9f71f1936be5b18daea12327dc8485035970240d27cacb631f293d4e4fb8a891ea53fa67548fe895af2d8c56b504396c6410a80ccb6320313f665678fd8a07b27dc81e5005970240125a2cb45166d41068208b36a07740ec59b4d7f9afe2cda506cd0b141932a65b18ca8a03f3d8c59b4fb99f722cda7d9cfb3166d3a1e7438b369ae32e2c7304c9793ee325a5cec9f7173939f65b18e7c96db2d8c5b64e7796c639da64ecb6319393ad65b18eb49e0b2d8c7824b4796c62d1a6c8cd911cc135f66be8d709a3f2d8c68f4fa3a03e3e8a74fce9f166d3a467488b369a6b2d8c69a4bcd9d522f325cfcedf173d32ce80f8cb299432b3c6504bbd9dbe2ef2664c9f719913d464fb8f509e9f27dc7a74f4d93ee3d327a5c9f71e952e165c28e209c1b342c7064df39d5203b2607cea90a5d37fe6858dfe99c73aa46714d439d521dda6fccb811bf141d65b18a8920ea1fa282ecba120b92fbe5f78e629a1f3aa453883b30ff21dda7eaca0114322a1a7d8cb370c8e04c46ef8ba31b05357e23e8e629a8f2d8c59b8c911aee3f8c0118d469ed735045be83b70a8e3fea6adcf691ab53f6e59b8d711e463fec7939001076e415c7ed4ac39d5214bc561845a9b931a8c6e44d079a3235d25b8cb8116e139867308d719ae2341c31e8d711a0e158c7b54d719ae2357c7d88fd51b96343c6a18d5f1f623f546e5895d181e23640bc8e451e45350e56c8cd31a293f561028fd4a0372d8c7ca87811b19303e5c08aff181e35c46af8a1920fa37146698d14981f357c84a4fc7966e305453d8fc6958b39147914fd585d23daa52bcb6314ae37826dfcecf0d42386a6f3c9f71bcd2dfe5bf8ff49b6f27dc7a58f4f1822400479183350a6e3e5a6b8c9af1ae140065b18d351bc12e865158a311f15294e5b18b37153a324c52982bb1dd63fec2db8ba1183e40026e6cb371a4a3eec5bd4caf966e28444b18bdf195d27b65b1901f14323bac7d18371198d40de43a8e62961f2c3c7314bb398aa1a8c5d94a579a3e418e7f18ca494ff29fc8314fe19f4a29646908fe09cf72c0c5808eac950f407c5434b7f9ef604545bf501385e62d8c36a8ec72026093c73d501396c61b547638a8f1cf52e96629824f1c2d2e161b08b369d53207c59b4d0b922a2cda567c291166d407e21e8b3693ef260c59b4edf828a2cda5c0c6ff166f2cdc5c083b71a823b7c4fb901f09c62b3c6858ea9166e0edc6a08d450b2a29645c08b85092e2e9468e8d6f162236045cc49f79afa357c84a4ba589c62b3c685901f174a3aa44fb8b850daa404c61a8a57206d407e5c28de11e462cdc1db8d411a8a165452c8b81203e26bc6c08b9895ef2bdc57c8e30a03f317480f8b37076e35046a28b8117ce28644f687b51b9a36dc6df8b851b1a2a645c08fd5182a057c6078ac49b6f346484a49ed98ba138c5678d0b1d5227dc6258b37076e35046a2859514b22e044f68a691e7634740068db720363d1458c8d811a8527b663389ec9b9b3aa459b83b71a8235142ca8a59170237346c08df29b9b2cdc1db8d411a8a165452c8b811b022e6280fc4e3159e342c75489f7189629a46db8f3b20363474006901e9b6f2e146c68a7b1d522cdc1db8d411cfe36dc68a8dcc93db27fc50c8be713da36fc5c28d8d0b6e138c5678d0b1d52312c6358edf15322e047ea8e671ee2378c5488f791b7e2e146c685b709c62b3c6858ea913ee312c59b83b71a8235145c08ac11faa399c60a8a7f182e327c5ab8c7f1d0a138c60b8c9f18fe2e045ab8bf117da30545008a1913da31746df8b851b1a16dc5678d0b1d5227dc6258c6b1dbe2a6459b83b71a8235147868f0f1e223c4c78a8f171e3216241fe4f199e3237b47a38b9b09c6305c64f8c7f16ae))))) (q (q (q (ReplayFast.packedGroup 6 0x2a740cf8bb518963bac6f18729174629ec561901f19c2360c6078c0514ae324c3c08fa51ff632cc7c28e550dd214a46b3850f1e16345c8198899190634b45be4f53951a398a5e6ca9914f603c46074a2f945e34847c28fa51b363e845bd8a9d1a4228bc7c28fa51dd6378c3948ce114ae2f346c04a2f9f423bac6f18a9919661ca47d28bef16f6338452b8bcd1b0128a65148a2f1d293e367c68bc8992f1fe464b4b998dd22e925a5cf3b16963cfa738cad115a639c27e0cfa71e6533fe67f8a3911063f0267fce5b19fe3ccc5cc83b71ff628ac64d8f95048e258c7a98d669733396c7998d2114b216546a08d4499ff396c67f8bb51472158c7e04cff9a423cca7d3cfa71a4131966948dca9cd32bdc7348e7115d2309c7184ea5917e19cc7524fc390a234d46c64aff932632f46d5cdab163d3a967528f3a9a2b34547d04fa79f4e2962650c011194136ee80c8d8c9f4336ec7d04b699e46340c7dd90009e2f133c1f28b6c993f139464f4fa19f423c5c6a083b716d23fec57f82e91f853e8678b8d41076e3e847d28b691ff6319467f8ddf17323cc46588dcb195e27b46c38fb91a3242527f4ca990b6e3fa25b4cfa11e2e35041db8fa5173226bc5b48e89189a40046e28e629d132da478b8d41076e3e8464d8fa51e6232c47448dcb16e22e644d78d9b1cc60dc45c190671836307c6c19001156639545ab8f6c96d33c5c6a083b71f423e947228c8b1e2e35041db8fa11f4a357c81b90011b3631341798f171a820edc5d28f3119623a246e58fa119363e945b88c6519fe377c5cc8b69154e35d47548d1896d331346a083b71f422da455b9055161e360c2a48c290a52315c3748d9f0a1e3c2c65c905b113238d41008fec96d33e845b48ab296e3324c56b90011c8a40dc8254cff9e6232c467f8dcb040a0ba47e14cff973219044d74c659e2e3cc46588c651b962e646a083b717de0b6c7318fa11f4a26bc0ad8cff2002170c626864716e23fec6578ad9184e2c7c21482f91a623aac65c8e311626263c6aa8da719b6360c46f904896e325744418fc299ff2e644d783711f4235041db8fa51f76391253aca9d183e190c74f4a359a820edc64284970ade28d2632c2e9040a3f0a657cffb195e26ba5f6c9ed1b95371660d8ede9e2f3c5c7988cb11b8a3cc46588bed1d12372c4ae8c651f8537167918aff1b8a3f0c1748dcb14ea1dd467f8e7f14f22dc4525901b1e9d3c5e5f68f3119622e644d78f1718923a246e5895d1b1e2b6253acb99135e286465788d9159e361a78bca751e2d3ee63ba8a791f722dc452b8a4b066a3d3a53acbed15fe3f0c6e28b99135e28646a285951e6232c453a8aff05d23f0a53acdcb0eea23648028cff1cfe3ee46138a7514ae321419a8d0a996b12bc5928243185632d45728ae31e7e1b5c1af8cf51ed210a47588b550ce6424c64e4cb5895e2c941218ccb196a071c61687f3168d2bfe5cc89af15fe2b645ef8c6720813c5e5f68f171cfe40bc6798cff173226bc7988cb11b9628446e28e4502f2319c8024cf385d23f0a817c2051e6232c46e58b99135e2bfc56c8c491b1d31965cc89af15fe2b646248d8e9e2f2fb478b8bed1a8a16547988cb118ca32147fd83b71e6232c45cc89af205e35c40088cf3175a372c1748ad91a72308c7934c6598ca2fb46248f3119622e644d78aff15b208146c78dca98cb37147e18c2714ea0ba46e54f179e2e3cc46588c65040a3c5a632cdcb173226bc57f8ad91892363a78bcfc31b8a3cc46588b9905d2372c4d78a1119fe41f40bc8e4494eb2e6445d8c49211e339c335817b1c621f9c68e8f3d19163914754904a975b0f6c22c8d8699e732145cc89af1ff60edc8178d71002232847988cb11afe361c56c82e91b9629e43208d7d14ae191c2348db6a05f222c0988fda942f16dc8328a99181d2fb65f682051a8a3cc46588dcb142e34645218d74942f2e644d78bed15fe2b645ef8a17205e0f6c6798e8703aa37e25f6cf3119622fb46a28bad1b8a3cc46588bed1b9640bc53a811b16e22e644d786411afa280478b8a1118ca3f0c6a28fa1212241f45fb8c0317ea341c63e81d512ba3c4484e87e71af6408a5d6cd19148635d253acbed1a8a165452c8a7517593c5e7988cb117da372c5cc89af1e2e3cc46588dc517da372c8178d451f863c547988cb117da372c7e18dc517322b4c2e1895d1f5e3efc3ba8f351cfe29e480d8f1316e13c564ae8f151e463c3c8004f178c8235f253acf311962290a817ca7914ea40ba787cd071e6232c46e58f0f08b228145ce802314ad3c567988cb117da372c6e28b9915a63efc3ba8f351cfe29e46db8a4b16e13c4e5258f4e9e233cc46588bed1b9629bc5cc89af1f86309c6e28d450b2a2b4c633895d18ba19047df8d7d1e6a39fc847885719ce36dc33586471c613c3e68c8a431ae93c3652b8f2297db0ba47e14bf19ba62cec792503394e240ca742c85f206540be73f8f3497ff406c79bcf231d523912584ce451b1a3c8c69a8b451951341e6098c111a0d28d67fd90491b05323e3f8850f1c2e38643bf8c8e9a932dd46a44c7f9b122ec2519ca330c823bac63f8fa5146a09cc2b1863d178935ce6b98b09160e3cda519c273135e28cc7998bff1cb640bc7758c7f0e522a647d28de314fa2b0c52b8ce11cc540be5cb8d73978a2c0c5808f369467) (ReplayFast.packedGroup 6 0x377c2ca8a591b02362464d4ab79b5239c26c4c9af1dd63624731837117de3eec62e87f31f32312c55b8f3d1a3a404a64dcc9b156e3f3264dcd15193634745178c1b1bbe16546418cd31a323bac52c8d2120ba3e947548fdf19ce30f46be8d8915063f345cc8a8f14d1326e68a8a2f1836377c2ca8c8319a634647758a591a4241747d28ea91fbe339c61e8c9b1cc6283c2708c5d1e79317e1ed8a969f9b34546418cd3145e306c6ef8d191f323044536859514b2348482e8c9b1f9a351c5228a9698373bac60d8c5f1f3240dc7318bcd13aa3eea60dcfa11836320c5da8d8098bf2a0c6c4889f18be312c24b8ba516de2fbc36a8d7b18ba389260dcd89113e317c5418c1b1896125c5d28b6f17de1b546bd8c5d1c4b3cf45a88e249837306c7cc8fa51dd62d2654c903716923b0452b4c1b9f32306c7cc8c8320ba34845da8eeb206e398c7dd89d51799306e4d78eeb206e37147314ba598be36246258ba49b133bac7fd8d891836320c5f68bb51ff6362460d8bed0b6e2a643c08e6314f63ecc6078a9315521e0453d8bd3191a320c6c48bef145e29642ca8ddf1a8a3ea462585b7150629d47c690611f4a13843ca8b7d1fae21cc6428edb034e2dba554cd671f463e9452b8aa91aa6091c26389f69f473e8c50c8f8497db3e847fd8d211b022fb453a8fa49b13320c55b8fa91dd5306e60d8b2e9f533e842db8fa898373e8464186d7183634546418cd3145e322c62f8b931b11306e60d8bb11dd6312c7d44bb19f42320c60d8eeb15322ec47d08a831dd6306c68e86d516de32147d88c6714193ec67d28a751b0229642ca8e631f6235127d4ca99176136267758ddf1f3216dc5e68d1897633e648329037181e2f345388bb51b01306e2db8eea990730ac5948a5d1646310c6418ab718361b5c68e8f690daa319c5d88af5031e3ac47fd8b571cc62dbc7758fb3190a16dc5068ab2976329746218c1b1a3a1b546418ab71762191c5b74bb19f422c8c6218c83156e306c5d88ffb145e377c2ca8a591a4236045f68fa514ea3baa5f6d05d17422fb253acfe914e92ec67d08a5d1a3a00347a28b1918ce28bc5d28b990e8235f46ef8eeb1b0616546bf8a591a522ec46908d811b96362450a81792009306e6418ab718862c8c62e8f3a94eb327c52b8a751cc5301e7fb86c5180d3ece60f8fb29a5739ec5788d2b1d5d2ade4728bee99073e846418ab716c23e647318c1b145e2a7477590371dbe26bc7d48c5f1bbe165452c8d211b0241745a48ca51a793ea67318f9918363bac81b8edf135e3eec639906719062d5c5b08bef18862c8c52e8b29185628bc7d486d706be347467a8cc11ed22bc47fb8ead1b723b4c00684291ce62be457d8d2b1e8a058462d8c6f1b0613847208d7d169e31746f74fa997de310c5918c5d1695320e7758e63153a320c5f78f99183628bc81b8fbb20ce3b7c639877913aa26bc7d48ab320ba41c46908d671b0629645388e850b2a303c5be8ddf20ca136c4398c5f1ff614a444083ad17ae35947114ba5892e2e925b7cbef186a385c2a48c5319053b067d4869d1d81282e2ae8df89ea7091c6bf4f8d9f1a2ed2534cd8320aa2aca60ac78117a541560ef90549507398c7d08a5d1dd6294c7fd8a831f423bac6498a990b6e30546078a7b14e229a45f78f5311ca312c5058eeb19262a642db8c15181e29ec5348a751ea61b5c5b78fa11dd6324c54c85b7182a303c5388a7b1ea63dec64d9043176a36025b7c9af1fee39ec5b78ab31fe63de45ca8fe094172b746c08d67176a41748218c9a95073fc47758c93182a2e32529cf53049e0aec6414a5d9ea6410c7bc8c9a96df3d4c6258c2b18a22d5c5b78af11a563ab260acfa11dd63d4c5498c1514ba29c453d8a530b522ed46c04c159f423bac6498a750b6e2a647a98df3182a2a0c64d8fa52086295c5da83b31b0130566498eeb0b6e2a646f98a7517d230545058cc914323dec7e38fa514ae0ecc5548f771de133266498eeb0b6e2a646f98a831f4a295c1d98acd155233241238d671d292a0e77585b719262a0c5408c671bfd3dc66698d1493e3289c6a083b7145e3dc44f84a2793e235142ca49f1945a29646904a2d945a27c45138e949e5733fc7954d3f99fe34fa514ca290b2a3e446a083b7145e377a514ca2914b234827c8cf9115e528a64f78a289ef728647a98eeb06e23e8c52985b7049e3fea7a9ceeb1f3240dc7a98f7b20e237147314f7b9f423e947a98d450b2a29647cc8f7b1b013d4e7d08eeb1f3240dc6498f531f4a3cbc7a98fa51ef63e62797cf2f14663e845178d431bbe3bac54c8fa51936350481b8c931b9a4064692877913aa3fec5bd8fa919c6303c60d8a57191a014c5658a6914ee2b1c5be8e0d170a21cc34c8c03181635546f28bc907ea35842708c5f1cf2409a6f2cd811f4128ce5da8d809a873e842ca8a591b013cbe54c8a7b1e5e2f346a181d5159a3ea452b4f7b9dd640dc6498a991692295c7608fa89ea73bac7cc8f531ff63dec81b8a331a422ed46f18bcc94673e645198f849bc727547dd8e6294673bac81b8dc51cc53d4e5408a831dd6324c2db8c671bfd2e3654c85b7181d28be5178eea93eb2e344fa4a2f9f4228bc7a98a33176a378c54c87291fe22b0c60781df14ae3e946598f891f0a30346554f53945e29642ca8d451ea6398c5f78a331bca)) (q (ReplayFast.packedGroup 6 0x29f270fcc051c3e37427a0c9611e81373e2fd8dce94fb35142ca85631a52290a800cd450b2a29646c04f41910a2b52839c41b091a2b52623cd3f1a8a16546238a591a4241cc7a08d450b2a29646c08d35200228545378c6711ea36347918a9920ca29f484c8fe908ea3e5c5938c1720f13d061398a269ab72bd4615866f095e2d2c36b835f19ea33046ad8ed1085200546f78f4119953a965388a16988f34fc8398e6916462ca46a28595188e3a946d08a590c2e19ec82185a91a4236046b98fc91a5e39f26b9ca271ae6322c6d48c7f0cde2c1c5774da99afa04547fa4ea59a7e35142ca8c471646301c6948ea5188e2c8c6038da89d4b35f475282731b9535ce5388c93171a37827e4cd3f16463a946d48d7c9a83214463f4fc19a823f027d3cd411f4e3f22513ca271ae5345668a8d4118413e868148fa09d1735047454e7f9a8239fc68a506ba0d63e826b8cc9b1ae133665138cd89a8b35046a24e81944e3e447404d639ac63e826c8cc9b1b2135f66a08d7c95ab3e445138ad499cf339c68a4f61944e3d826c0cd811f413a0e7c88a271d053a965138f910ace190456a4c7f985619bc2578c611e761b5c1af8cf51ab6372476884291bde3ad47a0c8731e8139a66a08fa11a8a165452c8d6294fb29f43498df29bc337847914aff9b36374a6d4c8511856311c5948cbd0c8e264c36b8d1d1b522bfc3f38e6911ea2bc45ab8c7f16aa264c6248eb503023a9263fc6d7197a06044288faf1ade32a45a28d34a0e741cc63f8f99186a35044d78c8b18a62a3420d847d1afa31743238a89188e2ee2544cf2505f22a22629cd41188e26bc20d8d7d18a6311c6e486471771314e17c850f0c8e385c62a907505b6317458f4c359a6a2c9c23e8d8ca06f35047d08d450b2a40da5dcceb517721b5470b8c3518a615245b64bb99b923ad416d8d7b18ba2c7a7cccda108fa3e6263ccc5718f12dfe70b8c3518a631545b685491e093e6659390431fe931fe6a08fa11a8a165463f8c9b1a8241cc6458b291f3230ac5918c4315ba1b5c68e8cf51dd610a46498da120c236446ad8bdf1afa04545938f170c2e410c2d48b7f1e4d31fe52c8d8097bf130c08984db1bdd356e3398d5aa0e709cc6a090731a8a16542b18d29148540de52c8d809c7f1e540318e3e94ef29dc54c8e90964f34d47fa5073965241cc57a8b27206e310c12181291a6e34744f98b4b16423c12839cfa11a8226bc50c8d450b2a3e648398c931b4229648258a991a4236046e58a711f92303c5ef81d518ce3a1a839cd411a8a165452c8eeb20e63e846c08d21188626bc50c8c7f18862c8c5dc800d0d8a347483d8b931a6a35bc62e8b4a98ff2f140bc8c67200a363c63f5073a0e62a3462e8c43164634745a58f04a06f3e846a08d450b2a29646b150199fea40647934eeb801a34dc5dccc4316462ee2839cc4316462ca48398d351b1941ce8398e451ba541ce6158b55137e41cc56e8c1b9ab61b5a7cccd411f4235142ca8a591ac5289e6a08a269f233e446a0cd4119370edc64d8f9918363bac81b901f1f4a41746558c1314ee3e246e28e629f4b3e8464d8f991dd6306c7d28b4914ae35847758a9919363e6481b8a771bc6303a7fdcc1303162e7a80fc9af19363e6477590371b8a398a52bcc9b1f321a742df8a569eb3181c7ac4c9b9936407c7fd8a2f176a3bac7d08c1b1ac629dc6af8d210b6e2e3464f8fa51f0a28047d14a2f9cc628bc7008ddf0b2a296480f8ffb1dd63e8454e8d811a4229d42db8fa51faa3e12700c6471c02311c52e901f1ff62dbc36a850f1af62fbc7318c5d163e0b6c6b3905d1dd63ecc5598b5718a62cb45ba85a11c51359e7008a5d188e2dbc5f786d51af6317458f8873183634846558d6714b216546a28b7d203e3dac7758d5f2065407e7d08c9b183628bc179901f1ac632ac52c8bb51e66165452e8c471cb635146ef8e0116de2fbc36a8d7b031e358462e8a2d163e0b6c4398d7316fa319c81a501f9a2a28bc80f8ddf0b2a29646908c9b19a6411c68c501f98ba227c700901f05e632246488bef1cc6294c5008eeb1abe2e0c8338c05183e320473d80bf1af63c2c6bb4e7b963e38a416d867305420c6473d8ff71b063e4c68d501f9cc6345464d8cd3145e407c5298c5d05e6380444f8eeb152a3fac61280071aed407e6ef85951a32296469090469aef35dc61a4a959c0229dc6af8a95177a2fdc601901f16de31cc7c350478f62063c3a090471485326e64d8eea98bf116462f4c9b9f42306c5178c9b1c02377c2ca8a591ac629446908f331cb627c45148c711fe2322c6068bbd15aa28647e38e9f18ce3d2a64dce631f4231c460d8ff119363aa47d28a87203628647c48f851abe32aa80dcfa11836326c7548fa5150e406c7fd8bef18e23fc45178a2b1a4232ac6b38a591abe41dc2ca8e851f1238845e48d451bbe31f46208b7d10e62a0a515cfa5146228ac7c28ba106e23e8c0bc8cf91b952a1e54c8bf7181a32ac7c28a1906e23b7c1bf8a8699373e8460d8c9b18e23fc451a8c1b181a32ac5f485b702f230747fd4a3598ce3d3a541ca83146a2dbc62e8fac99373e846388c1b1fe2319c7a84e9f9f42306c6b18d811abe261c5cf4be99f422fa454c8c7118363fc46078df31abe2a4c5488acd195635847d1886d1f4a3f1c52b80731d3d306e7d08a2f1836) (q (ReplayFast.packedGroup 6 0x2e7260bcc17206d3aa620d8ea91afa373c6e94c17982e2c545138c0d192e26bc7e08b15144e29cc6a28c4714fe28642ca8c4d1f2a106c83c8d7d0c8e056c5bf8bcb1c6230a46338d711afe335c5214f959a8a165452c8d21182e289c58a89af1fea3e5479382ed1839325e69a8c971b192f2e6a28595097a2f2a5bfc41b1afa191c62687e702e20c8c7858cb919162dfa65cc3231e1605c465c841b1afa191c54e8a0114e630346358b9f1f42261c7018de71f5e326c59b8e611ec63ed46028cd1171528ee51d82ed17893a6e5458cc71d35305e5138b151a8a1654633906a992f325c60b4a27988e39fa58acc47162a289c53c8d451ee234646499041200129e669f8d45188e289c7b88d19162a324c6948d450b2a2964690900114f2317c7a88c03207a282c54b81d5207541066a2859514b234847dbca6d18ce17447a88f4f207a2fd407d8a971f6e41047864a27962a289c6238c4b1cfe35142ca8a591a6a2b4c5688c931b0229b47ef8ce7117605ec3358bc30dae0d7c7578ed71b192f0e45d8c491e7a322c5e18d8d1afa2a643948c0e9897324c6a28595189639fc52c8cb3164a090c6c08fdf19ce05ec55b8f3e996739fc4d78a19192635142ca8a591b023f7c673817b117619ac6598d450b2a3f7c673817b14da312c8328f3d06be3b5c8294cb399661b5c6c68ad71c8a3c8c5998fa71b96399c6e986411b9235f2659c8bb18963cf44728f249daf41846c889af14322f9c7e38a9914da28ec3918ed7022635f43948cb31be6303c1d9886d022a2a2c7678f4d1d363a0c5fb85d71d41419654c8c8b10a2303c3948d7c944f35142ca8a591ac52c566238d45162a3dc47348d19144e41946a28c471ee2346469d8ac5191621444728d7d1e4a347c53d8a990e52303c5618d6e958b40046a285951a7629646908c471ee234645628b2518562bd459786d71a3a33047b486d518f235c482a8ca918a23e72562cb2f1a3a1b542e88c791ae2319c6bf8a97207a3e5456250659a6a363469a8a7b18ce17446db8de120ca2f4c5938acd1f663e5a5ceca7b1a3e2e747a88d6f83be418a69dcd3b11ca35ba69dd0011a7634846a2859514b134ee6a28c471ee2346469d8b2f0dae3fdc6e385d11bc134ee6c68d450b2a34ec6738c4b164a30ac79d86d71a3a3fdc36a8c551d6a1e5470c8c3918ae35046b88d7d17463fd279dcc4b164a317479d4c1594f63052513cd450b2a289c52c8d35188e2c5473490011a4234fc8478c3d1a29289e58a8e69144e4002694cd3f1a8a16546e58d291d7a417a513cc4b1a7e35146238f711a32165451388511afa34ac52c8d20944f312c69f8d451ee234642ca8a591a42289c68a8d2b141635f40bc88d918963c9472284e11e46125c70186d51a3a317479e4b979a7e35142ca8a19142a2e5c632508f9a7e35147b88d191a42289c50581791b19282e50a8a6d20fa2a5c6c783db14162b52695ca2704be159c50a907d15aa36966c78a9698ab3fdc62a8b551b4a34ac6288b6c9a2b35147b88d190b2a289c6738d15211e2a5a58acd450b2a2c5464289af188e35142ca8ceb135e3fa46258b25048631846be8b17151a39fc5c68db915ba2d2c6458f0520ce3b7c6708d71180a32a45ab8f58971b29b46308d7d18962e344728d6e971b2c945698ad115ba1b5c757848b1b1a378408a878117192c5e1218b2518962adc56e8b4b137e41d27f4cd450b2a29646b14ceb9a6a29646b18e7f14da2c9c54e8d6f0fe633ac6458edf1fd23632675ca9d04862c945698ad119d61b5c6608eaf002a2c5c2458d8d1afa3f6c08a8ac0962b29646c04db995a62b446a285950dae0d7c7578eb51b72319c58a8b191a7638fc6734ab795a62b4436b82051d5d31865928c4b18c221442358ab715b932166238d450b2a32146a28595154e41bc5468c4714fa26bc73f89f91a8a16548378c471cfe2a3453e8c4b098621447ae8aeb1fbe339c323817b1b5639dc79e4f5d94fa312c42886471b5635ba4fccd7d13f2322c47290671dbe33846b88c051ade32a45ab8607193a3d724fcc9af06e235142ca8a591a4231746259053147612f44fc8d7120ce308c672861f1a712a9e52c8d80990b34d452c8d631b0239fc5938a9d1ade32146be8aa7191633846c68d0f1f2d2a9e69a8d6f190a35f462489af154e1b5c70f81151b19387e8338edf19c2387c6b84c85935e0dc45468c49030236ac6c68c850f6e222c5b490491ae127e663c8131185227e40034aeb90a2130c7ca8aeb16220b6c67a8429163e125c79b4aeb90a2130c6258eb51f5e1b5c17c84971e7a2bac58f50539a8a165452c8d211a6e2f148298d1d1a762ad4673506f988e29f48378bb31af939de67a8e76a0df41bc47289bf15fd41be4d78d450b2a41bc73f8ff5155a28ec6a2859514b2348477688bb189626bc59d8c55191e2d5462a8a191a9227d46548d7117c6107c6728c671d0d323e36b850f1e7a385c63c817b190a35c46478ca11fc53bb651d89af1dda3a0459988831a0541be69486411b952ece6258bb310a2312c6e786471b5641ba5d9cd371ce234745d98ca3168d41be75a81710a1e41ba6d5c4c3154e0b6c6d54ccba0c23642837c8bb097a41ba60bc1df1f2d3fa66878c1f1f2d29f66a2859514b2358a837cc4d0c8e21448374dcf96aa315462686470d46373a623cc4704e6) (ReplayFast.packedGroup 5 0x35142ca8a591a423bac68e89f3164636ba4f9cd7d13e619044d749f391762d2c4f98b291e0a2c8457a856317893dc67b88e691a322bc46e98b3b181e2ca46218b230cde366c0c08b4b0dae3fdc6ad4c0f9afa303c7224b3b95e2374c59d8d2915323912578c2731a7e34a457880271a8a165452c8d2116762c8c6948b9716aa2a646dd8c0d1e4623645678cbd152e1b5c3898d7f13e92bc65788d7c93eb27d46b84a9994de324c58a8a9902f237cc1d99019168a3a6a59dcd3f167635f457882731a512bc62b3864115a9303e58a8c0f0d3a16fc74d4b3b96762bc459d8b23162a32440138cbd0dae316447a8b0895e339146e94b3b9a8a165452c8d211646310c6038b2916762bc48028d9b1ba52bc66218c671bf140160c08d5a9bf329c469f8d29172e05e46fc90050aba2a5c6c78ad4967709cc2fd8b55004e2cec5918c43180e2ca46158993197a1b5c1af8d1d19ea3da462c8af11da23b5465f87e7001a10a47588b6d1d5a35a47a282b502c22bdc5bc8b771bde268c67e8f56981b2cec6cd4c479926303c6238c93181e2cec7924c0f953229c43948951181d311e7228dd29b5f310c6d78eea962b351458a8c47181a324c2ca8c6720d5311e6238e7e981b400469f8d45162a311c7b88d1914e6303481b8d35164e3b7c23e8d8c9dbf2ef476f8ad4964f2c9c81bcd3f1a8a165452c8d21188e40dc7b88d19162a29fc7678c4d20f228ea767cd3f1a8a2c546238f711a3229cc6068ecf1a7e35142ca8a591a422c5462390371ee2346453f8c4d1b4a41cc6a2859514b234843238c77189a373c6e98a511b7e3aa47db4a5198ee29cc5288a19181a41dc5cf8d9b13fe170c6f380fb130e29dc54f5073a0e635f2767cad5177a12347fa8ecf0d42386c6338b9ca0f341e47a08d450b2a296469089fd15222a4c645831518ee41742578f4b10ae2a5c7c38d711ea62f843a38fd89e9729cc6068c671e9541e68398d7c9f0f191c63c82a11f0d27f65398c0d177a2e7c56a89fd20f2261c6338f4a947734fc6948da5040e2b526d2cd29147636926f3cde71e4e3fd45458e991ec23bdc6028ce91c2e32a459a850ea06f35142ca8a591b022c544d79037183e305c58a89af206e106c6be8a19144e29cc6a28c4714fe41e42ca8c6b1916191c626859d15a62b441028d371ce23abc6bd8f0b02e22c7c70b8ae9171e3fba635c9af083635f43238c4d18d63e848338cb90cd635c46148fee983f34d476f847d1b193b7e20d8d7d20ce3b7c6b88c1f1b6a374281bcb27162a26bc20d8c17162a289c6be8647206e39145ea8dd2953f294450c8dbf1d362e7c54f89871d2140de6068ff518ce)))) (q (q (ReplayFast.packedGroup 4 0x391450b85d11e4d2f167b88b15012a0b747224d299a5239fc6a285951ee2296469089af05da158c5e24d299a523dc469f820705da2b52722ce4517e13dc658a8f711ea203c48318d8c9ea33dc46a285951ea229646c05063804605fc8314f5194da2c546088c671ea1331e58a8cc715163fd46a38e829ee340047b88e691cfe2c545948b231886415c6be8eeb19262e5c3378af5153a32d47928b4b200a3fdc36b4b979dd6324c6218b151a7e35142ca8b97153a36ec6158d2914de23645678a591a422a5c6c78b810aba2b525c0cb81200d30ae82b8d7d16462ca461589af1b8a2b6c6458d7120f60a8436b8f691d6a36645d34eb5951a3ad254eca9d10ea3eec5388dc09dd72c5482b8d7d18862c8c5948eeb180e3c8c0c790051f5e3c9464888751d493c8e7758b1520ae35f46488d450b2a2e5c6948a591a423c8c7758c431a8a165452c8d2118ce37e2791c8f516123c8c6da88d9159e35c48128a969e4739147914eeb96462c544d78eeb1b8a3474645907a9b7736ec7228f22a0c7418c68f4f71a00235147b88e7f162a35142ca8a591ac627cc6238c9318862c8c6158b29162a32446e98c931646009c2fd907b0dae33d478b8c5908522c245ef8cca9ba7374c72290611b22136c83a8ba7194619cc60d4c47988e35f24f9cc431646) (ReplayFast.packedGroup 3 0x286651c8e7f135e28645f38d450b2a29646c08a6d1a4236347e38de1162a25745ff4de19d8e378472e8c151f1621b46e584c71e9d3b1e4ae8b14952f28e46a28ec7152d3cae5818e7f176e2c0412f8a1520fa3cac6958d451d8d2c065808e8b19b2165480a8e5a9ee3257458a4bff97fe39fa81ece7f18ce2ffc81e4e5d9cfe37846c687811cb939fe73f863d162928e651c8b1496032c0458a4b0396062c568008b151ee234a45398c131a7e422c56a8bbd05ba2dac6638a4500463a6a663ccc71a51422e8008f711a5229cc58a8c1321163fd46639063148934a66949001162a3dc46488d3f14d62f147fd8ad52116)) (q (ReplayFast.packedGroup 2 0x3f0c6498c79213929666a2859514b22c541748a3894b329646b14a399cfe28e450c8d450b2a29646c08d21189222ec7ef8b1512ba2ffa7efcfdf19ce05ec763903d1f16372c61387e71a3a3cf4645904b16c62e4c0b84b639cfe2d8c5b08b08984f2c5473f866b184e26bc7188c670c8228146be86471a69) (q (ReplayFast.packedGroup 1 0x2c0c73f8a5920022a5c6d18f711cd2312442b8a3114da3f9436a8bb716023cac50a84592122046c83e8d7d1e9e42646db8bf717ea30440bc89d503aa) (ReplayFast.packedGroup 0 0x73f8b031a8a165458a8c6720d52c5658a895d17fd2c0e58a82e9162a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x1040000002000040040060200000000000440000020040400000400000200 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1040000002000040040060200000000000440000020040400000400000200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
    exact Bool.eq_false_iff.mpr (fun a => (j11.mp) (eq.mp a))
  have b38 : plus l z d 38 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 38 = true ↔ _s 37 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j9.mpr trivial)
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
  have b76 : plus l z d 76 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 76 = true ↔ _s 11 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 11 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j10.mpr trivial)
  have b80 : plus l z d 80 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ _s 15 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j14.mpr trivial)
  have b81 : plus l z d 81 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 81 = true ↔ _s 16 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 16 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j5.mp) (eq.mp a))
  have b87 : plus l z d 87 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 87 = true ↔ _s 22 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j4.mp) (eq.mp a))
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
    exact eq.mpr (j8.mpr trivial)
  have b117 : plus l z d 117 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 117 = true ↔ _s 52 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 52 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j12.mp) (eq.mp a))
  have b120 : plus l z d 120 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 120 = true ↔ _s 55 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 55 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j13.mp) (eq.mp a))
  exact peel_all [9,34,58,66,77,102,106,153,161,162,174,186,205,234,240] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b29,b33,b38,b51,b53,b76,b80,b81,b87,b93,b102,b117,b120]) rfl
