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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 136904298930389)) (leaf 4497955)) (.fork (.fork (leaf 4374827) (leaf 107212249784323)) (leaf 18144022437905))) (.fork (.fork (.fork (leaf 154) (leaf 4342045)) (leaf 134702322458677)) (.fork (.fork (leaf 64328477483107) (leaf 4588033)) (leaf 4473223)))) (.fork (.fork (.fork (.fork (leaf 65426780774423) (leaf 56744697)) (leaf 24740152582149)) (.fork (.fork (leaf 4489697) (leaf 123708011454617)) (leaf 767577834835439091427274276886))) (.fork (.fork (.fork (leaf 58384681) (leaf 133605898084451)) (leaf 629)) (.fork (.fork (leaf 4456905) (leaf 138003542139035)) (leaf 66528306044981))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522485) (leaf 120406925860891)) (leaf 141302345244833)) (.fork (.fork (leaf 4588021) (leaf 62126769446957)) (leaf 31339772813337))) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 1188499817268455151218130681952)) (leaf 35737953542169)) (.fork (.fork (leaf 68727060930605) (leaf 99517815234611)) (leaf 61028197523471)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 26941189365801)) (leaf 4506061)) (.fork (.fork (leaf 42686259806) (leaf 35736342732825)) (leaf 53332555735073))) (.fork (.fork (.fork (leaf 66527500640313) (leaf 56154801)) (leaf 53332287299617)) (.fork (leaf 100617059360903) (leaf 106115288703145))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide)) (by decide +kernel)),(monoC true 22 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [35, 55, 7] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [52, 44, 28] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926084186193) (leaf 4227453)) (leaf 4276533)) (.fork (.fork (leaf 4506083) (leaf 4358445)) (leaf 53331750412365))) (.fork (.fork (.fork (leaf 467537224469) (leaf 1158785629216065251710269030484)) (leaf 443509318355)) (.fork (.fork (leaf 688339998553290462583100424198) (leaf 130304812884013)) (leaf 1143928535577249675705230868622)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 124808731320451)) (leaf 54303183)) (.fork (.fork (leaf 767577834835412069279418597398) (leaf 1247920940039705221737177874552)) (leaf 5218911))) (.fork (.fork (.fork (leaf 114912723574861) (leaf 134702859460661)) (leaf 445254361817)) (.fork (.fork (leaf 95117218521101) (leaf 58384767)) (leaf 54483429))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 440556167885)) (leaf 80823433846787)) (.fork (.fork (leaf 4227361) (leaf 4366867)) (leaf 792339655980340863884071403552))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 43891023967)) (leaf 133605897429091)) (.fork (.fork (leaf 127007083520135) (leaf 70926889590881)) (leaf 54729219)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 96210421899279)) (leaf 4210987)) (.fork (.fork (leaf 4276537) (leaf 58039191)) (leaf 990414902064898750246649135120))) (.fork (.fork (.fork (leaf 53926305) (leaf 127007486189767)) (leaf 1109271653573455062324326301760)) (.fork (leaf 4211023) (leaf 1193447346517305449837751713954))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 71] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩,(monoC true 10 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 57, 113, 121] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(monoC true 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 27 0 2 (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 792339658304644129070137147424)) (leaf 47830836371463)) (.fork (.fork (leaf 95111044505613) (leaf 4227369)) (leaf 56138415))) (.fork (.fork (.fork (leaf 452503003883) (leaf 54712833)) (leaf 57088803)) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 47380054034)) (leaf 26941189365777)))) (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 1247918824308831417896466317432)) (leaf 39033266823171)) (.fork (.fork (leaf 4292909) (leaf 4522395)) (leaf 39033669476355))) (.fork (.fork (.fork (leaf 4588005) (leaf 139105067032699)) (leaf 141304224555201)) (.fork (.fork (leaf 58384693) (leaf 4407779)) (leaf 4571545))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 476665144109)) (leaf 35737953558581)) (.fork (.fork (leaf 807196751205662003570263212038) (leaf 2163392811492445440261135065858036871672676356)) (leaf 136903762026697))) (.fork (.fork (.fork (leaf 455724622579) (leaf 70927023743041)) (leaf 99509896388659)) (.fork (.fork (leaf 136905775308983) (leaf 54499815)) (leaf 4473289)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 34638307647519)) (leaf 52229017165851)) (.fork (.fork (leaf 96214716899367) (leaf 1010224360840251973481320742936)) (leaf 99513654550581))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 4489633)) (leaf 579)) (.fork (leaf 70926621089897) (leaf 134702322573365))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 43] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 25 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(incC true 30 61 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [8] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 767577834835439091427274178582)) (leaf 70926889525345)) (.fork (.fork (leaf 57056031) (leaf 767577834835439091427274276902)) (leaf 118211393167559))) (.fork (.fork (.fork (leaf 673) (leaf 53385567)) (leaf 69827243532351)) (.fork (.fork (leaf 53330676293663) (leaf 633)) (leaf 4506087)))) (.fork (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 4972590)) (leaf 54494462076)) (.fork (.fork (leaf 141304224751841) (leaf 4243781)) (leaf 4391255))) (.fork (.fork (.fork (leaf 4325659) (leaf 112705378295821)) (leaf 105015105904687)) (.fork (leaf 4227417) (leaf 66526963769431))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 51132995575837)) (leaf 54532587)) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 4538775)) (leaf 4309293))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 39058595863)) (leaf 4522491)) (.fork (.fork (leaf 52232104501263) (leaf 53975463)) (leaf 70927023825007)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 42951385169)) (leaf 95111849811981)) (.fork (.fork (leaf 4473267) (leaf 53762445)) (leaf 4538835))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 438945358537)) (leaf 4596271)) (.fork (leaf 56908557) (leaf 1138976170883411369896294056012))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [35, 47, 7] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 817101480593356630685620125706)) (leaf 4555177)) (.fork (.fork (leaf 122) (leaf 56564451)) (leaf 70926889394241))) (.fork (.fork (.fork (leaf 4391291) (leaf 29139004497941)) (leaf 965653078595662189055595044870)) (.fork (.fork (leaf 54909465) (leaf 120406926254107)) (leaf 467805692693)))) (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 133606166782051)) (leaf 434515632827)) (.fork (.fork (leaf 136905775554777) (leaf 4563499)) (leaf 35736342700049))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 4473337)) (leaf 67627683438675)) (.fork (.fork (leaf 29138736029701) (leaf 47832447000599)) (leaf 757673105447744466510940487698))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 54319569)) (leaf 69827243729007)) (.fork (.fork (leaf 96210421899303) (leaf 16084304263614980227)) (leaf 40133315338247))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 127004935774343)) (leaf 4530727)) (.fork (.fork (leaf 45636067449) (leaf 56515293)) (leaf 4555265)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 62129722662957)) (leaf 68725718556749)) (.fork (.fork (leaf 4489679) (leaf 12644987756547)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 476933612333) (leaf 443375084243)) (leaf 53942691)) (.fork (leaf 140204578824383) (leaf 442032743119))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 21 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 12 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 55417431)) (leaf 1223161534459014884902752075886)) (.fork (.fork (leaf 40132468775) (leaf 454113813233)) (leaf 74225826193411))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 4211039)) (leaf 58006419)) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 70927023824991)) (leaf 66528440164439)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 452637237995)) (leaf 58186665)) (.fork (.fork (leaf 4358513) (leaf 138005018534011)) (leaf 1242968575382764907674482425974))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 109411541508227)) (leaf 4407799)) (.fork (leaf 437334549187) (leaf 4522487))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 827006209981051255601953849358)) (leaf 4309265)) (.fork (.fork (leaf 123709622493337) (leaf 70927023808609)) (leaf 141303956300009))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 57809787)) (leaf 4276521)) (.fork (.fork (leaf 641) (leaf 106115288703129)) (leaf 58384695)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 455858856691)) (leaf 128104447402121)) (.fork (.fork (leaf 827006209980988204657079271438) (leaf 4260167)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 861672762837928402911926779932) (leaf 55630449)) (leaf 1049843277800734667185996464168)) (.fork (leaf 861672762837928402911926845516) (leaf 4522489))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(incC true 14 28 6 (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(endC h 26 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38, 62, 14, 110] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 136905775554793)) (leaf 4506001)) (.fork (.fork (leaf 4571585) (leaf 58384671)) (leaf 671))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 58384687)) (leaf 4260193)) (.fork (.fork (leaf 140204578660475) (leaf 737863646672391243276268879882)) (leaf 1010224360840251973481186525208)))) (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 95115071168557)) (leaf 68726792233005)) (.fork (.fork (leaf 453979579121) (leaf 990414902064898750246649167888)) (leaf 35737416605713))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 802244385921482852506127581188)) (leaf 4473241)) (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 140204577906811)) (leaf 133))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 55810695)) (leaf 121509793341517)) (.fork (.fork (leaf 42682916941) (leaf 53331750395921)) (leaf 463241732871))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 132506789388489)) (leaf 136904835801289)) (.fork (.fork (leaf 4489725) (leaf 7129)) (leaf 4276579)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 4571553)) (leaf 464718308107)) (.fork (.fork (leaf 4473239) (leaf 46173003905)) (leaf 56859399))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 846815668756377456688769843222)) (leaf 131407143362735)) (.fork (leaf 136901614297269) (leaf 91818415939715))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(endC h 14 true (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(endC h 22 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 2, 98] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(monoC true 23 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 4334095)) (leaf 871577492225609516479488393248)) (.fork (.fork (leaf 136901614280873) (leaf 130306155323469)) (leaf 25839664226311))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 136904298930391)) (leaf 55646835)) (.fork (.fork (leaf 141304358969569) (leaf 66528305913909)) (leaf 66524279119913)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 911196409186092210184164016176)) (leaf 70925010313305)) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 69825364418639)) (leaf 15976151900248694787))) (.fork (.fork (.fork (leaf 4325695) (leaf 1163730740281207899548793618518)) (leaf 70927023743073)) (.fork (leaf 35738356228129) (leaf 4227433))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 17044242358287)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 30239724216359)) (leaf 55433817))) (.fork (.fork (.fork (leaf 54696447) (leaf 140203773255855)) (leaf 51944013910)) (.fork (.fork (leaf 53332555767837) (leaf 103916265447477)) (leaf 42414448713)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 13745036271621)) (leaf 134705812644067)) (.fork (.fork (leaf 34636696870935) (leaf 138005287166179)) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 67626072694811)) (leaf 4260105)) (.fork (leaf 48856629288) (leaf 97318524526737))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(monoC true 16 8 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 64] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 1129071441200555326253214793800)) (leaf 58384761)) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 123709622460617)) (leaf 112707257376845))) (.fork (.fork (.fork (leaf 95115071037477) (leaf 4309323)) (leaf 40669405231)) (.fork (.fork (leaf 127008828317795) (leaf 4465183)) (leaf 18143888220177)))) (.fork (.fork (.fork (.fork (leaf 4276549) (leaf 59930430972003)) (leaf 615)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 99509359386645)) (leaf 110510650499207))) (.fork (.fork (.fork (leaf 4489723) (leaf 451026428647)) (leaf 436126442177)) (.fork (.fork (leaf 120406926319643) (leaf 112705378295877)) (leaf 470356140827))))) (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 56335047)) (leaf 1059748007188411278803332268172)) (.fork (.fork (leaf 4424109) (leaf 4292891)) (leaf 1138976170883411369896696709196))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 931005867666333557035696324664)) (leaf 439079592649)) (.fork (.fork (leaf 44531361882121) (leaf 51129505521691)) (leaf 40133315338245)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 85218258280459)) (leaf 138005018599603)) (.fork (.fork (leaf 113811198697607) (leaf 112707257475149)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 45099130993)) (leaf 4456927)) (.fork (leaf 11545476112387) (leaf 44025258081))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(endC h 59 true (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 108, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(incC true 26 52 6 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(monoC true 20 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 4440549)) (leaf 70926084153425)) (.fork (.fork (leaf 4227337) (leaf 114912724066501)) (leaf 4456865))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 135805324288227)) (leaf 136905775440087)) (.fork (.fork (leaf 50601672770) (leaf 34637770743847)) (leaf 475322802985)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 128108474425541)) (leaf 135805189939383)) (.fork (.fork (leaf 53205321) (leaf 58384737)) (leaf 4506063))) (.fork (.fork (.fork (leaf 57285435) (leaf 40266702889)) (leaf 931005867666333555936184696888)) (.fork (leaf 4276535) (leaf 931005867666333557036501631032))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 4538829)) (leaf 69826572574767)) (.fork (.fork (leaf 22541129293831) (leaf 53332287348821)) (leaf 54680061))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 122609439695047)) (leaf 4260161)) (.fork (.fork (leaf 53823291506) (leaf 4260201)) (leaf 132505178579089)))) (.fork (.fork (.fork (.fork (leaf 38118957065) (leaf 118210990497927)) (leaf 48934106603603)) (.fork (.fork (leaf 55528894341157) (leaf 4211031)) (leaf 4309291))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 53286355050)) (leaf 4391251)) (.fork (leaf 473577759523) (leaf 451160662759))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(endC h 47 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 54548973)) (leaf 55530505150469)) (.fork (.fork (leaf 4292987) (leaf 4325753)) (leaf 136901614280857))) (.fork (.fork (.fork (leaf 69825498701911) (leaf 137997233135739)) (leaf 128106595147973)) (.fork (.fork (leaf 44) (leaf 125909316690019)) (leaf 62129722466349)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 226)) (leaf 141304358772929)) (.fork (.fork (leaf 4276503) (leaf 1109271653573455062323789299776)) (leaf 851768033450220264447797690392))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 124807791796355)) (leaf 4342043)) (.fork (.fork (leaf 47834326425623) (leaf 55089711)) (leaf 4227345))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 1124119076801887445271303995462)) (leaf 437603017411)) (.fork (.fork (leaf 55614063) (leaf 445120127705)) (leaf 1129071441495734758279361364040))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 119311441666247)) (leaf 955748349207967563039883952259)) (.fork (.fork (leaf 4235779) (leaf 931005867666333557036501762104)) (leaf 56711925)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 1143923699357457876775989264462)) (leaf 4391279)) (.fork (.fork (leaf 4276505) (leaf 106115557138605)) (leaf 52228882915351))) (.fork (.fork (.fork (leaf 4571543) (leaf 76424849481731)) (leaf 4596271)) (.fork (leaf 132506789388457) (leaf 39192829977))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(monoC true 10 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [41, 35, 11] (by decide)) (by decide +kernel)),(monoC true 13 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)) (by decide +kernel))⟩,(incC true 4 8 4 (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(monoC true 22 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 53188935)) (leaf 48933703852101)) (.fork (.fork (leaf 70926889525313) (leaf 53221707)) (leaf 135805190037671))) (.fork (.fork (.fork (leaf 727958917284660587363893002246) (leaf 53332555735117)) (leaf 62129454227497)) (.fork (.fork (leaf 57105189) (leaf 437468783299)) (leaf 55777923)))) (.fork (.fork (.fork (.fork (leaf 4276519) (leaf 432904823479)) (leaf 668530540958600925356459376646)) (.fork (.fork (leaf 4210971) (leaf 23641312026627)) (leaf 61027123585039))) (.fork (.fork (.fork (leaf 4456857) (leaf 131403384938543)) (leaf 140204578889919)) (.fork (leaf 18143888236565) (leaf 70926889590897))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 99513654517813)) (leaf 72019286728707)) (.fork (.fork (leaf 56548065) (leaf 649)) (leaf 4506085))) (.fork (.fork (.fork (leaf 4227393) (leaf 708149458509379421723259224078)) (leaf 4358525)) (.fork (.fork (leaf 22541129293829) (leaf 1030033818471898054197563752480)) (leaf 100615582834823)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 1138976170883411369896697168012)) (leaf 70926889607285)) (.fork (.fork (leaf 575) (leaf 69827109511223)) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 22541666164743)) (leaf 4571537)) (.fork (leaf 4424129) (leaf 470624609051))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(monoC true 3 1 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 3, 51, 83] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 9 (by decide)),(incC true 4 8 3 (by decide +kernel))⟩,(monoC true 17 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 2 (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 463107498759)) (leaf 140204713140347)) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 46574649350)) (leaf 132506789159081))) (.fork (.fork (.fork (leaf 130307766132963) (leaf 4292929)) (leaf 35736342749201)) (.fork (.fork (leaf 137997233119323) (leaf 29139004465157)) (leaf 1064700371882245078263190896686)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 4243755)) (leaf 114912724033613)) (.fork (.fork (leaf 130303739125805) (leaf 4407755)) (leaf 4391281))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 58384753)) (leaf 469282267927)) (.fork (.fork (leaf 123709085556881) (leaf 4276581)) (leaf 80823165411331))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 1242968575345848894931856703606)) (leaf 455456154355)) (.fork (.fork (leaf 69827243728991) (leaf 673482905652448238364382052364)) (leaf 67626341195803))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 7147429601283)) (leaf 53332555767885)) (.fork (.fork (leaf 443643552467) (leaf 1105924)) (leaf 4440451)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 4292961)) (leaf 99509627953173)) (.fork (.fork (leaf 58203051) (leaf 62125695688749)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 62127843434573)) (leaf 473443525411)) (.fork (leaf 70927023611969) (leaf 1030033819615609698666218192928))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 8 16 5 (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(incC true 28 56 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 4555189)) (leaf 105015105871919)) (.fork (.fork (leaf 112706183635021) (leaf 105015642841255)) (leaf 846815668756404478836625424406))) (.fork (.fork (.fork (leaf 460020114175) (leaf 4440541)) (leaf 4440573)) (.fork (.fork (leaf 65424633258023) (leaf 118207768879239)) (leaf 4235779)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 134702322327605)) (leaf 4276567)) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 68727732084829)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 35736342749209)) (leaf 58383297)) (.fork (leaf 68727597867061) (leaf 478410187567))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 22541666230281)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 15971647750865510403)) (leaf 72018749874179))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 99517816152117)) (leaf 58384685)) (.fork (.fork (leaf 128106594902153) (leaf 657)) (leaf 141304224768245)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 1084492905179650891422031331382)) (leaf 98)) (.fork (.fork (leaf 106113677861009) (leaf 643)) (leaf 172))) (.fork (.fork (.fork (leaf 99513654485029) (leaf 66524279136309)) (leaf 95115071070253)) (.fork (leaf 101716972740661) (leaf 58384765))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 95119232573485)) (leaf 4325725)) (.fork (.fork (leaf 49796268086) (leaf 103915728511021)) (leaf 727958917284696619459446849542))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 95118829920301)) (leaf 69823350956063)) (.fork (.fork (leaf 4522451) (leaf 836910939368709853920291733522)) (leaf 4342113)))) (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 70926889607277)) (leaf 139100905971885)) (.fork (.fork (leaf 4571573) (leaf 4358443)) (leaf 123709622067353))) (.fork (.fork (.fork (leaf 435992208065) (leaf 85222151577731)) (leaf 140200686117039)) (.fork (.fork (leaf 52212482138) (leaf 4555257)) (leaf 1188499817268455153417690808416))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 43354087511)) (leaf 106114751783085)) (.fork (.fork (leaf 140202833862871) (leaf 127005338443943)) (leaf 125909315919971))) (.fork (.fork (.fork (leaf 53598585) (leaf 4260111)) (leaf 45631544647683)) (.fork (.fork (leaf 135804653084887) (leaf 53332287348761)) (leaf 4358465)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 846815668756404478836625522758)) (leaf 4391267)) (.fork (.fork (leaf 70925010313297) (leaf 123710025113807)) (leaf 57731139264581))) (.fork (.fork (.fork (leaf 4407775) (leaf 4522453)) (leaf 56892171)) (.fork (leaf 112711552868493) (leaf 4456897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 64] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 851768033450251791294456725528)) (leaf 35738356211759)) (.fork (.fork (leaf 44964896879) (leaf 469148033815)) (leaf 53332690051153))) (.fork (.fork (.fork (leaf 4522401) (leaf 4522393)) (leaf 1084509830362490931464203714614)) (.fork (.fork (leaf 4407767) (leaf 4276569)) (leaf 4424141)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 467671458581)) (leaf 53778831)) (.fork (.fork (leaf 106115691372719) (leaf 34638307581975)) (leaf 4522391))) (.fork (.fork (.fork (leaf 54352341) (leaf 136904835670185)) (leaf 55958169)) (.fork (leaf 445388595929) (leaf 88520954929289))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 112705109844037)) (leaf 4424165)) (.fork (.fork (leaf 7194383321030331514884) (leaf 827006209981051255601953849414)) (leaf 866625127531766708720460480542))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 1109252612881106658073752371264)) (leaf 454248047345)) (.fork (.fork (leaf 136904298930329) (leaf 585)) (leaf 53401953)))) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 123709622395033)) (leaf 55253571)) (.fork (.fork (leaf 464852542219) (leaf 22541666164741)) (leaf 5021748))) (.fork (.fork (.fork (leaf 48453926946) (leaf 4374835)) (leaf 123709890928845)) (.fork (leaf 55073325) (leaf 1267728283084220669928156954752))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 11] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(incC true 9 19 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39, 63, 15, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 51129237069837)) (leaf 4424105)) (.fork (.fork (leaf 4424185) (leaf 4243741)) (leaf 911196409186092209084383756336))) (.fork (.fork (.fork (leaf 53332555800661) (leaf 4424137)) (leaf 53332690001951)) (.fork (.fork (leaf 48051224604) (leaf 99509896421429)) (leaf 53002939)))) (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 141300197744801)) (leaf 4522421)) (.fork (.fork (leaf 54663675) (leaf 577)) (leaf 1178595087991454503742496538716))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 990405230067978467210733617168)) (leaf 110512261111943)) (.fork (.fork (leaf 4342091) (leaf 4292895)) (leaf 4243789))))) (.fork (.fork (.fork (.fork (.fork (leaf 1030024147065341137164166103072) (leaf 1010224359954776731096469012504)) (leaf 473846227747)) (.fork (.fork (leaf 4424097) (leaf 136903762043093)) (leaf 53582199))) (.fork (.fork (.fork (leaf 4424189) (leaf 123709085573325)) (leaf 114912455172233)) (.fork (.fork (leaf 56187573) (leaf 119311441666201)) (leaf 138005152948451)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 70926084087873)) (leaf 827006209981051255601953816590)) (.fork (.fork (leaf 70927023349823) (leaf 4260209)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 44531361898505)) (leaf 653)) (.fork (leaf 58399683) (leaf 871577492225609515379708264480))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 128] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩,(incC true 28 56 10 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59929625501773) (leaf 4260119)) (leaf 138003407855771)) (.fork (.fork (leaf 4538769) (leaf 4292989)) (leaf 140204444672231))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 4391293)) (leaf 1143928535060736335292688089166)) (.fork (.fork (leaf 117111747322053) (leaf 141304224768237)) (leaf 62128917192783)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 50467438656)) (leaf 4407759)) (.fork (.fork (leaf 92918464454791) (leaf 1049843277800703140339202981928)) (leaf 54335955))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 53332690001999)) (leaf 114912858317001)) (.fork (leaf 631) (leaf 114912858316945))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325721) (leaf 29140078338053)) (leaf 1129071441495703231432567619656)) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 105015105904783)) (leaf 4522465))) (.fork (.fork (.fork (leaf 470893077275) (leaf 441898509007)) (leaf 46843117578)) (.fork (.fork (leaf 66527500738601) (leaf 85218258296859)) (leaf 4374825)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 945862961526514563876414799934)) (leaf 137997233119347)) (.fork (.fork (leaf 53795217) (leaf 4268551)) (leaf 55024167))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 66528037642341)) (leaf 55056939)) (.fork (leaf 1030033819615609698666218127392) (leaf 4424081))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 54] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 5 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 4456929)) (leaf 4555201)) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 123709085556937)) (leaf 26939175854089))) (.fork (.fork (.fork (leaf 99516876496949) (leaf 4309289)) (leaf 105015105675311)) (.fork (.fork (leaf 58384725) (leaf 4374849)) (leaf 698225385127853240133640929290)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 58384719)) (leaf 1064700371365736244199323451438)) (.fork (.fork (leaf 4243837) (leaf 56875785)) (leaf 1064700371882249584611865968782))) (.fork (.fork (.fork (leaf 55450203) (leaf 95110776004621)) (leaf 123709622509769)) (.fork (.fork (leaf 130303739076653) (leaf 4456849)) (leaf 56498907))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 141304358985967)) (leaf 123710025162959)) (.fork (.fork (leaf 135805190037703) (leaf 4260159)) (leaf 4227357))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 85214097530899)) (leaf 136904298930377)) (.fork (.fork (leaf 58022805) (leaf 123709085573321)) (leaf 4391243)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 96216999387271)) (leaf 4587977)) (.fork (.fork (leaf 4391295) (leaf 26940249612297)) (leaf 4538755))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 57990033)) (leaf 99513654485013)) (.fork (leaf 16079734143533146123) (leaf 4227421))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 24] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 41 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(endC h 38 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 21 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 24] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119307817394327) (leaf 84122371432583)) (leaf 85214231748619)) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 92919001325703)) (leaf 807196751205625974773244248070))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 67627683438643)) (leaf 127008023060679)) (.fork (.fork (leaf 911196409186092210184164016208) (leaf 110512261243017)) (leaf 1005262323854377006304043515926)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 4407687)) (leaf 4407703)) (.fork (.fork (leaf 62125695672361) (leaf 452905706219)) (leaf 141304358985919))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 57072417)) (leaf 66526426882133)) (.fork (leaf 76425118900227) (leaf 135804653068439))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 38521659407)) (leaf 114912858284177)) (.fork (.fork (leaf 130307497500845) (leaf 4571575)) (leaf 4268551))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 762606125262424593148619816980)) (leaf 1158785629363639204299945443412)) (.fork (.fork (leaf 57613155) (leaf 30239724199943)) (leaf 128108608643239)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 66524816023605)) (leaf 4440531)) (.fork (.fork (leaf 68725718556701) (leaf 4440525)) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 4440523) (leaf 1138976170440675999679115264076)) (leaf 4555235)) (.fork (leaf 30238247673863) (leaf 64328208916533))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 51, 3, 99] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(incC true 14 28 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 75] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 139104127590573)) (leaf 841863304062539150880236142612)) (.fork (.fork (leaf 4571561) (leaf 14844950634499)) (leaf 85218258313243))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 4211043)) (leaf 52822711)) (.fork (.fork (leaf 4292907) (leaf 464584073995)) (leaf 8246941245443)))) (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 54893079)) (leaf 35736342732817)) (.fork (.fork (leaf 58384665) (leaf 34636696870927)) (leaf 121510062301261))) (.fork (.fork (.fork (leaf 4325757) (leaf 1049828770395719859609753681960)) (leaf 822024830477183337389646970892)) (.fork (.fork (leaf 4325697) (leaf 4489665)) (leaf 136903762043081))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 4456911)) (leaf 52883652708)) (.fork (.fork (leaf 4440533) (leaf 461630923525)) (leaf 106114751766697))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 478275953455)) (leaf 106114751766673)) (.fork (.fork (leaf 69823216672815) (leaf 4260113)) (leaf 136903761928345)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 460154348287)) (leaf 569)) (.fork (.fork (leaf 100617059377319) (leaf 1064700371882249584611597336622)) (leaf 123705863905425))) (.fork (.fork (.fork (leaf 131404458746027) (leaf 1143928535577249675704961974350)) (leaf 134705544077493)) (.fork (leaf 122609976533143) (leaf 4260175))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 75] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 24740957921293)) (leaf 57039645)) (.fork (.fork (leaf 138003407790235) (leaf 42334217674757)) (leaf 4440493))) (.fork (.fork (.fork (leaf 119310502125765) (leaf 42280214599)) (leaf 4555181)) (.fork (.fork (leaf 53332689936415) (leaf 135805726941411)) (leaf 4522493)))) (.fork (.fork (.fork (.fork (leaf 44532435656713) (leaf 4374793)) (leaf 4301323)) (.fork (.fork (leaf 469013799703) (leaf 97318389293101)) (leaf 96218610196615))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 52642485)) (leaf 127005875314855)) (.fork (leaf 121509793800269) (leaf 127005875364007))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 139104933028021)) (leaf 80814775779332)) (.fork (.fork (leaf 107211712913411) (leaf 891386950410702958152473182248)) (leaf 58384669))) (.fork (.fork (.fork (leaf 4292893) (leaf 653673446877058986332691415044)) (leaf 114912724066449)) (.fork (.fork (leaf 31339638497305) (leaf 871577492225609516479219892256)) (leaf 103915459813421)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 43433863553039)) (leaf 58384717)) (.fork (.fork (leaf 136905641205941) (leaf 119311441272983)) (leaf 58384727))) (.fork (.fork (.fork (leaf 38790127635) (leaf 1084509830141125496230477217846)) (leaf 250)) (.fork (leaf 583) (leaf 4456873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩,(monoC true 24 5 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 40] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 5 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 60, 36, 20, 116] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 12, 20, 36, 68] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(endC h 42 true (by decide))⟩⟩,⟨⟨⟨(carry (bothC h 8 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 58384657)) (leaf 101716973494325)) (.fork (.fork (leaf 4391269) (leaf 72019286745091)) (leaf 69823350956087))) (.fork (.fork (.fork (leaf 52828443) (leaf 72019286777859)) (leaf 45501833335)) (.fork (.fork (leaf 95115071037453) (leaf 137997098901595)) (leaf 460288582399)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 4473299)) (leaf 1010224360840251973481320841240)) (.fork (.fork (leaf 42334217707533) (leaf 55040553)) (leaf 119311441764553))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 4588003)) (leaf 461765157637)) (.fork (.fork (leaf 70927023825015) (leaf 841863304062557166928214392852)) (leaf 70922862583841))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 4473271)) (leaf 68727329169461)) (.fork (.fork (leaf 31339772813353) (leaf 1242968575382764907675556167798)) (leaf 14844816416771))) (.fork (.fork (.fork (leaf 88520954880137) (leaf 55974555)) (leaf 906244044492244896076461097006)) (.fork (.fork (leaf 96214716899371) (leaf 105015105872015)) (leaf 47245819920)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 475188568873)) (leaf 46732801122309)) (.fork (.fork (leaf 4522423) (leaf 443777786579)) (leaf 1109271653573446052925511303232))) (.fork (.fork (.fork (leaf 43756789853) (leaf 1257824460501553204927940493436)) (leaf 4571547)) (.fork (leaf 655) (leaf 466194883345))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 55 [53, 51, 63, 39, 23, 119] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 57252663)) (leaf 665)) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 67627817787491)) (leaf 1084509830362490931463398277174))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 4374811)) (leaf 43432789811215)) (.fork (.fork (leaf 35737416622125) (leaf 4571567)) (leaf 53746059)))) (.fork (.fork (.fork (.fork (leaf 4260183) (leaf 112706183602245)) (leaf 645)) (.fork (.fork (leaf 461496689413) (leaf 5021876)) (leaf 136904835915977))) (.fork (.fork (.fork (leaf 141302345441441) (leaf 70926621089889)) (leaf 85214231765019)) (.fork (leaf 1188499817268455153417153937504) (leaf 136904835899593))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 1134023806189564056888371396682)) (leaf 4309317)) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 69826975031351)) (leaf 24740957888517))) (.fork (.fork (.fork (leaf 4260137) (leaf 466060649233)) (leaf 131407277777123)) (.fork (.fork (leaf 4522497) (leaf 4243805)) (leaf 110512261177481)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 68725987057749)) (leaf 98416693764227)) (.fork (.fork (leaf 4440475) (leaf 57629541)) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 1267728283084220674327277469824)) (leaf 599)) (.fork (leaf 123709085196433) (leaf 4391257))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,(monoC true 6 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 128, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 62129856700463)) (leaf 130)) (.fork (.fork (leaf 58384741) (leaf 4211019)) (leaf 96218475782191))) (.fork (.fork (.fork (leaf 4407763) (leaf 56695539)) (leaf 139103322218701)) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 4506057)) (leaf 4227441)))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 47782756376)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 4276601) (leaf 141303956119769)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 4374829) (leaf 51133264076869)) (leaf 53330676293649)) (.fork (.fork (leaf 464449839883) (leaf 56924943)) (leaf 141303956119745))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 5014111)) (leaf 4424149)) (.fork (.fork (leaf 846815668756404478286534066198) (leaf 128107668906181)) (leaf 470758843163))) (.fork (.fork (.fork (leaf 4538837) (leaf 4456951)) (leaf 1138976170883411369896697167948)) (.fork (.fork (leaf 4325729) (leaf 1129071441495734758279226654792)) (leaf 68725987057741)))) (.fork (.fork (.fork (.fork (leaf 4276551) (leaf 119311039013063)) (leaf 57645927)) (.fork (.fork (leaf 444985893593) (leaf 57219891)) (leaf 440690401997))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 35738356146207)) (leaf 111610833232003)) (.fork (leaf 96218744217647) (leaf 35738221977645))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩,(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 49 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 6 (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(monoC true 25 5 (by decide))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 4440469)) (leaf 51132727140365)) (.fork (.fork (leaf 134702591025205) (leaf 4555237)) (leaf 473980461859))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 55466589)) (leaf 4538785)) (.fork (.fork (leaf 14844279480323) (leaf 1158785629363652716749034913876)) (leaf 105015240155183)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 116008879808643)) (leaf 99517413531813)) (.fork (.fork (leaf 53330676293661) (leaf 72018481422339)) (leaf 62128917192781))) (.fork (.fork (.fork (leaf 4407727) (leaf 4374837)) (leaf 62128917192777)) (.fork (leaf 110511187435657) (leaf 62128917192721))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 66528440148023)) (leaf 56531679)) (.fork (.fork (leaf 67626206978075) (leaf 96211495673871)) (leaf 4301323))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 1238016210762704572061983604852)) (leaf 4588001)) (.fork (.fork (leaf 1005271995260933923337441165334) (leaf 136904835899561)) (leaf 141303956185305)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 1005271996146404661023355322390)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 4587981) (leaf 4555261)) (leaf 4276563))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 127008828350631)) (leaf 4456953)) (.fork (leaf 99517816021045) (leaf 139105066262651))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 6] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(monoC true 15 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [88, 95, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 91, 107, 11] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292957) (leaf 4260217)) (leaf 4473315)) (.fork (.fork (leaf 47832447049751) (leaf 70926084087889)) (leaf 871577492225609516479488393296))) (.fork (.fork (.fork (leaf 601) (leaf 141303956283609)) (leaf 56171187)) (.fork (.fork (leaf 4276565) (leaf 54843921)) (leaf 1208304440598833875863278518376)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 4243797)) (leaf 35737416605737)) (.fork (.fork (leaf 51407077454) (leaf 64328745918563)) (leaf 141304224751809))) (.fork (.fork (.fork (leaf 42145980485) (leaf 50064736314)) (leaf 66527500640329)) (.fork (.fork (leaf 4588027) (leaf 95115071037483)) (leaf 140200551833775))))) (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 54628696190)) (leaf 713101822022495500225963294736)) (.fork (.fork (leaf 17043571204103) (leaf 70926620893241)) (leaf 139104127393965))) (.fork (.fork (.fork (leaf 42817151055) (leaf 16084238292916330507)) (leaf 4325661)) (.fork (.fork (leaf 97318524477487) (leaf 127005338427527)) (leaf 46732801155093)))) (.fork (.fork (.fork (.fork (leaf 772530199529286403885239697432) (leaf 136905775440055)) (leaf 1015176725534081272640691126410)) (.fork (.fork (leaf 4391239) (leaf 4366867)) (leaf 4489627))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 4489645)) (leaf 52231030431771)) (.fork (leaf 119307280507029) (leaf 134702322065461))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [40, 48, 56, 64] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 108] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 32, 80] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [64, 44, 28] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20, 12, 60, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 5 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 108] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 53328528777233)) (leaf 101716973658265)) (.fork (.fork (leaf 18143082831881) (leaf 53328528744465)) (leaf 455590388467))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 141303956250849)) (leaf 4407783)) (.fork (.fork (leaf 66526426865689) (leaf 112713163448397)) (leaf 43085619283)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 53328528793617)) (leaf 4456887)) (.fork (.fork (leaf 4473321) (leaf 4440501)) (leaf 70927023808625))) (.fork (.fork (.fork (leaf 56367819) (leaf 66526963769429)) (leaf 96214716899343)) (.fork (leaf 4538777) (leaf 4407751))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 4505987)) (leaf 4227373)) (.fork (.fork (leaf 4374801) (leaf 85221748859011)) (leaf 4522389))) (.fork (.fork (.fork (leaf 4563499) (leaf 51132727140421)) (leaf 121510330736837)) (.fork (.fork (leaf 132503030833297) (leaf 473711993635)) (leaf 4227341)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 57596769)) (leaf 124808194449539)) (.fork (.fork (leaf 4530727) (leaf 61029271330831)) (leaf 452771472107))) (.fork (.fork (.fork (leaf 4538779) (leaf 97318390276241)) (leaf 452368769771)) (.fork (leaf 4227429) (leaf 13745036271623))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(monoC true 27 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [47, 55, 7] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 4342033)) (leaf 95111849844781)) (.fork (.fork (leaf 139105067229307) (leaf 4538849)) (leaf 119309428007063))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 127008962797667)) (leaf 911196408632676376074215096368)) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 4309347)) (leaf 141304358969537)))) (.fork (.fork (.fork (.fork (leaf 65425170161703) (leaf 4211027)) (leaf 4309361)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 112706183602251)) (leaf 57269049))) (.fork (.fork (.fork (leaf 51809779796) (leaf 26)) (leaf 4456879)) (.fork (.fork (leaf 137997098901619) (leaf 55531042086981)) (leaf 18143888236557))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 125906229502117)) (leaf 635)) (.fork (.fork (leaf 53017886822) (leaf 140200686117047)) (leaf 1267728283084220674327277207680))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 48934106603545)) (leaf 4456961)) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 1188490447982663666200514658400)) (leaf 18144022454295)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 679)) (leaf 4497955)) (.fork (.fork (leaf 4334095) (leaf 68726792429613)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 118211661586583) (leaf 140204444672215)) (leaf 653673446877058986333161201670)) (.fork (leaf 85214097530891) (leaf 57826173))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 92, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12, 20, 36, 68] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 41743278143)) (leaf 4432411)) (.fork (.fork (leaf 4407791) (leaf 625)) (leaf 4473301))) (.fork (.fork (.fork (leaf 4227425) (leaf 92919001391241)) (leaf 4587989)) (.fork (.fork (leaf 53008689) (leaf 4292877)) (leaf 4211015)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 69825498701903)) (leaf 141304358985975)) (.fork (.fork (leaf 851768033450251791294590943256) (leaf 125908377215173)) (leaf 96218744414255))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 911196409186092210183895384112)) (leaf 4399639)) (.fork (leaf 4506031) (leaf 37933755179011))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 4440499)) (leaf 4424161)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 136904835915945)) (leaf 4407803))) (.fork (.fork (.fork (leaf 56679153) (leaf 861672761804897222335639683100)) (leaf 130304007577645)) (.fork (.fork (leaf 439213826761) (leaf 33538661785629)) (leaf 1158778375661147563935220793428)))) (.fork (.fork (.fork (.fork (leaf 4260207) (leaf 70925010329689)) (leaf 140204578857083)) (.fork (.fork (leaf 57662313) (leaf 66524279119897)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 4571523) (leaf 140202833862863)) (leaf 4325755)) (.fork (leaf 83022322917507) (leaf 70925010083873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 2 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 22 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 5 11 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 4243757)) (leaf 593)) (.fork (.fork (leaf 55531042021381) (leaf 4440571)) (leaf 1143928535577245169356555534414))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 4555259)) (leaf 123710025179297)) (.fork (.fork (leaf 70926889607261) (leaf 58384705)) (leaf 681)))) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 688339999733882083300511727622)) (leaf 5014110)) (.fork (.fork (leaf 623) (leaf 137996964618331)) (leaf 56351433))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 4276489)) (leaf 1188499817268446144018875940960)) (.fork (.fork (leaf 128108608643271) (leaf 4473257)) (leaf 131405532487823))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 1183547452611514839356069363806)) (leaf 123709622493385)) (.fork (.fork (leaf 53565813) (leaf 58219437)) (leaf 46440415236))) (.fork (.fork (.fork (leaf 4325665) (leaf 101717107974297)) (leaf 4407743)) (.fork (.fork (leaf 693292364427837485998026178580) (leaf 1262776220732490710621275799678)) (leaf 133606032564323)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 4465183)) (leaf 54876693)) (.fork (.fork (leaf 647) (leaf 53331750412305)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 69827243663455)) (leaf 30238650343447)) (.fork (leaf 53959077) (leaf 4243813))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 80] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(monoC true 30 11 (by decide))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 26941055115281)) (leaf 4391247)) (.fork (.fork (leaf 35738356211743) (leaf 141304224686305)) (leaf 5218380))) (.fork (.fork (.fork (leaf 475054334761) (leaf 461899391749)) (leaf 639)) (.fork (.fork (leaf 128107132035271) (leaf 141303419248833)) (leaf 69827109511255)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 131404458745903)) (leaf 29140078370853)) (.fork (.fork (leaf 124802288099427) (leaf 53025075)) (leaf 55827081))) (.fork (.fork (.fork (leaf 4587983) (leaf 88520954912905)) (leaf 101717107974313)) (.fork (leaf 931005867408065628105368862776) (leaf 55990941))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 4407707)) (leaf 55401045)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 139104664461493)) (leaf 41877512257))) (.fork (.fork (.fork (leaf 105015642808487) (leaf 881482221023039860632889884708)) (leaf 663578176264681548157429039108)) (.fork (.fork (leaf 4432411) (leaf 4227381)) (leaf 130305886822477)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 4407683)) (leaf 4342025)) (.fork (.fork (leaf 99515801968661) (leaf 53332555702301)) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 119311307448473)) (leaf 91819355463811)) (.fork (leaf 935920755438411884356153589818) (leaf 4276531))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 29 59 8 (by decide +kernel)),(incC true 20 41 9 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 6 [5, 8, 2, 14, 38, 70] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x93a6d2cd5716b231e463a82cd03921eb46af4da395e236863218b349b3f2efc1424d9d9b16036c3e486de9b371a3c32384c7189a011422182ef06ca058c684858d049d366654186cf060d365e55f8d9717462e9450685630126142a6cbcd551356046c45a8093141a2ea42b14d959aae2d6416681c90f5a35926c9cd8b0b92036c6c98be10605364e39d89630dbd364639d8d8b84be363e49882a5157e36346c78ba51752362a6c7cd8f065e20d449883a9054a2c440498ca30ac5363e08d850b135635545d18a0d193a327c2b18b110e060ea441a4d8d974e2eac6c5cb4d1aaa28346c4c8b51355361e6098b189b0b0d4c22184c69b03356c12a80cd12b627044228b49161617746c084670d3e145c3df885902a20c946858d0d049e0d9431382ef1a0e058c2258d838b1a22f26c0cd5716b2356c6be84d906a60fc416681c91ae61eb40b18d6505de189c1b24d799af212f26bfc9e51afb1d542ee8d7b008a0bbc0b186471ae6131c1f8844309b20d946a0839c9af726cc3478a3d117a35c26bccb71007e1b1c6bbc6df17c20c0a6bac4890ac535ce0d285110e1216346b8c44b1a06093a6b7c2a700e535b655d8d689ad71bf46b4c847093d359e36f8be10605359669c8d3d1ac712c463888569ac331cc63b8d5f8962357669b88569ab72b846acca5f1aaf2d641e14d558f32197a6a9c3c90bd535462da85ea9a9f1acc2f54d4d90a617aa6a5c4af0bd5352602485ea9a8f2c8c2f54d458eda17aa6a1c28f0bd535062f58aa9041134fe2f58319041134f62f584ef041134ee2f58991041134e62f5820f041134de2f5840d041134d62f584c5112934ce2f580df112934c62f58af9112934be2f58743112934b632b86ec9a5709cc3764d2990161bb2693c9e71129349631a88949a47094c44a4d21809a225268fcb2b112934763b988949a370e7c44a4d19924a225268bc57b1129345645288949a2713e444a4d11821a2252687c7e11129343644a898109d9342e44a830509d9342644a888909d9341e44a8b1509d9341644a875f09d9340e44a890f09d934062f5822b020133fe2f58423020133f62f5801d020133ee2f58b81020133e644a88a1080d33de44a84f7080d33d644a810b080d33ce44a8995080d33c656a86ec99df0ddc3764ced8a961bb2675c9f70dd933a632586ec99cf1fe43764ce588ba1bb2671c0610dd9338622286ec99bf1bb4023831499bb1bb4590831499b71bb43b5831499b31bb41c9831499af1bb448e831499ab1bb42b7831499a71bb40c1831499a31bb450e8314999f1bb41468314999b1bb440e83149997135c0804cc982022c244c74cc782020e144c74cc58202229c2034cc3820213ec2034cc18202043c2034cbf820226742034cbd87ba1bb265dc4070b8e040265cc40703be040265bc40714ee040265ac4070d8a0402659c119080d32c64d48406995f17fc2034cad803e101a655c7d9080d32a61f78406994f101c5008000994b101c13580009947101c23080009943101c0348000993f101c3c68000993b101c1d98000993714c41044c998292082264bc9df041132561268208992711241044c9196520822647c771041132361cd8208991701fc1044c89955a0822643c31f0411321644e8208990713d41044c8184122e642f54c7f84121f9c2f54c7d87fe082263dc209153e17aa63cc209061a17aa63bc20909c617aa63ac209163617aa639c209071e17aa638c209122a17aa637c209126613b2636c2090b1213b2635c209034613b2634c209147613b2633c49906293196052831498c72b3c18a4c618e2a0c5262fc34106293176464831498b72a5c2764c598dba13b262bc30109d9315644284ec98a713b42b0889498a313b432e8894989f09ec2764c4d89da0afc44a4c4b841205944c74c49841227e44c74c47841219344c74c458412099c4c74c4396de0c52620c1ad062930fe5208314987b1a6418a4c3b85660c5261cc83f062930de24b8314986b2b3418a4c338e220c52618c33b062930be4608314985b0c5403e86ec98570c5455586ec98531bbc18a4c27862a0c6c3764c25862a22643764c23862a13c43764c21862a04143764c1f862a264c3764c1d862a17b43764c1b862a08443764c19862a103c3764c17862a00243764c15862a2e5c3764c13862a03e43764c11897e0c52607c5d7131d30360f8898e98172a2c4c74c098daa263a603c2f9131d301643c898e980713444c74c0181d6263a5ffc74f131d2ff6401898e97f72d144c74bf98f1e263a5fbc3b5131d2fd64c7884102012fce389898e97e3263c462810097df263c094810097db263c305810097d7263c219810097d3263c017810097cf263c5b1810097cb263c1e7810097c7263c4a9810097c3263c2dd810097bf263c2ae800097bb263c0b8800097b7263c505800097b3263c32d800097af0c541d086ec97ab065418a4bd394560c525e8c67b06292f3e14d8314979b20ac18a4bcb89020c525e4c001156a263a5e3c0010df2263a5e2c001064e263a5e1c69100012f062488000977f02740004bbd959200025ddc70b00012ee60138000976f1ebc0004bb5878a00025d9c94d00012ec600089d5080d2ebe0008629080d2eb6000891b080d2eae0008a1b080d2ea6000866d080d2e9e0008475080d2e96000807b080d2e8e0008aa7080d) (ReplayFast.packedGroup 6 0x12c442b89e50dee3a641fe86ad111614a448887cf08e2131c3238a3d049e29745ab83f91b2e1684152834d1b453cf67448a6a9e772f8436f89971d2e04442908f3995363cde42480f70cca2d4279ac8bd0bb93cce0b189e49e632f8436f8f21132d3cbe0438b471e3a2092792cf250bee265a796cd03107604842254f2b9d1a143a794c63f1886280c40f8f2784da2b146144f258dc62c5c14187a109423642791cb4d14193c8674b852110922d4433280f71536044441482550c6e19e445485e309be05e403b86a3069a1f2457886431db228d46ba8b11166a0a9476a83249e3f17541054f1d91be0e0278dc46d11453c66704897e9e2f38641024f15840a0fe2789cd0b049d3c4665f8cc3198a38cc490882d02ee051a787c2bd1e1b265c10e88a913093c2e63f84789e0f1d542ee89b310761fd457d8b770a523c1c42b8e991d3e1ab434784b10a2234ec1f884d907393c264d78c1d06653c1e69b8d3f09620e746ab84d906a60fc42218511098e191c3474f059c36341c1fa87dd06fe2c1447f862b1c2632d465c8ce09e071f9410e4cab8bd232ac1884f019886372457f826c9dff364c290884916a2199407b8a9b0222265a77ecea916213bee57885c90a423be6424899716a204443328a9b01ed3bde64e85629deb190c43083029de70b1c778cb510cca03dc54d8eef8222265a776c8d305461aac65e8e1b07aa1d9477282049d6b3ad45cf4eeb9d06141c181804b1886372441b826c9dd339f419189ff1c2a0622773c3f91c3238f40e983109dcb102476981fe9dc7386c72b837507f233a471e80310de60c4404387eb11be2092770c42f08053b7e2098177141d3b76721898a9b1b38f436d4d75975a35d46c64edb9c060cc4461846c9db30f7c3be864315e221843e48d669daf1aac4c54ed5994232946cb4ed39512088a768ccbd1a5a141c1c688f49d9f10045cf4ecd99ce32f467b8cf315323b044f94ecb91be2bca764ce49091620dc45186db0b22012a763c42f09453b1631f8d689d872a242094ec195e6237c5c94ebf8baa17d275ec8b11ad13aee1c08eb991be092a75bc7511d6b10040094eb38db63ac65cf8eaf88022e2a6cecca7194a2c445d68be91b1a158c6ce84891ace28d43e48ead0ef936c6028882903fa36c4290884916a2199407b8a9b0222265a6d1cbe117c61b7c58887c91b453ab657886429d57362c2e4852103f93aa659a82a49b2307f44e481e11b213a9e6838d0b0896093c51e81209d4b12c41b28d571d470d4c2214ea19d32215a6c1cd071a16360a74fc2cd06a6110c263864713c93a7629486ad09613a6e12a80cd12b627044228b49161617743478da70a220fc426c84670d3e145c3df885902a20c9274ccb590f59355e6ab81c89ab3356405c4e9792c636426c5c0db1b15363e4f88d8e9d2b1e645284d69858235a2749c0af15b13a4638f83489d1f233c28d4e8d82622712745c61904793a2621d803a9d0f2db43e24e8587b62582741c5c303b53a0653a86c29cff0b7c42e4e7d8976035273dcaed0e6d39e61b488f09cef14fc0ab4e75889e014a739cb310ef139c61d1892a9cdf16040cb4e6d945e19fa735c29f105d39a6242808c9ccf045c4d24e658bf608a2731c41f003139865be87d49cbf0fac4b84e5d8ba207aa72dca830d9d396617a88729caf132c0724e558b9635b2729c1e51ad9394653f8d6c9c9f1b246b64e4d85d635b2725c86b1ad939266b6849d0dd933c66788d6c9c8f18546b64e45847235b2721c4371ad9390601b8d6c9c7f2da46b64e3d8f8235b271dc3d91ad938e64af8d6c9c6f16fc6b64e3583ae35b2719c3291ad938c66b688ad1ad538be6b685011ad538b66b681131ad538ae6b689a11ad538a66b682271ad5389e6b6841b1ad538966b680151ad5388e6b68b791ad538866b687d11ad5387e6b683e71ad538766b6896d1ad5386e6b6884f0dd938666b684a70dd9385e3cc80889c2b1bd46b64e138f3215542034e118fe635aa707c45b1ad5383602d8d6a9c172ce46b54e098f0235aa703c3ad1ad538166b5803d0629310e6218d6a9c0735ac3e383149c032bbc6b54dff8e7235aa6fec36b1ad537ee4798d6a9bf315046b54df782b235aa6fac9ed1ad537ce3208d6a9be3096c6b54def88a235aa6f6cd6d0fae35aa6f5cd6d07da35aa6f4c9731ad5379e6b585d31ad937966b581ed1ad9378e6b58a851ad937866b586d11ad9377e6b588751ad937766b684cd1ad5376e6b580e71ad937666b58b031ad9375e6b585511ad937566b58b411ad9374e6b582e5062937466b58863062930466088d6a9b9f35ac17f8d6c9b9b136c6b54dcb81e635aa6e4cb0d1ad5371e3ab8d6a9b8b0e246b54dc3921235aa6e0caed0e6e03f26dfcd6d1ad61c7c26685d30692219c3d24dbd8e6a16f430882bb13fe063a6ddc8e9064936e60098db7880216626adcd5b1aae2d64022862706a60d9416681c90f5a35826b7c8c31ad6310c61f8d6e9b6336446c585c912c6036c6b34db593ca1d542ee8da71a1a342c6838647098e36d46ab8b591ab6343468582cd039236943d6839d1ac213641b283f10c4e144417781631b6136d61a9804508860bbc1b281631b6731346c1c44b1b06093a6d8c58d049d369e4d98d0b1b4d36be16f885d19ea33e44dc4dad8d5a14a26d5c2ab049d36a64d98da7947a)) (q (ReplayFast.packedGroup 6 0xc47ae4f4f94ba0fe46c98f4f132d3eb63aa804b08ce292c7b6818f0496020c58283811f57284c1374fa99922047a7d3c17900ee29526b5ce691ad53e366a08f8d06c93e965d18e5917c22e944708c1316322234571895d096a2ed411b8bb3188613841aa865304da2a3c43886cd1d063c0437282cf0bde0c2c25586e701761f2c5748707076230544e1861311f21d1467a8f991e66395c0fe8f9d1a16341c67a8e7717ce2e9c5d1824f0b1a22f42258c4d1b8231f47d28f331a0e342c127858d1cae07f47ce88bd089631345f3806d18f93e967468f2b023e278c6488c8d107a29f47d082509f47324453e4fa19cfe05027cfcb0b16913e766538ca51e623dc62ee875508ce33e467a8cf3019a3db44ad824b13822c144228381169209bc4838a131ee135b6351834c9ad7121c4188d6b02ce35b27cdce7f048d3e665d18e5917c22e944708c1316322234571895d096a2ed411b8bb3188613841aa865304da208c4e1861311f22e9c72f889f1e8a0e543a08f929f2f2e1c7a3c3351ab70694799cf3305de01146ad8d9506a53e066f786609b1b30547c8851113ca366c1a98d591aae12c4795811f1c9234b44f18e9312a2031472589db0a5a2c142f380ff1c82391472388a307f2221c2be8f659eb2363a7b4cc4319c633941fc8f510afa228c6f7861b0cc134960668f6d12b6092c4e08b0502fa292c1c0818f064609ba7c1ccc9198e23fc45985091c253e4e5d18ba518262c644468ae3104623e472f8be1174e0c8427083550e0e1ee45bf8c1518860dd43a28bb51ba23e4c6268c6918de37a46fa8f3d1e553e4e1ba81fd1dfe20a40288ba3174a304c58c888d15c6208c47c8e5f17c22e9c190889f010239fc37282cf0bde0c2c255875909c20d54383887115fe1b347418c1517ce1d1472d8c7d189e31447468f931f06356c1b282ef1e66069419a8b871eee0c9431b8d251dfe30546638cc91e923da4347837f0a22090c1fa83f101e209d40db8343006a1afc4748193023e3a4c4a88f65105218dc066895b13821a7c5258517031e1efc42c81510cf228a422f89ff1ea2228c5ba83f919e233946c64d25873a0bf47bf82750a2206dc2c68343049e00d452e8d250d7e27941fc8dbb1b360d4c6ac8d931aae14842588f2b023e29547248d2d13c63a4c4a88077132e03140bc8e4b09be276c2f1852d11522c142be85e71146390468e86e89f272e946098b19061612ac3ac8c4f0dca0b3c2f78be718fa32040fe8e6909c20d543838c151cae3e4c7448f2a9f273bfc4148be71f2634346a08d9513ca0c941ce83530c6e3e047c84f9398a23bfc4148c1517ce356c1b282ef1e663e4c1b28c1517ce342c7a389e516923cac08f89e31d263e5c67c8cf3194e32947988f49019a369c4ad85dd13821d542338a4b031e3d8c1258b050702118a7cbc39d161617746d38647098e110c1a98d591aae03142588e4b1c9234b44ed81430a5a0dfc58285a90bce21345504f93864a18dc7c6839d1f2214442c6824f1a4a27946cd83531ab2355c2588f2b023e392469689e31d2603147258aa11f26276a7cac38104dd3dde5f38ca71a163b547bb8b11049e0a941ce858d166a14447bf82550cf23e142a288871b7a2d2458587db11fa012a7c9c5e711be14b27c8c0cd12b627044228b4916160fc43ed84d90096119c509806b1f1f240c1c0837f160a041c1258e2f1ed93e3677f88290c6e331c6648cff1e923da4347837f0a22111c1f880f104ea06dc1a180350d7e23a40c98f6d1ecb119c3aa85dd1eca36a27b6c0cd12b63db44e04f7d8eaa25ec7be4f8b8d3e3e260a885171f0f1efc42c4f85897a0f7c1a68f579eae1a8a7c1cd0d1a8236544f28325073a0d4c31b8f7f1f03366c2884f7f819a256c4e0884516922c2c1f887db09b23df602584671496117c0c74f7b8f7e119c7bcc69f0a2d3dde6538ca51e623d240668da71eeb256c2ee89c10eaa21142338b491496241c0c7897b08be012a7b9cda91ee325ec0254f6f888635640624f4799f233cc02887350b7a3d1c3084f6d9496063c1918f629ed719e451488a91146178c26f86df02f23a5c03b852114aa0fe470c8e3d06213da65c888ff198e33247098b571a1d3d164e186cd11c22a3c5d28c131632223457187cb0dca0b3c2f78ba31cb22f844ae84b51cbe208c47c8ba7113e0c840408e7710e22bfc6218be70e8a2ed46e88f4506ea270c36688e1174a304c58c888d15c61b9416785ef174639645f0895d096a397c41188f9174e227c19084e106aa1c1c3dc8b7f182a310c5f386130e8a2ed46e88ab915ee31f46268c6918de37a46fa8f3d1e553d1653e8f4500da31f27b3c5d50f213d9652e8b5707f2365c7b082a49e8f0aec7a3818f07022c141258f63964e38c43b74f619b46265c1a686f70b420ff42388f5f911624427aecd8f1eb70fe47accaf10b92148452a8f5780ee3d564cb81791ea722a42f184de9ea32f8436f89971d2e3d3e45485210bc629547a6c4df02f201da7a5c42f034d3d2669d84b11b0b27946ab8d850c8d3bc677882c69e8f014439a85bd0c22211415d89c1031e256c0668637064a0c8c67a84629c5f331467c8cff1a66084a715ce2b1c5e33827a2ce7f111a2b8c05d84e106aa0ec45bf8c6918da31bc6f488dd1bea3d0e740883c9e8304845494f3f998e332469d8d3f132e) (q (ReplayFast.packedGroup 6 0x2e9460988e116322e8c72c8be1111a2b8c4ae84b51cee2ed411b8bb3188613841aa865304da2a3c43886cd1d063c0437282cf0bde02ec3e587070f720ec45bf8c1517ce270c30988f906ea1d1472d8e571ba20c947718e711e8a3edc066895b138221145a48fad189a31a46358c6d18de31dc6b98de907e237ac7de839d161613642ee8467101a1a7c28b87bf10b2054433c8e8d1e3222f42c6824f0a6615e44ec8f9b107a070452b8af711713c666268be10896386c0fe89971152178c26f817900ee3c64671898b1dc2354a78cc3f914aa148474b86de9f5b2f9c63e8e711d1a3e8a771cf33064a3e945d28c1311c22c645d18e5917c22234571895d096a39dc5da82371766310c27083550ca609b454788710d9a3a0c78087070f7230545f389c30c260dd43a28e571d1a3b8c0668fad12b6313463b89c11ae621141f88b491e320e747d584d91616240c1c084670fb60dfc5828a4b00962a34579818f0646284c6a98cd319aa23d465d887a9f5b3e5c5d28c1311c22c642708355176608dc3298f01176a310c1368e830d9a21c45478fa517ce1d141ba88f90c26270c74683251cae3eb45d28c1311c22c6418584ab0eb2313c37282cf0bde2f9c63e8ba70dce37041928ba31cb22f844468ae312ba12d405d87cb15d213841aa87070762305469d8d4109620d946ab8f490d1e14441f880f104ea06dc1a180350d7e23a46c68ce319ca0fe40fe8f510afa228c4a8806d023d363603689e519fe33f460a8d8d06fe38ac7448f2a9c5730546098245088e11bc1018f6d08ce1d542ee87db1366012c41d87f515f62ddc3928f2b023e278c74980c500ea28e40d08e2b01fe388c7128ce09b1b39645d18f831cbe2e8c7d18f2b023e09441b889e3191a39fc41e81409f5b0e7417e8275036e0d0c01a86bf11d22f9c5d28c1311c22c6437282cf0bde2ed411b8bb3188613841aa865304da1b3463e8ba31cb22f844468ae312ba12d40368be7073a2e9460988e116320c2c2558759189e1b9416785ef176a08dc5d98c4309c20d54329826d0d9a31f45d388710dce37045478e83174639645f0888d15c6257425a8f010f962ba43838c151386184c47c83750e8a395c7d18f2b03fa09447448fac9a4b1a7c28b87bf10b227a460a8ba31a4a01b47d18251189e39fc6c64fbf9c3639544ac8f2e9f7b03344ad89c1108a2d244838cc7199233f467f8d3b1a7e12c442b89e51d321ab429487cf098e191c6bd85dd12f61d54025846714963db40c7844704960dfc58288ff036a18944098a1300ea2d3c22080431c2a029c6588e129f6f18dc7db4fbb91be204a7dcce771cfe2ae41238c9314f93bce6c88efb1b1e3bcc4434fb790523bfc0fe4cb385ee2c1a6a9c1a709260ab47458d5319663cac08f8d1707a229aa78cccff1a7634fc79f84b110ae27946bd8fa99d32191c7aec6ad098e14a43e74d8d982a3cac7448d8d03f93eb673f8d8c9f5703344ad89c1108a2d2458583f10fb61364025846714963eac0c74f3f819a256c4e088451692241c2ee897b0eaa012c2338a4b1eda063c1258b0507023eae1918faa9e9f1fd441d4f8d898e191a771c63710523bfc0fe4fb3998e332479881fc9967069c117842909253bbe7778a9a9f3339244ed4ef39dba3bcc1fc4edd9c323b727d2cf33174639645f08ba511c2304c58c888d15c6257425a8bb5046e2ecc62184e106aa194c1368a8f10e21b3474186e5059e17bc3e5870716fe30545f389c30c260dd472b8dd103fa3bfc4148fa5064a18dc066895b138221145a48f991ce2349c6598d930a4221245a8866501ee3ecc1ce8b0b0bba093c2c68511117a0fc426c84670d3e292c28b818f0f7e21640a8867914523a347d18c7d189a31a4637844b1bd234ac72a89971152178c4c284df02f201dc52a83f91dc60b2c4518def04393e667d288e1176a08dc5d98c43174a304c58c84e106aa194c1368a8f10e21b347808f991e660dd40fe8eff10520c9431b80cd12b627044228b49176a08dc5d98c43174a304c4708b1909c20d54329826d1d062f9c47c87451cae3e346268c771ae60fc40788275036e0d0c01a86bf11d2064c7a780cd12b627044228b49120e2a4c67f8f3f136604842ee897b1f5a112a7a7c39d161613642ee87db08ce012c34f8a4b0a2e063c3df885902a219e4509832304de0e04582824b104a3d3c127858d117a112c70d8d2b1caa3d727c6cf9706ea07f477f8829064a18dc5d18e5917c22e944708c1316322234571895d096a2ed411b8bb3188613841aa865304da3a0c37282cf0bde0c2c25587590dce02ec3e58ae90e0e0fdc1d88c1517ce270c30988f90e8a2e9c6e08c7d189e31447c6839d05fa09d40db8343006a1afc474806d1d1a3ea4646811e9f5331440fe8e77182a2edc72b8dd117463ea453e82511cfe36340a08e891e3220f27d1ce7700da3e8c08f4fb5960a0e045a34fb39f6628247cb88809f67331c6648cff1a82384c6cb88ff0da60a941bf8a890806111c23e85f31a1e1bcc6288e1b1a563d8c0c7893f068600d435f88e903263d841fc8ce300620c4471480869f6310bc19e4f03932e1bdc6648cc71e060fe435582cb1b2e087415287e51b46137c7d7c34d02f201dc3514f03932e1bdc5f086df1d2e14846648cc71ec2295415280771b2e05e41e08f0309bd3d767748087110e) (ReplayFast.packedGroup 6 0x7f27b5cec712053e5639a85bd0c2202a43c983870bba25ec585804b1692211415d812d031e0a5c7ca8f629f2713642334dad9cf638ba778cef11b213dc628286a104b13eb66e88bb3176a184c11b8f191e7e310c5f380cd12b627044228b491f5a35c4335856d04da2b146144fad9ba22ecc5da8613046e3c6479f8fad1a1a0d947b889e5019a256c4e088451692241c5498d0718ca112c090883b0fea2bec5bb85291a16310c5f38ac504da19ac2d686ad1b5a12c469d839c9b1b10043a84fa998ee34ec69f84b110ae3ea44f24d71920e2a4c6268d7118ee3e8c2ee8b0b073a34ec69f84b110ae27944a587f51aa7214457d89d312d135c6118883b055604846b84fa39f2214a43e784c7189a35ec7bbc64713c93e462d684a90d5a252c6b04f9584962c145a98f949ee32ed411b8bb3188637443098c290ce20b3c2ab826d1d063c042b685ad0e8a395c74f8da71ee13cfe6218c670d9a3e96614826d0ce220e42ab4fad9e32310c11b8613176637447d68f010ca6155c1aa82cf121619c46148c65189d3eb67d685050d4209627d6cf1917ce2f8411b89c30c261d1472c8bb5176637445d28ba3116235a47948ae312ba12d47be8355001631f46e88bb3176a310c7d68dd117662ed44588d691e522b8c56187cb15d2310c5f38e57174e3a0c5628a8f185211dc2b683550b5a223c6e08fa51cfe2ae47ae868f0a223cfc7c8839c9f4b2f9c72b8fa5073a3ddc066895b138221145a48b0b0bba26cc5d1868f0a220fc426c880d0af228f4127853304a23a347d14fad84da194c2ab8355059e242c3388c2918ca313a7dec5291abf12a4356894b1abd3b8e17b872a9e5f386c7974fb580623ed26bfcbe71afd3ee673a88089f7f2abc7df4f7d9886194c23b8f269b5b3ddc066895b138221145a48b0b1b5217727aece9f06ca34e47ae89e49f233e4473b8e7100da29f27c8cf911d1201b47954f3f9cee33fc69d8d4109620d944f286ad0a522ddc57d87f5107626cc79f8e7100da29f27bbce9f06ca279469c8f5d8c8e3d742584fa5819a256c4e08845198e332467f8d3b1a8212c41b289e50d5a14a45bb8afb0fea20ec4d985dd1e7e1d54233880d1eda15e4223837f11fe23947094f199e32329465381fd1e623ccc78c89e51a16341c7d28bb5046e2ecc6218ba51826238458c84e106aa194c13688710d9a3c045f380cd12b627044228b49120e2a4c7bb8c4d18ee112c6b9824f02423dfc51e839d0c8e34ec69f84c70962215c3e78e991b593dde7998f1903fa3bfc41480511a1a3e945da82371766310c5d28c1311c22c6427083550ca609b443886cd1e0223e45d38f7706c93c667998fa5176a08dc5d98c43174a304c4708b1909c20d54329826d10e21b347808be7064a3edc066895b138221145a489071e32313463b8d731efe0e7469d8d3f0962215c4f28e990d5a14a43e784c70c8e35ec2ee8f7c9e3339641ba88f90c2608dc60988e1174a2c64270835502ea0c947db8fa51d022e8c5f0888d15c6257425a8bb51766310c329826d10e21b347418f010dca0b3c2f7830b09561d6437380bb10461c1c60a8be713862e9c6e08c7d1e322e9460988e116321b9416785ef17ce2ed411b8bb3188613841aa865304da1b3463e8ba710e20c2c25586e71b823e945478ba31cb22f844468ae312ba12d478080bb0f96270c7388fb91dc614443478fbd1e8e03344ad89c1108a3eb47cb82fd0cb225542bc4ee3819a256c4e088451dc60fc4078865912aa15e278ccf191cfe2ae46a987411b1a3e4c0a08c8d1d1a047a6c6cf97189e395c1928fb717ce2f846c68f49073a3dfc17e851104ea27940fe8d9b1dfe0d4c6ac8d570962392469689971d1a3cac08f8e8913c63a4c4a880c51c96276c2968b050fd63dac0a888590f7e145c3288faa9b1b2f9c78c80cd12b627041928be10d1e14447bf839d1a761b7c4cb84b11aae36345f3868f0a223dfc1ce8997064a0fc40788275036e0d0c01a86bf11d2064c37b83fd111624442388d4106ca27945f086df157239fc7408ba7174617743ed89b3009620ec51e81fd0fea2bec5bb872511fa154c44380c51b1e1cfc57881410f92397c1a6824f1f060c842d0837f1ed20fe42018e1903a63c526c6c75508ce1a7c5258517031e1efc42c81510cf227fc45488870bc6363c26f8af102f235b40fe4fab8b36063a7b5ca29114633947b54d5391c22ed411b8bb318862e946098b1909c20d54329826d151e2e8c72c8be1111a2b8c4ae84b501761f2c4e18fb89adb1f2403b8d6c9e8b0d343e44f199e8e03344ad89c1108a3c64288868f1e920e747d68f971e8e0bf4233865909b215e40128f449e3303344ad89c1108a3b8c1f880f108ce19643aa85790fb63d162c9804a9f733d147dc4fbd873a3d266a08f4906c93eb6525818f0d36117c2bc804b101a009426c4ee39496063c34d845f0af2012c4068d258fb61d526d9c59b0a2d3e9679988e1176a08dc5d98c43174a304c58c84e106aa194c1368a8f10e21b347418ba31cb22f844468ae312ba12d478089c30c2623e41ba87451cae3e946838d0b03fa3e746d981fd1f3a369c5d38ca71a1a33e467a8ca5174a304c58c86e5059e17bc18584ab0eb21b9c4468ae30f962ba427083550e0e2f9c5f08dc118fa0d947a4839d1b6a119c4cb8d251e421b7a7d2cf331f4a)))) (q (q (ReplayFast.packedGroup 6 0xc8c19283f102a2356c7db86791fc6112c1a983f91caa3efc6ab8f591e5e12c46c78e89110e3c247498fdea0230a5c808901308ce1a7c5258517031e1efc1918859202a133c06e8f3319ee0c9474681510cf2405c1918d051caa3efc4f283651e5e191c74480311e12131c1fc8e9308863d641a98d8f1aae221c7ef84b0a02f112c45e8ff5202e0d4c6ab900d0961405e80b8d09049d405e1b28443098e191c4f25015819a256c4e08a4b031e0c8c3a8889b0c5e09bc7b686311b5940367298e4906461b5c06e835913b63a4c7848e89168e0e04582824b2019404e26c83f11ab63edc22583531ab234143798d5713ca0d942588f071ca23cbc74487bb12b2031435b8f08a02321145a48b0b0bba26cc621868f1d36369c51e8511117a19e41f8844b09b2386c37984671496063c7fc8e5507f23bc47ac8a291b1e221c7748447049618bc1bf8b05099e23fc1c080dd04de3ccc3f8814b1976336c7098f111bd638fc807c661114540367998f6319763314665500b82a20c946798cf51e662354804cec70e7940164cb8be10dbe340467e8cc9198e3d4445483f90bc6338c26f9004a00f03344ad89c114963db40c7862f0646133c06e8f32a00b05e403b86a3069a368c3e482a515e2365c6c7814b0d56221c46a8edd1dc33b8425150038de634fc69d8d0119fa284c7998af3160a0e04409854f168e2d3c03a87bb12b211047be4f6b86c201aa7dacf511e660fe47da8af29ea701dc0a881790cf23d4a7f0ce811d060fa40c78e870d3619442bc80c5022a29a45b54ff79fee321c746811e9fef16b4066895b138221145a48be71ae22f9c7fd84670d3e03344ad88cb052e3d7434785111d060b344e08845169237447fb83790b463f84066895b17ce3fec233869f11960a5c2d189c1108a2d244838a930462374467e8d011e7e0aac6278c511c22093c4bf85d913c23a241a78f6b00d53f861ce8b0b0bba1f6c4d9804b107628f46278c511c22093c4bf8d0913c23a244f2836500d61fd41c08afb160a2ddc29685290e4a1ab42588e491a5a3f844ed8e4b13c603127fbcf5d0d1e14441f880cd12b627044228b4917ce3fdc1ce8b0b1d3613642ee867908ce26cc34f8a4b107628f4465818f052e0c8c2d18ff907f23d646c78887049e34244f089e506ca09bc3fa838115f62c145bb824b0a523ba43568e5309613ff62888ffd1f6d400669f8d4110ae0d944f2894b0fea12a478c4fff8a52215c4a584a89acb16b416683530f9e110c294836509521ab44a58d649f6f14446ad868f089634147db4ffd9b3627927fdcf5d0d1e14441f8875509b217741ce89b31e7e20ea7fcc5a31c32338c12789e103a629740358fc104093f8e191844b1a5639547f14ff7819a256c4e08cff1a023cfc41d89b30bba1d54233869f14963db4465818f0c5e0a5c26780dd0646168c799c54719be05827e1ce7d1f853d1e7a380249b230b1c6c84d739e6635ca7cbcf9705f9356e6ad87089feb3ccc2c64ff38ea210041404f8584aa19e47c28ba71b1e151477d88290c6e0c946538efd1da9357e2d68d5e9fe3191c4f24fc79f8e274a753cc4d1d4d360e7998c4d1b053fbe57d8b7706c93fb66838d0d089627941b2812116ee20ec57d87f49b3b095433c84fd07fa222c48884710b423bc47ac834d1052190c31b83251daa3aa46ce4f279e4e2d1a7f5c0030a921fa27f4c3251fcf18dc4144fe59a5e34cc1cc4fe380623cba7f0ce93147e047a7efce491a5a394c4ed8ee906b23f76200862e9fb7390c5408ce90e32262c7ecc93d1faf15240014fd59d0e1f0c648823a9fa7228c0e8846c9adb3eac0a8867911fa22a444385e31b1e137c57881791ad93eae42c87bf0a2e117c7d54fd193c201aa7dbc3651e6327942218f8c9f9336b47b64fcf88ca047a793c4d31e3e2a8a7bece930c9d35fe34f8d7f08cd3cfe69d8d4109620d944f286ad0fea3c662948fad96ee2bea7c5c4671f153f2e7e58fad1d0237445d98bb50c2608dc78c8f3f18862f9c47c8bb703fa3c9423f8f7d18d23c9c6b88b491f9e39f44388dbc9efb37445d98bb51efa0d544858e8118862edc7e48dd117662ed47be835512163cc46328c4e9e6337445d98be703fa3cc41ce8f2508fe3f3c5a48b0b0bba310c614856d0b5a3a7c7db83249f9b3e7c7e74dbd973609b418b866702d53c9e6218f269d3f34346d38e9f06c93f3e12a86791f0a2e9c7e78637089a20a46de8fcc9f9f0c946538ed51dfe2c441528829166a01442a28dbd110d3f3677d8d8f110d3cc66638cc91e613dd67ba80cc9f9703344ad89c1108a2d247d68dd117662ed430982371e323cfc6218be71f9635c4793c66b0ada3c9a7e5cdd117662ed47be835512163a046218bb71f9237445d98bb51efa0d544858f3f18863f2c5f38bb30ce215b416785ad0aae0b347808353189e3f34066895b138221145a489071a763504258836513ca1ab42948b7715f61fd441d89b30bba25ec3aa804b08ce292c22f818e9f9b0e747bf85111b3627927e5cc2918ca313a7e4ce7d10e209b40b584ab062e2e6c7088c4e9f8f215c7e2c94b10a13eb66e88bb3176a184c11b8f1918862edc7d68e7d10e209b4329816b0aae0d5425582cf12160c5c3388c2918ca313c7e1cc6918da00127e0c0ed1c5705dc2044f698baa134a7d6cfad1f6e0c946528ca71e62) (q (ReplayFast.packedGroup 6 0x16b416683531b9208dc33882cf0aae09b414884ab171a207c5718ac308ee0d5448585b711d6270c47c83750e8a2edc72b8be71fee32446388c7301c60bcc7ba89b3107640041ce8ffd1efd324672b8bb70e8a0dd447c8613138608dc7e5863f1ad222c447585b717a2374462188e1185215b423b83551216207c5718ac3052212ac5c68dc90ce20b3c2ab826d1fee16b4166800b019a256c4e088451692241c5f38d711eba31f47fd868f08ce20342888a4b19222f9c2b685ad1ff6119c34f85170f7e21644f4819308ee0d540058c7d1b922f446218671059e155c136841d103e2b8c28c8a930462026c5f08ba7198e34ec6a08f3f0dbe2c444cb84b106ca279441d86f70d5a017c4d983fd06e625ec44583e51222236c23881bd15b635e47f08379009623f44438d8f0a8a2bc459a87c9054a0d3476a86a31ea60c92648c39d161617743ed89b3107628f464883790096154c7928c511c2225fc1278d0913ca0d943fa8afb16ee1c944f180c49e4b11dc1aa890b189d32463a28e811b9208dc5e88c430ce20b3c2ab826d1d06107440f8ae30a3211dc1aa8ae5111e1cbc7e5863f1ad222c447589c317ce2e9c5d183e91b82063c743869b0af204545b58c8d11ba39c43194fb39f660e746488c731e4a31cc5e88dc91886318c645826d0ca60d544858c4e9e4b30a4338856d059e413c2ab826d1d06038c17981fd1e4a11fc6d88ff10c6e0c946798cf519f2369c7ca85dd1f993fc64148efe99232f9c7d9839d17a237246218c911fe207f46d887350b7a18440548793070e2a4c82b8637064a360c75389e50bba191c58584c716921f3c422852920aa3e4474190589fe331740fe8ff117ce3ecc1ce81fd18ba2f446e48c430cd609b47418f850c6e0c94683844b20aa21145a48b0b0bba342c45e8ff5049d3e160fe88291dfd3fc67f885ad17ce3ecc1ce8db10e6a16f430880a90f260e1c5498d9d07f23e144438e4319c638647468bd11b92310c67a8cf71fda3a7c29485dd12f6357c3568b0b09622d24422812d20aa0a5c741826d0a0e280c2d1804b15c616e428c8ac31e1200e47448e8506223b8446a4ff1864a18dc4148efe99232f9c7d9839d17a237246218dd1185211dc40f86710ada0d5457182cf00162b0c2ab826d19223e4429487cf098e3fc40fe8db10e6a16f430880a90f260e1c5498ea7064a18dc4148efe99232f9c63e81fd190216b47ae8e8317ce3ecc1ce82551e4a36747c283f9110e36c470c8ce31c861cd42de861101521e4c1c38e8d1e56047c7448e93192216e44a8831108062e7c204837f099e2a2425181dd0a6e2e2c14080ed20b61a3c28885dd0fb6369c02583250c6e0a644518cf115021b6a82dcb0b1692211409682970b46416c47e8eff0b3e28a4828505b809625ec6d485d913c229740a689cb00d60d7442f50598cd609b282bc1fd10523bfa82acdb10e6a16f409682971b3a0fe47c288871c8618fc6b48ce31c3222c42d1905519e633d467b8f330e7a2bcc1bf8b0509461fac29189b513154156192863710523bfa829ccf319ea2012828ca811145413e6b284c70c8e2792826c75509b217741ce89b3200220ea825ce7d081535861668d571d323582824c9db028614b41bf8b051722179c07f87bb0d76343a806ce8d019a256c34f88cb052e168c4e08a4b031e4054267900ca08f1bcc7df50459d1a070452b8f08a08731346b983f10eaa13642ee839d1f5235ea820cc4d019a256c4e088451692241c5498be71d4e35ec19285dd0eaa2c2c233839d0d3e145c46587bf052e21640a88679200940c673e8b9a9e333d7469d8d41200a12c41b289e50cf21ab478c9030a07f313c63e87590cce085281ec5d5043140ee34f846709b235cc1f850398afa228a804c7bf10b205441928cf319ea33dc79990090a4535f638d88cb0f7e1a7c42c846702a236d419250379b4e177281ac0cd12b627044228b4917ce40d45f38cfd1a0234ec80284b113ca19e46ab8c5d206e0d4c6be503788ce1a7c28b87bf10b2402a81ac39d1616177462e8d7aa01f37ac71e900ea0671a3c28887db12f61d546d38f8b9f160c92818c7f51b5220ec2ee81210eaa112c2338d070d3e3e267c48324a05f1a3c28881b717c21c6c46587bf0d3e166c42c84670eaa17743ed8da7064a1b7c4cb81510cf222a42f184df02f201dc351834d0f922bc46c7888713fe23f40c78379009540b60788f9707e20e742888f490d1d40ae747884ca05303344ad88cb0d3e119c26c8a131e8e012a813c69f11960a5a798cd590e4a365479883649f1b3e344f25025967e2a042cf50238b3e408676f86daa03f265c45485e2a03b03142588d570e493dde3e784c71eed406e74289ef11c6215a80cc07508822d3a80bc6791d2618fc6b488b1171603741408f330fe2167c03a8cd319ae336c4f7896510ae09bc4a880ed1512102477f8a2911462a044438d8f1eb20fe471e85e1085a262a6aecf5d1d3234147df89e506ca191c263844306a635646ab80c509621adc6ae4f2f9a0a3cbc1b28e51088612c46ab83529f7f39343dd8f2ea0232f9c1ce80cd12b640442d1829711961a7c23384d907e231746b9501198ba03344ad89c1108a2d245f3839d161617746e48bd1188619ac1368e83131a2c7c61690111f2e09d40db871b11961efc34f859b10b2119c0c78db509b2) (ReplayFast.packedGroup 6 0x28f441d824f1a1227941b28fad0fe93f3e6308fcea05f3ddc4f28647098e40bc1898fa31ac940be7e18b9b1e6240ee70580c4a05b383c5cd4f219cb62f4452c8f01149a280c3398b4a9d3f39b472185ad0d5a357c25881331fa63c6c0628e931c961d2c4de80fea06b1cd42de861101521e4c1c38a9313ca3cf42948b8b099e1d4467a8cf3206a338c71e8e191716133c5cf83111d121d446858d0719ea33cc2b6898d1d3e3c848168c63089622f47fa824ea05b30a41ad8f2a9d3f263448c856d13ca38f46718e191a1a33d46798b8b099e2e7c3a8831113163a2473282cb1e42360c6d38e9f06ca191c4cb8e99098e22a4221898506a608746ab84b11a6e215c1a5902d182a1194119502d98520d6c79550359f22359426386471b4e3c8639a85bd0c2202a43c9838712f6012c47e8a1304dd40466168ce09f4b07f47d290111e42265a6d5cdab04613c865f08f210dbd3e966528fa4a023329c7d2cfe91dfd3c7678e8af2a08314a425486ad1296358a79ec9e51a1a342c11887cf098e191c79e4d879cea09c2794ce5b17a237246218dd1174a22c46b4863f1e52361c27083550f2a194c8204f298c7e396c6218f2915c62d2c526822d0c0a3e9279ecea706ca2ddc1278afb20931fd41554f8f908a04b27c0cf81114541166bd85dc9e230d540058c7c99b726cc2ee500d843a1dd48064f81887a3e02806c8ed0439405e31f8e5b1886206c3359041949a08b41364ebd8c7e3af2648c14518513fde7278ee89f6739b4540897c9f973f2c31f8d69116223842db88eb046e270c3098e5911f20dd43a28e5717a237246218be71ba23ecc7e5863f1ad222c453385b711d608dc4e186131cb223e41ba8745176e395c5e88dc918863fdc6488c7318c6322c136865306aa242c6274c91985a32440fe8d61019a256c5f3904308ce1a7c46582970a2e1efc2d188591382292c422880d1b9231a46e88c4318de2d246b883911bd22f44335826d131a2a943758313189a31dc6368c6b18a641047d4839d161617746c18f77064a14a40a88679132e22a42f184df02f201dc351834d0e4a405c740904b17c2063c4ff88871b1e2bc43e486dea02f03344ad89c10d3e232c14b85a3149637ac741901706f2063c80a900d0646133c25886d701ba1ab479987f11d3232ec66b8cdb10ae25e4788869f019a256c46582970b46405426782c91382292c0c783231d0e3a3482289bb16d63c247428e8913962d1c3188f8e9e2303147278f111995405e066895b138221145a48be7073a2c2c6b987db1bd63a0c02590171d321ab42588e49201a39f42059045018a392c1589048a02f03344ad869f11960a5c2d18e8310ae25e44f790171cfa102c82280c5067201d4237837f09462e444e589e1208e343a80bc0cd12b61a7c465829710ae27bc4bc8e8d0b4627045258e8317ce2f841f4818f202a1f4c5bd8323099e0d545719017059224a45b28f09139619f479e8e710c62070446e8578992307f4066895b138221145a4890715262f9c6488be7019a256c5e88dc9188619ac58f8aa5131a10141369011206a40b47a4839d18ba40ec46585a3052d40b65f3902d04ea03344ad902f0b460a5a81ac0cd12b627045f390351e920e747bb8f3118ba402c6c089e4a01721145a48b0b1d022f9c6b983f10fb61364233880d1496402c33c8e8d1d02310c5f388fd0b26154c22f88870af203140c78d8f1c162bc477d8f590b9228a41fc85211c32338c807884916a2199407b8c4f0eb212ac10a8c7d0e7e1adc7e98f090f4a33c47368e891bea0c447878b9f099e2e2c2f081bb12f9402e0258379031e1a6c3288579018a26ec5b58115207d40d67418be7205a09d4066895b205e40d414b5011a02237245e88c430cd609b474180cd12b633f4680900b1e921a3c6e48bd1188619ac1368e831b4e22f41928d3b0962355c1a98c5d1a0203344ad844b1afe145c46587bf052e21640a886790de6168c7da500b8bba1d54233869f0a2e232c3df829710b2168c802900b0cf140465f3839d1b922f44621866b04da40441bc8f2d2052168c14b4f2d98ba2f9c616898d073a3cb4066895b11961a7c80984669e5b0a5c6e48bd1188619ac136901106f203344ad89c1108a2d2458585dd1d06404c233880d0d3e145c3df88591e5a3a3478c8cf30de60c9422581511ab622f43ed8ff50096406c7448f09189e093c3ac8d090d7612ac4f28365042a191c63e84c70d6e3dba80dc6791b922f44621866b04da3a0c5f38eff1452406c7498c4f049e1d644f084ab00d608543a880ed18fa133c544895105021024451859f19ca2a047738f65110d406e7ae8e99174226345f38f09189e093c48587590bb227841aa84ab00d61ee410a89031e7a31f41bf84a31396114c80d873f0af13c665f3839d16163c647ae8e9917ce0e7458585dd1e5e3a247848d5d089622f47fa8f15099e1d4413789e1049d3c5606e90171e66054467b83249e5f2f845a3838101da2c145448af308123ccc3f88cf719a6335c19289e502a2191c33c84c71e5e112c45e8ff5049e1b7c74b8521132e22a42f184df02f201dc52a83f914ba3c5278cc04b1ae61f6a796cd7b0bb932462d68f5d1ff6119c34f88cb052e168c62e8c911e7e3cb478c4c91873a2c2c6bd85dc9fef07f45e88dd11886184c7e5863f1ad222c44708c290ada))) (q (ReplayFast.packedGroup 6 0x133c17b84b310fe2e2c140893d12fa406456882bd08a6330472f8ccb193a053a797cfa5019a256c4e0884516922f9c7978d71209e416479785ad059a2f9c7d280cd12b627044228b491ae22c2c4d98bb717a237243478e9b147a3eb428886790a521c941f887db09b2119c5258dbd188216b43568be10dbe3f2c5e88dc9201a07f474b85211f96396c5e884b1132e22a42f184df02f201dc3518a55069a1f246c58eeb14062b8c5a587a714993bae67483751cae2f446e48c4304da3bac1bc818f1c2a0c8c72981890496093c58287eb1dcd403672d8c4301c609b45018ae316961e9c5264dbd98863a043a589ff018a063c70583791b793cbe7e58e5b17a2206c3358f010c7e35a44588c330f4e293282cc1fd1f4a03344ad89c1108a2d244838a9311f20dd472b8be70bba1d545858467073a1a7c69d8d3f1e76145c3df88591f520fe47a490591e5e3a1c80685dd0eaa119c34f85170f7e21647d280cd03fa2f9c4ad89c1108a2d24585839d1e7634fc69d8d0119f6241c5498fcb1cb62f4474383e30c4a2c14579824b1b02194c501866b06aa2b8c2d68d7100162d2c2b28f6518e2215c4a584a90a523cf419281510cf228a44518c3d1e4240145268cd319aa39e4322500da01a194c501866b06aa2b8c2d68d71001615947b28c7110ae252c25485291e7a0c940a886791452228c61e8ce32009403674385dd0eaa119c066895b1382292c5e88dc9188609b46c083790496063c58281b51afd3cbe3a28fa50bba1d54233869f0a2e1efc42c80cd17ce256c4e0884516922c2c1ce8cfb120e25ec0fe8a931cae2f446e48c43009623f47978c7118e640340a883251a163e746d5500d97ce3e94066895b138221145a485dd16160e747978c7318e21d143aa84670d3e145c3df890712f6012c47e837503fa21647d483f91e9241645f086df1d2e14844248b510cca03dc54989971e7633f467d8cc9198e3f2c47c8e5717a219e451488a91146178c4c28c3d09be3ca40bc80770d460d346d182a51b2e40348008a1319c623f46ae4f2f8e8a3e942ee875508ce1a7c28b87bf019a256c4e088451692241c4bd804b11fa0dd40fe8be716160e7442c8fa907f23d2482c8e1913d2064c4cb8d3f1a76331c5498fcb1cae396c5e88c430962355c7978151064a33cc6858ed51e7a3a9c6d582a50e4a3cfc6d185ad1d320d3440d8b1f10ae1a8c03b817909be178c454857d114630f47948a4d1f0204cc73c8fd3018a3c0c4de8f269e5f2f9c7d280cd12b627044228b490bba2c2c1ce8d3b09621d143aa84670d3e145c3df890712f6012c47e837503fa21647d483f91e9241645f086df1d2e14844248b510cca03dc54982310136279402f8373132e3cec6a08d3f19fa33ec6648cc71f9623e472b8bd1188619e451488a91146178c4c28c3d09be3ca40bc80770d460d346d182a51b2e40342d68d711e7e0d941f289d310a2252c42b81331e5e338c6aece190d56262c2048a8901da3dac6d54f2f914630f472d8e79149a11a44a882cf07163c6a7b5c1d31ed540364518c3d1c32396c621881b163e29347c08e79043a071c3ba8ce31316100c5cf800306fe133c17b80d1050224f403a80a71d26387c78d8e6b20193d967d280cd12b627044228b49120e2a4c7e58c4317ce12c463e86ad0a523cf419281511452228c61e83cd1e5204cc78d4f4993ca35043238f49098d3ea64f48193198e3d447b08679054a054476a8324a0b31d147d285dd20b223f45408e87019a2f9c4ad89c1108a2d24585839d19f607f44838a931cae2f446e48c4319d23ea46748fa50bba1d54233869f0a2e1efc540885917ce03344ad89c1108a2d24585839d132e33f467d8cc9198e07f41ba8e5702a219e445485e309be05e403b86a3069a368c1528d9711fa3a1c3558edd1426082c5a785d50acd3ea61928d0b1e7a3a9c6d58fa918e23e727d4cbe71f4a03344ad89c1108a2d242ee8b0b073a38643aa84670d3e145c3df885913d2064c69f8d3b03fa3f2c1ba8e5709623cfc6ab85ad1d321c943358919131a215c7d4898b06223994744860d137a031462086b71e52119445c8c151e060d2c11950598bba2f9c7d280cd12b627044228b4916160e74483897b15262f446e48c43009641642ee875508ce1a7c28b87bf10b207f41ba81510cf23d441fc8ce91882401282cc3251a163a9c6d5901b18e2038c82c90009f3b4004335826d05e63e7280dcbe71f4a03344ad89c1108a2d24585839d1e7e3cb42d64d7198e635c2802cbe71f4a03344ad89c1108a2d242ee8b0b073a332466381fd132e22a42f184df02f201dc351834d1b460a946cb83751ea20fe4483897b00961d54233869f11963f2c47c8e571cb62f443558edd0fd62c141258d8114062b8c5a58a4d1cf22b7c14b82c520093e9e26f8fa707f13c6621780d09e9334fc7a450138f6a0312796c66b10363f2c72d8bd11e0218fc6b488b118661e9c5264fb58af200142728b9a9aff38544ff87189e933d246388c7310ae0d9474c900f88860b341a94fa98bba03345f3895b138221145a48b0b073a33f467d8b9f099e0a043f58b050496360474388fd14262d3a7a4cfa91e9136066e48bd1188609b474180cd12b627044228b49120e2f9c2ee897b0eaa2c2c0258467073a0de45258cff031e402e4ff8f6c9f47353c6a14fad9366) (q (ReplayFast.packedGroup 6 0x5e40db859b09be0d0c38d80350d7e23a40c98f610dee0a943f28d971e06012c54088fd200621c40c78d7f0b32133c1408b4f1cf23104526500391fa2a047a4868f117a27946a08d3f1a0233f467d8e6d19e22f9c31f8d692006284c4588da908962d3c6728361189a11bc1408a0f06ca0dfc2678a89094616643a884131afe2b440358fb30db6063c5968775195a345c7358e9305e615e410e87211e0e29ec14b8ab902da238a7aacfa5019a256c4e0884516922f9c7aa8f25209e37245e88fcb04b2310480b4f2597ce0e741ba8f2f07f207f45f08e9b0cf235742908a5500ee05e426f85e31152265a781cbd11f963c046c04f9393fe23f40c7804b14963d1c7c94f559f4a03344ad89c1108a2d245f3839d06ea3cbc1fc81fd17c23d5482c83751e5e0fe4781863f1ad222c46198fcb1cb62f446e48c43103619ac2b6898d149a09b47418e790c7e35a467288b118662f9c1ce8f9704ea3e94066895b138221145a48b0b03fa23e43a28e5717a2310c5f08dd11e4a265c81289971f4a03344ad89c1108a2d245f3839d161607f45f088fd00963d1c3ed84d908ce1a7c28b87bf10b23c4c19281510cf222a42f184df02f201dc52a85211d2e1b7a812cd5d0a42295403b817909be178c454867913ca191c263902900962a0481190251dce321c6458c2906b622e47448d2505e6063c6de859b1f113c965f3839d17c23a6c33c86df1d2e148452a807702f2137c2f188a9132d3d568278e9b0cf235742908a551eaa01da692c3231afe2d1c659893c9b7b33dc67c8db508ce401a773c9e50962355c1a984431eca0c940a888590f7e145c34f846709b2410c1f88cd30a213d966868d8306c940a67a387db09b23c4c7c54d5d9d2e1b7a789c5111fea3c4a810cd091b5140965408e6d19e22cfc81090249e072f9c1ce83751e5e0fe40fe8fa5019a256c4e0884516923c0c7e58e5b17a2206c3358f010c7e35a44588c330f4e2932781d04f1d3619e45f089971152178c26f817900ee295468d4d819cb618fc6b488b118661e9c5264d1b8a423a5c36f4e2f9b6e2e2a80ac0cd12b627043478da70a220fc426c84670d3e292c465818f052e0c8c4ff9015099e03747998cbb1c5e2d1c1378d1b1b5138be70a890307022c1c1bf8b0505ee23fc083824b127a3d8c0538cc51cf6384c5968e2e9ffb27fc70a84030fd6000c204837f160a0bdc5448107049624f40768f63014e09bc73d81cf1c5d3cbe82c89b310763e94066895b138221145a48fcb06ea1d1472b8bd11b92310c5f38f2f198e332467d8cff1e92400440d866b1ffa09b47a980cd19d23f82797d0591f4a03344ad89c1108a2d247e588f906ea1d1472b8bd11b922f9c1ce8f2f1b02413c82c8dc917a2395c3a2837511f23f2c7d28be7073a3cbc6c089971eee0334621866b080a09b4781895b138221145a48be7073a2c2c6748e8111fa1d2c4ff8b4300963d1c3ed84d90a22119c4068ff5149615e40c782f31ae635742888d5b1eba3cc474c80c51c1640a4640873f1eca4012814c8571a6e12c44f28d5706a6334a781cdc917a2310c335826d1d06081c40d8be7073a3e5c13a81b71f4a03344ad89c1108a2d245858ce903fa3f2c47c83750e8a2edc72b8be11ba23c0c62090169e0735a47818d7d119640a433c869f0b3622a423385e309b2137c1f88f4702f214446ad804b0dbe01dc7fa8e970a4229547738a8119d233c42018b9f000610246de837f099e0bdc54481dd17160a0449e80ed1f6640646bf8ad11e2a1674742818f0896317406c8e1112fe0f2c744806a9e0733a472d88b118662934781804b0fb614447fa8f7501da2a242048d5c9ea71a3c2888da719d2386472d8eeb0622100c3f5840906fe2c1454488ff049603b47098f531cf2293461988b11ad218fc4388a131eda012c69284669ea73dac6d44fe19d022f9c4ad89c1108a2d244d9883b2002101440d8f490d1e22f42888d3f1a76340467d8e191cb63bac3a589ff168623f4188804b0fd61f6c582875515e6119c4068a4b0af2063c1798871096218fc6ab8d69116230cc5268e791e661bcc2258c4d1c223eb479f87251d32031442b873f1ec940062d68d71200231c479f4ffd9f96396c5e8881b0cd63c0431f8d69116230cc3d38a4ca09f35c48274ee79dce093a7bace79049e3f4405b82969e2b00c43798b469fa3074c7e84f039cf233a46788a811e063b7421686ab05963ecc1fa8b8b082602dc1bf84cf15120a5c2598599141e2b4480c8cc11cbe114c0a74f039cf236f47e9c0b7052d357676e8f9d94ba093a6b9cc4d1ae5334e6cd8fb6a00b1fac582882508060dfc3378e19089634140188d2b0de6350c72880869ecb1adc4f180789b0303344ad89c1108a2d245f3839d161633a470c8e6d19e21a3c28883f10fb6136402584671502292c6c08a81136628f46748e19188619ac1368f65186622c46b4863f10e2063c6bf893d049e0bdc0e9800306213d96621866b04da3a0c40d88fd150233a47368cf11cb6293473c900d08062e7c00184091b7a0dfc26782f7151207745c58281127a03b44be901915a2167474280d907963bac0354d818b5a35c47d6852909521ab44a58eeb06222e7c2678b8b0db612542c88d62a04739b467885910a0e408a775c1d31b51403676e8a5d1b5136f65408e6d19e2100c5cf800306fe) (ReplayFast.packedGroup 6 0x3cec79789071f960dd43a28e571cb6374479f80e30d9a18fc6b488b1186629346488a290afa40cc0a88f51009621641fc88fd0f7e1c6c7b44f3f98822f9c7d280cd12b627044228b4920b23d547a48d3f136620ec6bd8f3f1d32215c6d383250d1e14441f880f104ea06dc1a180350d7e23a46e48bd118864004335826d163e07f479d8f2f1f960dd43a28e571e5232247c08be712b627044228b49136620ec800881b1e9234fc6bd8f3f1d32215c347851107e203c413a81b7163e310c6718f1b1fc228a479081510e363e1a7c0c3f91ea215f478d4c8997a23f2c5f38fa5019a256c4e08845169241644d9883b2002396c40d87a71499360620089889eab31046e48bd118862f9c7d280cd12b627044228b491eaa413c335826d1d06206c4cb8d81073a3e5c13a81b7068600d435f8f2f03fa3f2c1ba8e5b17c237447949017149a096473c8c8907f23e0402588fd1eea0bcc6488dbd064a23a42be88a90bc6137c0bc807714aa148474b86de9eeb0dd47d280cd12b627040fe8f2f1eaa41645f388451692413c7e58f2919120fe458f8997073a3dd47ce8dbb0af93e760fe8be11152178c26f817900ee29542908e970dbd3dd64cb8c4317ce3dd4454867913ca191c2638ee71f3a410c6c18f8a9b770e747cb8275036e0d0c01a86bf13d236ec42c8db51ef53e7669b8f5d1d323c6c42b4f7597c2178c26f817900ee29542908e970dbd3e064cb884516922f9c1ce8b0b17c240a433c88a90bc6137c0bc807714aa148474b86de991337245e88fcb17ce3e94066895b138221145a490591eaa413c80b8e5b1036293473c82591e52310c335826d1d06081c6c0839d1f2e09d479781fd11f20dd43a28bb71cae374470c8ce319122f447e58be71f4a03344ad89c1108a2d247aa904f19c6386472d881b149a3ca47bb8d81073a2c2c79781fd06ea1d1472b8f470fb6136428884671fea1a7c4658f811eea03b454484091f3a262a644c04b11fa3bfc6b882f31912322c6488dbd14520c940a888590f7e145c34f859b08ce063c26c832307e23ff46ad83111fc63a24018897e9ae337245e88fcb17ce3e94066895b138221145a4904f202e338c70c8e5b1036293473c82591e52310c335826d1d060e447bb83750e8a395c6e88d71189a31a463790431ac2360c6f484670e4a0c9434f851711961efc42c81511452228c6fd80c5137a0c442048a8901da3c5422588bd1fea093c7e88fd29ae3338c70c8e7917ce256c4e088451692413c4c68b1f1eee0e747cb8275036e310c7988f5d1d32361442b8f1b145227946be8647098e3b9c69c8e8d016e119414b8f0113160c4430389b51d1226f40189009018a145c35b869f1172119c62e84d90896356c1f84f0188061fac204837f160a2a245c88af301da3c547e88d0f19e633dc7994d859a6e34f42588d8506c93c6e78d88a29f0321145a48be7073a2c2c3ed8d73205237245e88c430cd609b43a58f9305e63cc40628e0b1f0228a477f4f81963e0e446e48c4317ce37445d388a31f0237ec3308de90266375463e8789042a199c3ff4f559b023e94066895b138221145a48be7073a2c2c3478e9b0a220fc43ed84d908ce1a7c4658f551d0641646bd8fad0a523e94066895b13822f9c1ce868f0a220fc426c8467149636044228b4916161f6c0258e9b1e5e07f47e58e5b17a2372478086cd10e20964116818f1ae23ca480b8a4d0b5a357c40786ad14c212c41548fdf1d2628fc7e74f019b023e94066895b138221145a48be7073a2c2c34785110fb6012c50990591af63eb429483f109b2119c34f88cb149623f474d86791e5e07f47e583750e8a395c5e8863f1ad222c4780863f1ad222c46198d811f4a03344ad89c1108a2d245f3839d16161a3c28887db009641641f884d908ce1a7c46588fd1d3619e40fe8fcb06ea1d1472b8e5b17a2206c5268e9f136628f48068409151203b47ba4e9f87f22f844cb88a90bc6137c0bc807714aa346a780c5ad059a1c947808c33136628f472d8c431dd64034001840905ee2a243f480ed1eea2d1c526832308d2063c77f82cf05e628a41c58e9f11453c0678083f89eab41646e48bd1188609b45018ae31696012c47e86791f960dd43a28e571e423c041fc4f219cb63da46208a4c9ed326cc51e900d04163da47ba501590720e2a6b8cc3d114628a477f4f0183fa2f844cb88a90bc6137c0bc807714aa148474b86de9e3704cc4a88f1a9af731346bd4c91963e15b46438c8b19223c6a806cce3201936065f3839d1f4a03344ad89c1108a2d247e58e5b17a23604827881b0cd63c0431f8d69116230cc3d38a4c9b033cbc0fe8fcb17a237246218e9b1b023e94066868f0a220fc426c846712b6270452590591d0e3cbc4228b4911f2395c72d8be71d06038c1bc818f1ae22bfc31f8d69116230cc1bc8e831f4a3f2c47c87451cae396c5e8881b149a39e456f90149ae316b46b88fad0a521ab42588e531dd2092c58281b50c4a0f8c6bf4d8184da280c5718b4b1b023c8461e88a314523bfa797d059136620ec0fe8fa5019a256c4e088451692241c7e588f906ea1d1472b8e5b17a237246218be717c23cbc1fc8f55198e332467d8cfd1e9240047a88fa90dbe265c3478da7103619ac5d0867910b23a5c288832504da40cc3df852107e2145c52a80f10d3e01dc13a84670cb2))))) (q (q (q (ReplayFast.packedGroup 6 0x356c6b98f311b0a338c7fa8e19200a093c0e989e50622366c5cf8353099e355c5c584b11ace33c436d86971d2606ac06289e318ba180a6b3c8a314523bfa81ac3f914aa14846ae50059c324014225803106213ece5098e190fba2e2c2098b05099e2a243158b9f141e0c44744860d18c230a43018c131d26167c02c845919c1404663b8c611852180c6098b1913c6080462785af09b936c647e8cf11c322f9c1ce81fd1b622f446218be11ba222c46ae852110922d4433280f72022133c0748599173e2b44188898b19823a24306842d0d561abc7d987dd206a2c14709862b196a33846168c2906b6143a808c8b119e2386436b89d717163d5436d842d0b3a16c47498b3f1fb6215c65f84651996047c65a90109f4719e4066895b138221145a48be7073a2c2c2ee868f0a221f6c7d190211dd63b245148efe9f473e8c1fc4f2997c2265c45485e309be05e403b8a550a423a5c36f4fa397c235742908a5500ee05e426f85e31152265a764ce19106e012c2458e63114633c4674831108062e7c1bf84cf0cde2e2c7648f551f461b6a82ccc4111f241644438d8f15e207f47d280cd12b627044228b49120e3f2c1ba87451cae2f446e48c4317ce2f846e88ba71e52359c6388c73202e331c6648cfb19fe3d2436f8b11132e1a3c3e48511069a0fc435180f100ee09d40bc81b709be0d0c2f1803511521afc33c8dab206635e41fc88590f7e145c34f84670eaa41342ee881b0cd6369c136832501c60bcc474804b0afa35b47a98c90a02f359c7d280cd12b627044228b4917ce0e7480b904f132e2f9c1ce8f9704ea06dc1a180350d7e3e947e58e5b17a2206c5268e791b92310c335826d1d06038c36682f31b7a0c9447481930dee0ff4445891108e223e482c88871b1e2bc40fe837517c23c1c3a28fa517ce0e7473c8dbd064a3e5c13a81b7019a256c4e0884516922c2c47c9059110e0dd472b8c891afa40a40a8804b1f2e09d442c8fab0f7e145c34f846709b20fc42888ff51ff202dc14b4f0787f216841a687c90dbd405e47c9059110e3a6c64489969b7b3c4c7bf8dbc9acf0dd40fe88f920b2221c6b38ba7198e2c444cb8d8f15e22f8436f87c9069a3d24347851107e203c413a81b7068600d435f8dab07f237245e88fcb17ce1a8c03b817909be178c45486791af221643df85170d3e119c8218ffb0b5a405c66487550bba369c72b8e190e8a3bac671831108060dfc47f8e130d562e7c2678b8b0fd62c1457984b3064a23a42be8c430cd609b47d280cd12b627044228b49163e206c4f28d4106ca3c1c48390331a0233fc67d8f2917463c6c6b3899703fa23e482c88871b1e2bc45f086df0f920d34351807702f2137c2f188a90cf23d247d280cd12b627044228b4917ce3a9c2ee89b310763cb48004f1b8096284c12c8f1b1ea6164c7998f5502560af42898f831cbe239a6bcc9e902a2064c19286f71daa0ff4152888b166a24442a284711af2406e0de8ada9b5714e44938ab3172a0c243b08815077a168456d84711af224442a2888b166a0ff415286f71daa064c47483249d4f3e94066895b138221145a4890715261d54233869f0a2e1efc42c8151064a342c753901b1b55359e5f3899711f241644438d8f15e207f41ba8d67201237247e58be71f4a03344ad89c1108a2d241ce8b0b0bba3da48278c4306262c7c4cb8f2f1e5207f447c9059110e363c77d8af1176e2f8464489e52052191c6dd804b098e35c4773845f1a6e3e047ae8e9910ae3c6c2be88a90bc6137c0bc80770d460d343e486de9acf0fe46dd81930dee0ff4445891108e216841a683df0f9221846b34f819d0231a46368d7308163dfa644c1fd1b1e2bc45f086791152178c26f817900ee1a8c1a687c90dbd40265e88fcb17ce3e94066895b138221145a48f69209e396c40d87a714993da65f3839d03fa23e482c88871b1e3a6c33c8af117c2265c45485e309be05e403b86a3069a1f2436f4f2f97ce0e747cb8275036e0d0c01a86bf1f4a03344ad89c1108a2d247e58f2911f241644438d8f15e207f41ba8e5b17a237246218be11e5e413c4cb881b0cd6405c526826d1cf23a0c7b48bd11f962f9c7d280cd12b627044228b491e5e413c72d881b0f4e29327b4cf691d06096470c8ce51cf23e94066895b138221145a48be7073a2c2c2ee89971f2e09d40db81fd06ea1d1472b90091f4a03344ad89c1108a2d245f3839d1616265c6c78af103fa2f8481486791152178c26f817900ee1a8c1a687c90dbd40260258f3f0cf227946be8647098e3b9c69c80b7052e402469685911a7233947368cf108061fac5cf8f0106fe2c1426784a3172214b45c589db0bc21b6c72888bf0a26147c09b89cb19ee2784687500993160c442168607136a00c47aa900907ea145c1bf869f1722119c6da8a5d1a1d3da61fc82591ed20c9447481930dee0ff4445891108e216841a687c90dbd3da66528ca719e633dc799873d06fe21fc6654f3f9b1e2bc45f088a90bc6137c0bc80770d460d343e486de9e5f23e482c88871b1e07f45f3839d1d3619e45788be1132e22a42f184df02f201dc351834d0f921b7a7aace6d19e225f422085e0a0b341647aa8f491b4e0c94347851107e203c413a81b7068600d435f88e91b922f446218be71f4a03344ad89c1108a2d244d9883b200219ac136881b03fa) (q (ReplayFast.packedGroup 6 0x3ed62cf89410bfa09747da502f8a223fd48174fb79ab631cc7078e0d1c0e063c7db844b064635646958fbf01893ed67da818e9eb301ac1b0824e9eff2f8433c88a90bc6137c0bc807714aa148474b86de9df70b343924f2997ce0e7474d86791e51366e36b8be7073a0fc426c84670d3e145c3df885902a20c946528ca71995404e744860d137a031462f87b50c05365663f8e930f0e03147038c5f08f136c670c8b9f0ea2105c1888f151d1218344de8db11b2a317c301872520253b9e6788c7f1716061436d903b1d261e1c6a18d9518be1c947734f5ba0b220dc72b8bb706ea23e47d281fd1cc6122c5fd8fb32052012c5f3839d1b9223f422f88871b1e3d6c74080cd12b627044228b491f2e09d474d904f062640b46cd4f5b8cf23d6c0fe88f920b220dc72b8bb706ea3e94731848b17f63ecc814804b11fa221c6c78efb08be3a04066895b138221145a48be7073a2c2c2ee8dc9145240848278313205a3dfc2888ff51eb140868108eeb1d9140a6066895b138221145a48be7073a2c2c5f087db205219e44cb88a90bc6137c0bc80771aba40d41fc8a550a423a5c36f4d5d8cf2265c45485e309be05e403b8c7f17c235742888ff51c3240442888ff5171606146bd903b1f2535761fc8a550a423572817cd09049d3b9e7858e07018940d667488a314523bfa6b3c1d312922a8a7c9c8a314523bfa7acc67918fe31cc7ac8e811f2627fc8164f59910e363c77d8f5914520fe44518ce91c3240440c28b8b13ca191c2638d7b1a7a0d942218d592076228c5148efb1b1e221c7c989ff1acd40462678b9f0622074c127503b99e21b6c0b9897c9af7350c684824e9f67416441b8bfb0916398c0fe8fa511f20dd43a28bb71cae37247d98d3b0962355c819804b1af6265c5d38cc716222f8436f8dc917ce3a047a4868f0a220fc407882751a7612c46ab88fd0aa6117c4438d8f15e21f241a686a300ee05e426f85e3115219e46bc88591f561efc28b869f08ce1d548218ffb0bba3eb42d68725062640ea6bdcf490d1e14441f880f104ea06dc1a180350d7e35ec67183f91ea23ea442c87bf0a2e1a7c23387550bba369c19288e90afa33944514d7b9e921a3c28883f101e209d40db8343006a1afc69d84b11aae265c5f086df19fa33ec6648cc717ce35ec28b869f0b36119c32c875520863fec2ee8fad0b5a369c3928313064a23a40c986f707fa222c488847114262d3c2378281141e0dfc2678a8911fe16645cf84131c26404470c8eeb062140461fc8f510b4215f41a688a30f9233c436d878715e203146c788871afe2b440c78b2d1c1615e42d98b9a9af7265c79d8d4119fa33ec66387bf10b227a47d483f91af605441928ed5054a368c1a686a300ee05e426f85e3115215f480888a29f674164245837517ce36ec7d988a30afa40d44cb88a90bc6137c0bc807703fa2f8467183f914aa148474b86dea06b1d147d28be7073a3e5c13a81b7206a416441b80cd12b627044228b49161640a40258a130bba3a6c4f28647098e3b9c6968507132e36ec2458fb3114615f445485e309be05e403b8dc9176e2fec8178e491a72413c4c6889309d615b46be80ab15a6398c0fe8fcb06ea395c5e88c431ba22e94802852114aa0fe470c8f011d1a35a4282863f18c230a42c58c13163239d43728a9d059e29842f7838310123f3c2678b9f0ea2105c1888f151d12074c2878d0f00da360c63e50179e7619e45148f51114633a41fc50019e76350467e8cfb0cf235ec7a883f89af728a445190119c32284c80c846f05020dfc2678b91173e1d4480850339e921a3c288899717c21b7c79d8cc9198e03344ad89c1108a2d244838be712f61f6c81989b31af61d5433c8a2910763eb42338f511152228c800872514960fe42f183131c3233a426f817900ee1a8c775834d0622368c3e4800308120a9457882f71512365c6c7893d01da221c6bf818f1ace2b44658806b144a118a6b3ce810e9640ee81d8b9aa0233c546d8cdb11546414c0358d271a1d36c60e98db09f9f31847468e191426275c1408ce10b3e2cdc74986031d120c447e08b46a00b2f8474b86de9e03141c69c8d371e0211bc140837f099e2e445cf87511c320c4401881d31a1e33cc67a8a1304dd3c067468a130b3e2d3c7498e851e023a240e9860318ba3f3c8024f019c321a8412c88b1062210247808a89052e03b440384c31ce201aa7e7c24f1fea22f27d9cdc9176e3e9482c8bfb106e2f9c1ce9035205e03344ad89c1108a2d2458585dd1d36279432384c71dce40a40258e6319ca408a6d8cd0f1e7f33cc67a826ea047284c811502f819a256c4e0884516922c2c814804b1d3617747cb82751d02154c22f902f1b373dfc7d58f1302a20c92798ce490a0e34b44ed4fa386fe2e4468750358cf20dd40fe89971152178c26f817900ee2f8481a8be71f4a03344ad89c1108a2d241ce8b0b1cae0dd40fe905915a602ac7d1904f131a3ddc41b848b1cc63cc467181fd20b2122c6cd81fd0cf23e94066895b138221145a48be71cae1d141ba88f91f96416456980ab1f46265c827898d0ada3ddc41b848b1cc63cfc6788a130a522f446218dd1174a23f481184b11aae1ab43928e991b6235a431f8fb31eaa1b6c6a78e930f0e2cfc42b80c51f9e404279fcf3f110d366e4518a291dfd3cc602587db0a22) (ReplayFast.packedGroup 6 0x5bc3c980a90c2216f439a8d8980a220a46d14eff9dfe20a431b8ca70649364e6c981fc9dff3bfc0fe4d658f9e35942944fe79daa0c92754cea91fce3622754cca50649364e2908d929b133bfc0fe4d559b123552821cc7318f6410a81ad0351d522ec45d28d50a06b2eb46688b109aa32d346cb4cd199a235440808a49080d35466a8898f12ae04026a8c00114da101a668ccd11aa2000435c84069aa3263c1e9810099a304040d984069f7f00fc4304fb59d220c3a6baced5054a329c652877d166a28d46ba8b109d93364c29081fc9f6f382c19b85a49d8b0cc461e846d138e303c4588f131d8940be73686da9e2722dc52c80389b3739dc30f4ef19cfa33e467981691c9e2482669c8d30d56404a6b9c5111ae6334c4f250139cce386472d901313053dfe37b83fc9ebb31ec63c8c751eb93b9e7348a309b17362c1814d77996e32e43494e979cc20ae2779ce03026630c413f4d9d99420c9431b88291cc207f46ce8ef314660fe2755c1fd0a423aac74b8d769ab3119428750159862380c4a88465117209fc80a848e9ecb210c7138ad09af7317c3da89e30c0536c673180569eef2cd4343504f95c6207c6144e9b80e211ac5a68e94a04328442b4835509560ad4486827f00e630045fc8bf29e53199c2b44f519cd21a02775c90716913d6642289c09f5b30441424f6f9ede0d9280bce67202d369e347851107e203c413a81b7068600d435f89e911d2216419287bf1b4e145c2ee869f0eaa119a800c11b0a1626ac5068ba31aa93eae6268f5d9eba3e466c28ea09acb3e446b24d5f907211a26d2c529188a312463a8c791b4a357c3928313018a382c1064f4d9e9a1a8a6a9c4b110ae252c6a94d7987be21841814d6d98be10c408f4eb399e239b44be4e9999ee33cc69686ff11e93a8e63d8da51d460d926d0c2550cf1368e77f81fc9db3332466383df1db2368c51a83031aea21846d08b109ac701e46ef89449aaf34fc69d82cd1aae3a646b14f3982223ce26cac5490831404e75a898aa02f24bc76e4fa989ce38a45504f3d9cda380c6018c0f0cc13cee7368e031e7541366cf8afd04f93cee4d68df90cc13d6e70c898b1d6a366275bcf3f1d6e3662769c4131da63662819ce61177a0d7a814ce7d19f233cc7b18b4f1f773eec1254fb39a9a027a82cd059015620dc5fd8ad30916398c0fe8fa5019a256c4e088451692241c54988f906ea1d145db8e571b922f9c5d38fb318e231cc8148cc71a7e3d2458888570d1e3a6428882cd07e240cc078804b04ea3d6c6398d4106ca03344ad89c1108a2d244838a930462026c4f2805f06e60f947a4868f0a220fc46388d3f10ae3cec6218be7112e0c5c1898ae3095641344a58ac31446119c254869f0a52236c28b8f3d0f7e0c9442c8fa902a20fe480b8a291c32404c451831119e236547594f5b9eb6265c6638d6d069a1a8c03b817909be178c45486791d0223f422f8887205a3eac6bc4d6d9d022f8436f8da30f920a945788ed51b1e0c944438d6d04d240b27adcf5b0fda40047a4868f0a220fc40788275036e0d0c01a86bf18e631c469f88571d320b3467e8cfb1992331c6218a13169e11bc1408a0f06fe133c54488ff0ea2104c79f83251c2623a40a888590f7e145c34f84670eaa17744d98fad147a1c947ac8eeb07f23d442be88a319e2365467286da9eb741344a5846709521a7c29485171e7a1efc192885902a24002814d059106e395c5db874506ea23e47d281fd1cc6122c5fd8fb32052012c5f3839d1f2e09d4066895b138221145a48c7f18e631c46e48c4317c23d6c7948f5b20b220dc72b8bb70e8a0dd47d281fd1cc6122c5698bfb01563ecc814804b17ce0e74066895b138221145a48b0b0bba37248108e9b209e0c4c4c68a1319c63a6c4f28647098e3ddc70c8f9704ea31fc6398db1099e06146bd8e1919e633d47b2826f088603b46ac8a89202610241884d7b864a054442c87bf0a2e1a7c2cd84670cb213641f885111ab63fd46bd8d3d06ca110c6ac90130622100c204837f15122e440768b4700d63c54191844b1a1e063c8168e0d0a6600142728578a0433d6c82c88371cae1d141ba8fa503fa398c2458ad317f602ac7d99029009603344ad89c1108a2d245f390211eee413c4c687ed19c607f46218a131b62133c77388a314523bfa810c95b138221145a48be7073a2c2c2ee902114523bfa794c3f91e52413c4cb83130fda3dfc77889e50c8e36ec50984c703261bdc1fe888b122211c42d0834d1b363c4c817832506ca0544221885906a635643df82cd0a2e3a6434f859b10ae19647db8ec91f6a0a0450784cf151216644c4841318be11e47df8cd103f61b7c6a887b50f920314578830f1b1e38c438c88869b372f9c1ce83f109b2119c34f85170f7e21640a883251e7e1d442678d9a9de33bc45148ce511453dfe5f3895b138221145a4839d1e52413c3f68313132e3ddc7cb827518fe31cc6388dc918862f847bf89e50c8e36ec50984c7206a133c3a88f3f064a054442c87bf0a2e1a7c2cd84670cb213641f88c5f1f6e11e4749902f06ca110c1a982cd1d32215c7da8a0f1512104c81d8fbea06b2f9c4cb8dbb18862f8477388a30afa22a42f184df02f201dc52a85211d2e1b7a6aeca2911453b267498c5f1e153efe451857d1152178c26f817900ee29542908e970dbd))) (q (ReplayFast.packedGroup 6 0x41264f29049049d3d3e7a789e4a327279402f809aa32328f41274ff59fea093a8c7c04b0a221f6a81cc04b136625ea808d0112071313e41c8b0f189d30a641c86711851463641c8904a31720e423d51899072123a8c3c83900b9461641c8912a307199c3ac8c4e9bd3199c2108de8a303199c143517f8cce2cf28bec6670dcd45ee33380c6a2f3199c04251778cce0e928bac667016945ce33382d4a2e3199c14a516f8cce267a6a1c177123e350a687c1770be6343a670c1770a5633828b6c1770e9145ae0bb8b9ca2d31524398814ca2cf15241108d0e9c27152443b8e12a2cb15241d751638a9213025d7c4010e022eba8b0c40101d2384a8afc401056d457620082d8a2b703d44d38de8a2b303d40c38c2897e703d449d8bf2a2af03d4589515581ea1d8a8a9c0f504ed454607a88aaa29f2b5c5108c289e172b5c2ba8f0aa29b2b5c154514b95ae1d72719c5f1053a38ca665c5f10bb6332a8a4c5f103de384a8a3c5f111b145162f881d4a28717c453951418be22cea6dec42f005236f289fc42f0cde350a89ec42f0a6e053289dc42f10fe332a89cc42f11662eba89bc42f0b5144d6217822ea26710bc5465131885e1eda897c42f0abd44b621784b2a2571cb44858c4ea2531cb415a8bf2a24f1cb41f051258e5a281a891c72d111d4486339801b1bd1447e33982931e153d4e3398a031ea544763398896a23719cc3c151198ce62ac288bc88705c60dba88ac887097a1512889c88715e2363a77bcb110eb611540ce4f7796221d6c7bb8ef6a223237c50f8d42a21f237c0088d0ea21b237c55b8e32a217237c3158ce0a213237c17d8ccaa20f237c3a68e12a20b237c496510391be13ca880c8df03e53da61698f68a1ff2e847b450fd92463c2a87dca231e1543e60c58f0aa1ef208478550f58fda3c2a63ec10918f943ce10a8c7ca1e317bc63e50ef89ba313a876c3911bd143ae1488c28a1d311dc61450e78ada30a2872cb8312e9438e50c8974a1c305ac7a950df8aae3d4a86ec9011ea5436e3298f52a1b319ac7a950d7948a2fca86ac1b117e5434e2ca8bf2a1a306146a150cf872e350a866c5711a85432e064814ca193266c68750c7890638ca862c9d719c1430e0fb8ccaa1831b5c66550bf9522332a85ec091175d42ee3698e12a17325a457d50b784622a4a85ac95b019942ce25e815c9b232d446c850af8b0a42ba858ca35215f12246aa4eb79ce63ada856ce730d763a441c085e700d6348c55050239d0e408a826ce6720993c4e7438f12a0533a1c8144fd19ce63f4278ace731e293b3672d8ecca08f39cc6288d2b208d3ede7488fb6a15739a46fc823f0bbe1a026b6ce8d1ad935ee7468d7aa0333a1c80c4d7f9cc235fa816ce7d205942a673f89d8a14f39fc31650a59cfa0012851ce8700e9428674383ba9cef39dc1a7509f9cee148a84ece7711a9426e73b89caa133398c3e650979cb62a6284ace5b0dc1424e72d8982a1233a2438b508f97ae15fa846cdeb01ad422e7318456a1133a0434a50879d020aba842ce810351420e7348154a103398c021507f9cfe00aa83ece6913d541ee734863aa0f33a442d250779cfa15ca83ace91112141ce73e8920a0e339f40c4506f9cfa0e62836ce870f3941ae7438940a0d3398424d50679cc2029a832ce870b3d418e7438b4ea0c339fc4dc505f9cfe049282ece7308c541467398b46a0b739cc1374ee19ce601aa7f6ce610e313e167398654975f2ebc28450559d222d5282bce6905413f3673481989f2b3a443744ff19d2203fa7c4ce6316e9409673183e29e4b3a1c5b54da99cc20d7a801ce8704753c0e74386169ec33a1c21c500d9cfa083274fce91077d3f4e74887a49ac337b44b34fe39cee130a7fece8d023d3dee74686029f3b3a4c4fd4f759d261ff2790ce870f853f8674380389f033a3445c4d7198a225fa797ce5b14993da664088e2a01339dc53e4f839cee0ba2796ce7710d13a9e70d80869e3739cc4024ff99cae25aa644ce570b9d3c1e72d81fe9b7b32045af4d839c06360a817ccf1205d3bce7368ef29ea7310c1364da59cfa36927d6ce671f59414e73990529e7f39cc79f503b9cda40ea76ece671db93f9673e8fe49adf39b46b74f639cfa3d8a7d4ce911f513d967308f649c2f32fc70b4f0b9c0a3c2a6b1ce911ac53c267468f08a02f33ac80b4ffba0863fea668ccd108d532466788e3f205d41366088dfd20993b8e0c78a4b13813cc663f8cf719e63b447988ee3098136ae2a486a49b0739b403982c30cc13ebe7608f329de338547784d799aea190c6bc834d03f93b6673488ec99df33bc3b28cbd1b313efe734853c9e033c041fe888b122211c40de81fd15b635d43218be517d60c0c7df86de9fcf3ce4414899704aa18dc33c8fe711520a942f18ed909be3ebc0fe4ed79c32399c1518ed69d5f3abc4c44fcf971635a6200885a9f27271c6188f3aa00315e44e0880d10893c8e709842f11fd2ea673b81369def1c0c197850b1dee2ea45d28f229def3bdc800501b91162444238901a9aaf06dc6b9c2751f2f3e5c07883f11ae60d4c6ab85111f261a3a780cda70dee265a802c3f109b13ce64cb8f391d552ec65d8878513c92ec65638bb09afb1e4c0548dbb8c2236262de87351b11369e0c99011a022369c7ae8dba9f273d741ce50119e92369a5d8c42b0db2) (q (ReplayFast.packedGroup 6 0x356a957cc4d255b3fd479a52ab9a1648f2952d0b517d62fa47c68d651126329c65092a5179e2f2c75e90b102a6168c8138bc11fc70cac4038fe2a55332cc72b8f3ea54b3e346b2881b0b464a9481352a79e9a368685a8da1203d48e691c8f9ea54b14ec6208f2ea5472fac5f48ca719424a7c5e592a18fee42c294fcc3302a63cba920d29b1a16341c920529da536342c8c89038a537368c7758d7d1eb248e294cce5320ed4a5e85b8d0b20914a561658bdea35334ac04191a8a527369c7a69212a0bf33e467a905ea523340c79a528fa44a2fb45f391991b1d410e8218d850d1d4a367ae868ea51730ec61f92791f4d498672586ff148647ec9305149969a01c46689148a5131d1c30490f4a50f39145ef52858b3a46ea941ca5d17bd4a066848ff4a4ff2f9c5f68f451b1549f66f58e3f1c7249e46d38c3124f710f48e25279a022407a60acdd51a6a100417880e0a4ef34ec85f512392a208d47c84e7ba062429484384e50762448c73d51d1979630f4286881b1d7a054c5db8f2f163e271c8e38ddf1c06321c8e8801724ee30548c1842523e949de6e8802121cd421e81890a509ca421a93acf451b1549ce6cc8eb5235d49c62fe8a130646416c7b188e51b5949be8cf8d8aa4db46846c7526b9fde3d3a934c6fb1ec1499e75e92010132413a932d1a11de9498e63090e6a4c3179c7da525f8a1a122c92d525d97c62fa492dd1991de9495e8d09256a4b3346c8cf8be11b15495e6c7924d222549566738e451dad494e8598b7123322f845d85251974e2eac927cb4d235949365f08f449afb3bac6be8f59249742d47f3524993c647d2785c6cd1e15491e70891f49b7b36f4237906aa48b02cc84b5243886243d2820c5ad20814906626923fa3223d0291ecff5231d48ee7778f36a47342d490c506191ca418285ccf4f242b485463d8c7918ea42e47f78d391a7a3f1a91bd1a117ce363a91acc45188e400c3f78f02a467312c6228c610b1548c65f3919f1b15486612a8fe90cf23d5c90c522f9aea443a913d2271d4948b65f38d8b244a2fb48cc8ef51aea3e1c7a286791ead488e7a68f87244548ae65f8cc11d2d48a663c8c7519473bec80e92279a6e3a825f7d22517de2fb45f3922705da466477a8f76a44f48945f68be7244d3dde7bb8ca30eb61df40ce4ca3993e328c6cb5227a332363a912cf7f2035488e33c901ea443466488a521f9c7a46ca90ecaeb23c9486e71e8ce305960af48d98eb11d6548665f38d78a42f468477a4e9597e22fbc668827d1d29485663c8c750b5a3ef2909d21317da3d12909cbe71b1548466748fa71b25349673989ff1a493c9e7398e191e4d3b167368e871d893f6e7338e191fb53a565a680711d293d6e6758e671eb53bb672d8e671dd942c60388563141a2c4422a90b0a15f01c42b18a0d0eb60154857520f9c0639b421e86609ed7160c7398f6aa41b304c41c86e5163135c66e98667171a35c2905cdd50cce1ffc3c44f9998fe05dc5738f98a413375407a89fd0f11481e60980f504022c62902cc1315ae2a7458c52039baa1cb40328788a403304c39684e1163147fe6e986730fbe35c28fecc130ce6223458c51fb98fe237c2968f98a3f334d446f886f01c147de6e9821b1ae147d66e982071ae147ce609830b163147c65e28777211d47be63f83591f3147b663f80bd1f3147ae63f872b1f31358669782411ac147a669780411ac13ede7008fb69dcb33ac7338e45197a386472d877b0ad626f477283109acf386473385831acd3f7e63f86ff1fbd479e6608e5f06cd47966608e5f029d478e6608e5f0e6547866988e8f0d5140ae698902aa3bf34c474781c4a3bb39c467a8854a3b73a2c2ad4d9f9822399c6cf4edb987e39b476d51d99d0a33f406c51d79ce218ca8eace6f13313ee66258fb89b0f312c6c351d3988a3a0c4b751d1988a3a0c0f451cf9cd602c28e6ce8319f61a0a5edce5f17b60c828e5ce031cda20428e4ce031cda01ca8e3ce031cda11b28e2ce031cda09fa8e1ce031cda19828e0cd311d1e296a8dfce65026946f6732861ca37739b467885e0a37339b46788a94a36f39ac13c51b59d1610a28d9ce191cce262a78bce671e2d46c670c8e67154532ae7338e19195546be7338e1906212f7e7338e190bd139d667b8e751a0221ea73dce7b17be2c728d6c0710ac628343be90b09c2f373c46f88271c2d46ae6e786771c2d37065ef8dc09aab2d345068abf1aa93a9e6288177144e3a9a8d4cc510a9219d475351a798a2237c4128ea6a34b314423e8ea6a34731440c88ea69b4f265c10e8da70dee1f927bfc9971b4e3dfa7afc3f91ebe11c42d04d9187f2364407b86649e8b07f47a286de9a37346c0fe501ba03607f28d0c1fd069a0f7a8cfc1fd0a4217228cec303110e1b1c2a24d8f8606221c4308d8e97630c0c363815c9f8b0d9425880c510ae3f145d8813f0b992ec647b8bb0a01f403c1b2519b86ca0f941b94d5b8896012c45e897aa00b112c1ce8d5b20093626225804b1ab61f6a79acf3508953d067a0844a9e8f0e740258f4709b136ce1ce851120093e7e7cf839c9afb35f41c3839c9b7736ec15d818e9ae7063c6b98db29aaf355c38d82969f1f0a5c7c78d889f0f0c947c38150a33300fc36f51978962031435688da9f8f3f1c2584efb9df603127cbcf970cb215e28cac80d0af1) (ReplayFast.packedGroup 6 0x32cc952905aa67335d46538ca1150246649778be917d64a8647c92a0a66f2f1c6538ca117d2095c85853359efe406c5b890b317622f848cc5333a65626f47448c4118c23dec998c5b908623c764dd8ca2a65f42d47ac8f9f1efe34ec67d875508ce3d34993898d1036095c72b82651ebe33a49958e89137a3104797932f1036395c85a898d19ea33dc6798f2f184e2f3c75e8f1d0b46409c2189328a65f309c80e932d93763dea995ccf519e64b1c82e5329900e3ff2989d311256a310495c505fa0be4792993d29b252e359490a8f8d203e40dc33c8255216a3d647cf8d3b1a7e4102966cc7b24824b447a48f9f1eb242d412a8679203e3d3497c52b7979a2f945f18ca719423cbc7e592b6a6234c447ae8f49259a4b447cf8f59216a095433c901f1e9a4be2966d3111f1a3dfc80d8f491b6a119c7ae8d751a1a4b3475292f91e9a407c33c8255216a3d647cf932726223d747a492cd25f23d3480f867904aa42d47ac8f9f1efe406c6ba931f26264c447ae8f491f1a34349668ea5201e361475092f91e9a407c33c8255216a3d647cf92bd1b6a119c6b28aa5163e3a6477181031fc2326c61f91c6a64f49e417681e725de4aac0918e991dc5307e60f90d8a64b3184795532398624c8609991c69d3332f47408cf919e61bfc7b189dd22c615ac74c531f9f1a34348078d851d42359458f8df9187e360a98ecca7194a33dc6798ed122c642fa966cd0d26223e348078f491eba31c4750931926363d3497c531b9efe406c6da84671d0235d46868ca7194a407c93c867905da079c12a90c325de42d48b58f591f3e4aac0918b5d01423b8c8ca8f6f1c9e273c720870f1f694c6661f8f8d1efe406c6b28b1f1aea4c6474193152392471c6ef8ddd21ea309c63390d91d7a3bd44e39198a6333e347a48f5d26320fec98d8f7f1aca2c7c6da8467194e329485a8f591f3e4aac30491c91bee4be47af92cd21814c6e12a8679203e3d3497c53199a1a3e348078c711d423dfc80d8d65163e3d246da84671d0235d46538cf9194a33cc98c931b1efe36d42338d65163e329c6528609239237dc97c8f4d1ebe407c33c8255259a430298dd2ab0d964be489d92ef1e9a111c2378df9203e3d8c8e486791d26095485190b504ba3d64771894f23294c667a48f5d1f3e3d6485a82550cf2407c7a692f8a62f1b3498353159a1a3e34891900ea6274aac97dc6cb25dd4c4694d92971aea343481b92410eaa3fbc2338f79262240dc3aa84671ef24bec67d922d25f23e7c7a68f59216a095433c901ea6234a7436581e7245a4be47a68f7f24f2406c977901f1bf219e412a90b51eb23e7c69d8d3f20822c7c61f9304a61f1324986ce0f21e94c2e6fc8c3f1b054c16686929b252e4c147f75309a5f23d343aa84671ef248b467d8f9f1eb242d412a8679203d4c1e6e18bd521b14c168e48d831d4208d474e53038a5e41ca980cc6721e945164fa8afd04f94b666ee90d8a5ff472461b901f1f4d4bee97d8255216a3d6481b875508ce3de4686929b252e49047f7922d1f3e34ec69f904125f6095485a8f59206e1d542338f79245a3e7c7bf901b1a7e34ec67e92f71a1a4a6c94b92411fde3a046ba8cf919e6328497f8ef523324b6497d8255216a3dfc80d8d7525fe3bd48cc8b1f25f23d346388daf05da49e428e8edaa5b33a8474e92d920220bb4977812316ba02847719195228a3bea96ccb1f1a7e34ec96b92d925b61d1c75e4daf9eb240dc3aa84671ef248b47cf8f7f203634ec67e8d0d25364a5c9208fef1d0235d467c8cf319424bbc0918b5d01423b8c8ca901d228b3d8c2978447228a3ec482f8daf06a2478a97fd2fb04aa42d47ac90370eaa119c7bc922d1f3e3dfc80d92f71a1a4a6c94b92411fde3a046ba8cf919ee4b8480882ed25de048c6e192e30ad6401a970cb1f1a7e34ec96b92e0a5fb4bc480752fb8cf24bda978d2f11d494be66ba92f51d594bde6ba8ead203e3d3497acf4517c24992979d01d1df64bc66388ea0a5df2dc48ce911525db2f848cc52eb9f3a46ea974cc3b1ef54b9e67b8cf325cb15ac79952e397aa2bfc86c52e1a5c2471c8e58c1b1862377486c8aff1d794b8696b8b1f25c24b5c5528b1f17aa2bfc86c8fe11bce377464d91c91d4230749448e9ca5c33af4618813323923a846ef8ddd1d3a4b7e07190d925bb309c87a52db9862271c8e352d9a5ae2a9458f8fe10df6303c75091c723963a7460e8ddf21e94b5e30483cd25ab3a8474e52d398c23dea966d0b51d02343467c8cf31b1a3f747b18ee3136e4b347b752d19a16341c95752cf99ea33cc82e85431f094b3667a8cf30ef626f482e52cb9d76416a78ecf331e3a416a762cbeb179e30f47018ec517d62fa45e78c3d1c06302c6068257238e09f40ba838b229637449008c290e3a4b22762cf2f0f2a203c5a59153229602b48e48ec51bb62b1493352c9958a3f82963cfc1235d4b162d68609079a3ef2961cb1f103630f46538ca117d22fac94f89c702a62f2c8e390b111de2ef487152c1a3f6179c7f852bfa57a40dc5528b1f1d7a342c68391c70a3a303c7f087471f563fd479a52bda06e342c6838609079a3eac7fa8f34a5773d348d052b997d62fa46538ca125463af45e78f2f11f24ade5dd90b0a56b329c76a8ca1215f3bdc5d38bab175a42ba959d1a1203e3d32958cc4d1fea)))) (q (q (ReplayFast.packedGroup 6 0x4b0a9b2d2f926ca36847a65365a6ca4a9c98c92a8a6cb343494d92971fde4be47a6932726ca4c6c3aa8467254e4c649ad8be7262239e474093131aea33e467b90b51eb24bdc7cf92bf202233ec94e82ed1b5e4bbc98b9354a6cb095433c901ea6374a9c98c935b17ce4c4c6ba8d0d206e4b447a48f8d1b6a403c23392a925564be47a6901f263649e433c8ea105da095463892ef216a3a940919364a553079c93c8f4d25f14a9e9538da11e9a4be2953d35b26224a9c95492f91e9a2f845f19313194e3b548cc90b31dee4d7412a8679203d3d767ac8f5d0cf14d7685a8f59257e1e9c94e52a9a54e343494d92971fde4c649ad8be117c62f9c9888e791d024c4c6d18d75194e33e46798ed525f246647a690b3264e3bdc5e692a926ba404497b52a984aa3f9c6ae8f9f15024bbc6e190d91d064aa49a989dd26923d8c4388dba9ebb42d412a52a7a6223a0481b93099e9239e46538ca5255242fa98cd3191b423d3497c5319a632095433c92f9203e3d3298cd35b17ce4c649889309254e4a740ec875508ce3d74686929b252e3fbc73c8e81262635d467a8cf919ee33cc85a8f591f3e33ec69d8d3f20822c7c8038ddd187e4722803d2e3266a401c06e81231b1a4bbc0ad905aa54f4c6495f8f59254e4be2984d3191eba343494d92971fde4d6c5f393111cf23a0498492fb25f237e47a69327203e2c7c33c8255216a3d647cf8cfd1a7634fc9858ea11d3a30fc98b91c9266a3a4c9b153199eba4d6c9888d0d206e3d247c693191aca403c6c2931f1d4a2c7c75092f91e9a407c33c825525f64aac0ec80d3264242d46da84671b963a647715321a5c6436475e8c1b26414bee98992fb1ae93d769ad8f5d26224c1412a867925f2407c7a6536d979a3d34993936b26a64d229b5ce830bfa43646e58dbaa57742cc80f92baa60b2f845f18be71d024c4c6538ed5216a3d647cf8cfb233242cc77b93699cf233d467981c3266a03746c68e5720b54b6658f8c3d179a4b648e44f5da06e3d249888e791d0233d46538ca519e642fc6598e5720b54d7e74185fd21b2372c771535399ea33cc9a9535b9aea49947a6935b1b424d7c7ae90370eaa119c7bc922d26224d6c6ba92651e9a36849af8f5d26d24d6c6ba92651e9a36849af81e720224c129b4d29d26d23d7481b875508ce35d473c8e8126262dc467c8cf725ee3e7c8088cfb1fce0bb48ce81230d4e401a9b4cf59216a095433c901e9ebb35d49328f4d1b424c4c5b88d0d1eba3d247c6901f1b6a403c98d92790cf2119c75082ed03ce0954638919d216a3a947ac8f9f2556048c9b2ce991dc54d7e9af90370eaa119c7bc922d26ca4d7c81b8d7524ca3d347cf8f59216a095433c901ea6cf02cc78353059aea499480f8f4ca6cb4d7c6ba92651e9a343494d92971fde4c9c58f93131dea4c448cc9365262635d46868d3f1a7649947a6929b252e3fbc9938b1f16e24d6c365919d1bf230fc9825365a53a076496d86a71d794d8e85193619d96204a9afd31316e24d6c6ba93111cf23a0467a8ca7194a33cc7a49319263e46740ad90bf1966416a6d0d24125a24afc7ac8da0a6bb42d47ac875508ce3de473c8441245a3e7c67d8cfd21464aa43315353a6a603729aac123200d4d6e9898b71176235d4932935b26aa40dc3aa84671ef24ad49888e791d0242d47ac922d1f3e395c67d8f3f07023b2c0e19334a6b7095433c901f1e994d664a89357846a4b529aad3111cf23a046538ca51e9242fc6598e571e7d4d4e6c68e5720b54d2667b8cf31e654cd667b8cf31e654c46988933526924d449a48be12626466485953519a1a4a6c94b92cd1fde4ad461e92b710364c9c7a692f8a69f3e34686929b252e3fbc7a69327163e35bc9a6cd0d1bd637ec6fb8f6f1ebe4d2e4de8ce316664caa961d12323914d266ba92651e9a4d2499a9311259a4c4c5b88bb1256a42d47ac8e811efe4cfc99a9311259a4c4c686929b252e3fbc6ba92651e9a4c9c5b88bb1256a3bd47409037267a4aac9619198a693095433c901ea68f419c9a2ce311fe14d0e47c87f704f94cfe3aa84671ef2395c61e931316e22ec4686929b252e3fbc6ba92651e9a4c9c58f881b1dea48b48cc8f9f257234ec69f919d26823d7c7218ce3267d4d065f58be9194e3284132837521614cfe686929b252e3fbc99589bd260a37ec97952bf9eba3d247cf52c3987a4b0c95f533d9e92395c67a8ca7194a33cc85f8cb31426416a989cf7f20354cd697c8f4d26264cd2999ce571e9a4c9c4c6881b1d024cdc5e58375253e3d7c9998ebca66f2fac72b898d10363a046538ca1266e42c45de82651ebe4cac7448c411e5e309c5e78f7b1e563af447781cd21c54cd612a8679203d4c4e9898d0d25364a5c98892cd1fde4be47a69327103649e499a92b5267a310495b533d9cae4c4495a90371efe406c7408d751dea4ce499d92aaa6271d5498984671ef248b2989d0b51eb2343494d929726224b347f792f91e9a4c9c4c6881b1d0235d497b8f9f20223d247808f7f20362dc49898f7f2036343494d929726224b347f78f4d264e206c5f0919921664ad462092b6a6273bd45d89199256a2fa498992b5103635d454092ef18824ae2989d29d26264bbc71f932f04fa2f2c94f8ebd19ca395c1ba93331ebd4cee7bf901b1e9236d42338cf5194e329467990bf2332) (q (ReplayFast.packedGroup 6 0x35944c68aa5163e3d246da84671a1a4b448079365262633d46538ca519ee33cc85f90c32332458c6d58f9325524aac61a935b204e02cc3d1909f13e625e46968d42a0a730c46fc91c8a6b70cac4038f251ada16e47c852a7a06e3e346b28aa525a23434807932f26ca4c4c6ba92a703ce3bd4955919926b6414c7ea8ea108623612953d32d206e3e346b28b1f1a1a4b44807931316e235d4932919d1e9a49e46fc92a6a0a740dc68692d11f1a403c3a38d850b723a82996d0371f1a35945528b1f1e9236d423392d11a1a403c9979365262635d46538ca50d960bb40ad92f925563bd485f8f4d2332365480f92790cf24af412a92db216a3af465e8ce726b639e43108f070166409a9adcf251e421bec9ad50a7937a4b1a997d32f17ca2f845f193131aea466485992b5214e4cb475e9313265e2f848cc90b3256a30cc6ba8ead1e8a3d34686929b252e36847f7932710364adc8298f1d15024d7412a8679203d3c769968ebd26264cbc5f0919921664ad46198d751d5a3d147a68d0d25364a5c6d08fef264e206c95b9053194e329478e932d1d7a4c4c9978be1233242cc95a8c331aea3ab47a28f4d1a1a4a6c94b8da11fde4c9c40d92b71cf22f9c829869d26da2f9c7ac8f9f26d23f9a9b6d0b51fce3e7c9b64f1da04a4d743128fe72211429e95092eea59b3d547c4532fa6364ad49898d751dea46645f48beb265e35d49328f4d20a63d749898ef523321d542338f79245a4b34996931b256a4d94540929d26a24d7412a8679203d4cbe95092eea6a33d349a88ebd1e9a343494d92971b423fbc993881b17d22fac94f8bcb04fa2f045de8e3f154a1bac3aa8f9f1fce4cbc5a1874b232a140c85390031e4a32346438f1ca6a33d6485a82550cf2407a966d2cd20a64bdc98d92b5265a3af43aa84671ef24c4c5b8929b252e35d46868ca7194a499477a922d1e9a46646d08fef264e2c7c7c9919d26a24cb475e8f4d1a1a4a6c94b8da11fde4c9c58f92db1d2639e4829869d25463e7c7ac90b504aa19e480f5351a04a4d743128fe722114a8e67d8cfd21464d8499a52cda0a64bdc9968ebd26364ad49898b7125364a5c6ba8d0d24ca3bd49668f4d23323fbc7ae89c7264e206c58f92a3233a4d447a6905326364ad47628f7f267d3b167ac90b504aa19e480f53519db64a72984cdcb10e24362996d32d17ca2f845f19053262635d475691991e8a42cc7a692b51eba4c249968be11aea3ab47a29313233242cc95a8be517c6414c9a88ec51e9a3d7452c929d0d3a4da412a8679203d3b1695092eea6134bdc9848a59253a2a0495092eea6132f846ba8ead1e8a3d34686929b252e36847f7932710364c4c8cc90b318824ada9b4cbe7216a3d647cf8cfb26d14c462a69030a65b414c98d92b5265a04e452c8e790eaa119c7bc931316e235d467a8ca7194a33cc9888f5d253a3bd4916919917d22fac72b92a1233a1a7482d84d312063b1c98490b51fce332a988cf4d1af14c263aa846719ea33dc7ac90271f3e33f484e879f1ced4cb699690b504aa19e480f8d751e9a4992996d05326364ad49969309179e4d94989929b252e35d46868f59257e4c449208f4d1fde4c9c40d8aa526723e7c69d8d3f1dea46646208f2f181a400c7928747246b16e496a5339988e31148015309a6124c6c9898d75257e4a7499c8ef4a6133d6485a82550cf235d480f8f4d24c94cb6829931b256a4d9497b932d26124c4c94d92971aea343495f92411fde4c447a69327163e2a9491a8f9f1a7634fc77a92d723324b6c76253099eb242d412a86791af2407c7a6532da0a64a6c94b8d0d1efe4cb47a68da11fde4c9c40d8f5d253a4c24829931b256a30f49898d75267e3bd497792b923314c267ac90b504aa19e480f532da4ca35d2988d2651ae94bde80892f6a67f1a7499f4f5da57e3d7480f531ba6262dc45d85053a0a64c6c988932d256a2f3473c8be1206e3d246da84671f1a35946ba8ead194e32947a290bf22763d348b18243203e19e412a90b5266a3a0c9af90d91f124c246e589ff1dc54cb65f09313233242ca829d3112636414c0e192b4a0a72f84989919921654cee6e192e2a6234c6c988931b17c24c4c95a919921654c465f090371f1a359440d9313233242cc62092b6a54b46ec7589294a6374c6c955936526262dc46ba8ef517624ad43d3903725f23d3480f867904aa4c4c8cc8f49194a329c85f8cb31b6a119c7c68d6510363dfc952931323324be481b8f4d203e19e412a90b52622395c99d52a59d7a30cc94f8c271cae4d049529053265a3d7a963d2c720a53b561658da6a6ab46bc6d7cfc11e353f3e7e7907a981330246f38da8a6233d6481b8f8d1aca2a9468692d1201e3d246da9310a65b40dc7c68d65131a4b446868e89137a4cb47b75311a6221bec2818ea1232a36143c587471ede2d847905311a06e3e346b28aa51e9236d42338d0d25a2403c8018f250e8e15346c28ee31d4219445348f6ea543329c65092a0a6374c6c9898b711aea4be477a8bb11e9a4ad499c9278a69f42d481b8f491b6a119c9688f7f1f1a35949718dcb1dc627fc9a7532381c62bfc6c28ebd26463a8298dce6d206e3d246538ca5263644ec1219024a6b73a843a38d84a63739b481b8f49194e329489d824321021a7499e9036a63337ec6c191c91d4200b46c252a7987e) (ReplayFast.packedGroup 6 0x40dc7c68d65163e4b447bf8d0d201e4d949898b7122464b0c61f91c9233a37ac6f78df71b4e3d7c497934985963d6a9a9d0371e92329c65290bf2186365476190970a2646e27d5cc61206e3e346b2898d1a16341c61a8ff51e6a278c70491f51ef63e044bb846521ea3eaa93ec9e325594cf63da90f4a44340dc7c68d65163e3434968900f262635d4961933d2441350e6c08fb4a553030c7bd533da2464b6a99fc8fd074e3ada607d2ab206e3e346b28b1f1a1a4b44807931316e235d4607933f2556303c81b8f8d1aca2c7c68692d1201e4c4c5b88d75267a49945d892a92586350c93c52a9a56a40dc9688f8d1aca263458f8f7f1a1a403c9b28c61258631040e192791cae21b4954533da5564c4c5b88d75233a40dc47e933ca67f3af49328bb1256a4cfc762927925864674619903725a23e346b28b1f1a1a403c98c8f6f06fa49f299fd31316e235d493290371e924b447c68d65163e34348079365194e329467b8cf3267e3af461990371e924d946538ca511fa49f493c8e3f19ca40bc88487dca67f467450992c324f233949a582e71e66141c867859d237244243ee4ec59a86403a9a5d0371e92329c6528ccaa4fb40dc7c68d65163e4b447bf8d0d201e448c98c927d23923dbc6fb934b1ebd4a8e672902e9a8712542c892f0a5533d7c71e8ce9205e00347eb91af1d1226f47958f7b1ede323c954534397d22fac9a152c3987e4b0a970c6b725531ed47c852fb987e4c62607cf4d24ca35d29b0d36120c94db671e902ea65f09546ae532b91fa4caa9b2d29b252e34349b2932f26da2f8c5f28c0f1efe4be47a68da11fde3d74993828b25f64bdc67681e725524a746e192e3228a3d7c71e92e12066395c13e8bd121b23a0c75e92e7197a15ac1738ebf1e3e350a9b4d01f0cf2095485a8f591f3e34ec69f92d4a5c34db497c8f4d1a1a4a6c94b8da11fde4c9c5f38c0f1eba4cbc97d92f703ce4a748538ddf246a4aa46f98f7f26ca2f8c5f28dc3228a3d7c71e92e319da2a943aa846719ee33cc80f8da70cf20b2c12a90b51eb23e7c67d8d3b1a7e3a74750931d1e660b9c78f8e5723654c7673c87a31e4a22bc81350a7a03e19e412a90b51eb23e7c69d8d3f26b54bee94d92971a1a4db460792f91e9a36847f79327163e3d747bf8be517c64cbc61f92fb1bf245146b791c91b06395c7af929d024e08d467583fb214e328a97dcc0f25f23d347ae932f262635d497d929d25de4cbc0ad936d1efe4be47a68d0d25364a5c6d08fef264e2c7c6b78df71ebe4c746738def194e329467b8cf31b4e0b2c76e87eb1d96442467d936925c1429e72290a6a46b038c62f90f4a6d339e4799531da6da4be47a68d0d25364a5c6d08fef264e2c7c9718ddd1add3b067608f06981f4db45f28be117c64cbc6ba8ead1a1a329c652903725a23d247c68d65201e3dfc58f8c0f1d7a30d4673931d228a4b0c9b492791e8a42fc7af8d951fae32f472b921f0c0e4c562b58f06a6d33d3497c4f3b8b7210c47c852c39bf24b0a98ed037181e3af461a8f8d1aca2c7c68692d1201e4db499792f925f64aa47a692ab24f24af46b79323238e377c6ee813321b23a8461392431b09303e81b8f8d1aca34349688f4926da4cbc6078dc3262e4b8c752931d2555303e97c8f4d206e3e346b28b1f26da4cbc97d92a9255649e49718ddd1add492e7c790272495301e5f3901f0cf2095485a8f591f3e34ec6034c1d963e4b8c6f38ddd2392472c60e8c9b25134a247c852a9a62635d417692eea65b1b346c2536d9aea49947a6936d265a4aa497b93651aea49947a68d0d25364a5c6d08fef264e4c4c77a932f23322dc4176919d181e1d542338f79245a3dfc7af8e3d19da3d7479d929d131a2a9467b8cf3216a3d647cf8cfb1a7634fc9b4929b252e34346ba92651e9a3684996875508ce3de499792a925ee48b47ac8f9f1a7e34ec9b28fef264e4c4c77a919916e20bb48ce8c0f1efe3d7c71e8ced1eba3cec94e8aa50d4e1dec2b592c7137a4cc498a53699d7a32f49b48c351cf21e8c91a9026a6d33ccc1738ebf1e3e1dec6a1536d84aa19e480f4f1da6b61a9c98a4d439e0e181c8d9535b8b7210c496a53159e4a3c8437d874725a948d619588071e4a35b491a4c0f97d62fa48a252a9a65a35d49328f4d1eba3cec94e8ef526ca343494d92971b423fbc9938aa5163e1d542338f79262648b48cc92a91a1a4a6c94b8fef1a7634fc96b8c0ea5533e7c7ac90b504aa19e480f4c0fa5b63b6c75e8c0f0d4e3c92603cd3f25ad3cee99781e725ee30fc996875508ce4cbc9b28d7524ca3d34686929b252e36847f7932705164bec0f392f726263bd48cc8b1f17d62fa46fc8f3b047e301c6d48dc71cae45147a68cf919e63dfc80f8da71ebe19e41658e3719ce09548d990b50fd63b8c75c8c0988be17f47b152a786b630a291cd1a122293e3e3aa84671b463e3c8139238a65b4cbc9898b711aea40dc9688f8d1aca2c7c99692a71dea467460486a7206e3e346b28b1f25a24cbc95592a91bf24c5461f91c898133af4604931325523e4c8cc4c09a5564cbc65e8e791f1a3594552828b1e924d949898d0d194e329467b8cf3217e46648b18f3313e63a0c6168d2d1d4a285c9218f611bbe3022953d32d26262dc46ba92a724ca3bd48ce8f4d203e19e412a90b5265e32f475e90371f1a))) (q (ReplayFast.packedGroup 6 0x4c8c7a6901f0cf2095485a936526e64a24672934b0a5e303c7a48db508ce4c4c5b88e41205e00347eb92c318c240dc9688c0f1a1a3e348078f3b1aca26347bf8d0b1a0e31047bd8e571d1246bc7fa8f5f0a6a3cd2961d2b517622bfc9849307258547b67b792fb26e23a9498f8d2d1d0615348f653239aea468493290b3256d4a2681b8f8d1aca206c6ba901124f24aec7a692b724c94dce630903725a2303c6868f8d201e3cec6b2898d163e30fc9b991c91ffa377c64c9288a3db47b47298ee2a13f2ec495a4ed1a06e3e3468692d11aca303c7dd8ebd25f63a9485a8f491b6a119c6ba91a124ca4b8c9848dc31dc63f7c88a4c1d954a2bfc60e8fe09f77303c81b8f491b6a119c9b28f711f7639e47688ecd0e46409c85a825526dd3b3665e8ce7206e3d246868cf519ee02cc76690971a5a1f8c75f90cf1d8e25e484f4ed19f76303c9898b710f4e4ad48598bb117c2466295ecc0f206e3e346b28b1f1a1a4b448078da31aea19e46ae901f257a3d34768932324c93b4681b8f8d1aca368c6ba86791aba407c95d8f4d256a4b649324fbb981e40dc7c68d65131a3434968900f1a16341c79d8c351f763dc476892dd26960b9c81b92d1181e34347c6900f1e7635945528e4125c23a047908e8325cd4b862698c35206e4b446868f8d201e3cec6b2898d25c2361462f8f7b1d124b3a7ddcfbb1edd4b769b192791e9a4be2768d037186a4b446078d0d1f1a403c79d8d65131a342c6838ed126ca4b7481b9363202233947a48ca7194a390481791090fb93b467dd8f6ea6e342d46b28d0d19f23a044db8ee31eda3a0c37f8ea518be4dc2970c007206e3e346b2898d1a1a4b448078f491d42433c2328e4b1e123a247f85363986a303c81b8f8d1aca263468692d1201e4dcc09981cd1d4235b46c24fbb9fea3cd462e89e31ef53e465b08a691f214dbe33c901f1e9a4be2961d2c3222d4b7681b8f8d1aca206c6ba92bb203e36ec7a69264a63f3f547908ea116c23612996cc0f206e3e346b28b1f10363434968900f265a36ec95d901118624af49b99323263e04cc6ef8ddd1d42436496e8d84a65b303c81b8f8d1aca2c7c9898d7524ca3bd47a69279257a4b6c8cc53218ca23e12891ce4b23f54b0e7788ee2a63f303c81b8f8d1aca2c7c61892bd23914d4e3a390f4a6bf42d49898b711aea02844db919d1fbe3b8a9b9cc0f206e3e346b28b1f257a471a982d19921654bee3a38c6716c24dc2607d0371f1a359458f8d0d25a2403c9558c0f1d8a3a647b792fb24f23d3497c4e999d32403a9b8ce0721e9303e60792ab206e3d246da84671f1a35949b893051d7a4c249b9935f206e3e346b292d11a1a20047b793531d4a394c798535f9dc642d412a8679203e3d3497c5373a60a3af481b8c0f1f1a359440d9373206e3e346b28c0f260a3af49848bd526e24aac7a48db508ce4b44686935f1dc620047b7934b26a63a94696931ea6a73184366933d9c0e4cf2982d371206e4aac7c68d65163e3434968900f26ca368c6ba9305197a0e34673935325864d9498292ab071a32f46739353206e30d47c68d65163e3434968900f25f23d3493c9123265a4c82961d0b504aa19e46ae901f25864bec7a68f6f23420df488a5305a6e2303c9559305206e4aac9b78fbb1f1a34349688cf719e64d8c81b92d125564dbc7dd93711e9236d42338f8d1aca343467b8cf318be4d2c1738f331d0617f47718e0f21ea1ed42a98f6ea6c73a942838f3326960b9a982d0b504aa19e480f8f4d234223f4982532da06e317c9b88c0f25563e346b28b1f1e9236d42338d0d25a2403c97d91231ede47244008ddf1dc60bcc87a536fa6e240dc60792ab1e9236d42338d0d25a23e348078d6526ca35d467b8cf326124dbc996936319da4b847b78e4110020df48178ee3001a42d48b182551da219e4752901f262e3d3491c52e19a1a4b4481b8f8d201e4b847d55371a6e24aac9ba838d197a40dc7a49365194e3294673935325f242fc7a68d9524f236641d39220a6e33af49b890b504aa19e480f8f4d25f14dde75f8566a65b2f5461a8b1f224647248e38ddd026643649968ea0a6eb40dc6078f8d1aca206c9ba9377261640dc6078be125563d246da84671f1a35949b293131f764d849af8bcd256a46648595377a16a095433c901f1e9a4be29bacebd26e24dce85a82550cf24aec95bd2b51882070c95b5371a06e3e346b28c0f26122f549558f491b6a119c6538cf9194a33cc9af8ee31ec6332c297536199ee33cc9b08f329f77284c955530ba06e303c9558f8d1aca206c98592bb0cf2095485a8a131f754dbe81b8f8d1aca303c98492ab10363d246da84671aea4dbc22f92aaa6df3b8c85a82550cf24aec80f8dbb1e9a08b447e91a1260e4452982cbe517c635d4859911525424ad298ccc3126313eee7c68d6526122f547a48db508ce4d9467c8cf326be3eec7714e9986720ac497853219b0a471c0998ea0a63f394c8f65363a55640dc7a48db508ce368c6ae8255216a117c7714fbba0ca3eec7b1530ba56a070c6dd530997aa4c226ddd2b51866401e95b92b4981f4aac96890371a1a3e346ba8c0f24ca3d348038ec524f232f41c68dbaa00f0e3465e90371aea49947a68f4926ca34346538ca519ee33cc6738dbb24f24d2c1738ed1219e16748dc91090fb936ee6ba92651e9a) (q (ReplayFast.packedGroup 6 0x3d7c71f8fbb09a63c7c81e8edd085a3d52803d3271e9a4be26bcc4950b224102764cdb51d923af46bc8ed51d92339475e90071a1a4a6c94b8fef26364bb495a8c331daa4c4c6ba881b131a36ec77a926523323dfc94f9341184e3d7c72b8a131ef638f47c7531ba64e3d3497c4d79a53a3e347ae8d651e9a206c6dd8d789f1f3a249634ec99b6a4bb495a90071daa35d47568ec9179e3e3c686929b252e3fbc98d92ed256a3b549898b711aea206c4c692f91efe31046309373256e3dec8cc8e5726823a2495c8f5f233a3394995531ba64e3d3497c4f8fa53a3d247c68f5d1aca3d3440d898d1e8a4d047d38ce51c7a31046308f2f1ef6395c29d8e891f1e168c963532b9c7a4caa803cd0d25364a5c7f79007263639e46da92ed256a3a4c3aa84671ef24d949898d75245a4be47a68f5d253a070c79d91991dea2f8c5f28bcd26c1401e9938f4d25f14d869b5936111fa4a849774f3b9daa33949b2931316e235d45f093431cae3cec8ce531b9b6a4c6c7498d0d25364a5c7f79007264e3d3497c531ba53a3d747a692f8a00f4bb495a8ed526ca4c4c5b88d75103631048038ef523324ae46728e57233a3cee6488f3b1f754bb698990b325da4c6a79dccb3001940a68148ee2a60b376c6ec90e69b774c4c5f093051b753b5676a8da11e9a4be276aced51e9a4be276aced51e762f9c686929b252e3fbc6da92f7269a3af46189327180e2c7c8e491c71bbe377409992df26d14c366b2930d1d494c766ed8133028a413c6458f109dab3cec5f08be71a1a4a6c94b8fef1b6a4bdc9a68ebd1862380c98992f923323d348598f5d264e4a7458f8ed5256a2f3498e8db525ee3cec686929b252e3fbc97c8f4d17ce4c6298ed1c9238e4b646ed8133028a439c64593689dab343494d92971fde3d349938b1f1efe4d3497b8ebd18624d946ba8cbd071a3b546868db51e762f9c94d92971fde4c6497b4ed5a0a6472488a8deb1bde37dc7af892f1daa3d6a79dcd0d25364a5c79d8feea63f24bc80953719ffa309c7974f3b9aea49947a69327163e3bd49a68f3b1d794d2e67d8cfd21413e4647588071e594d369a68da11e9a4be29a7cc6721f936164078b4b229636147a9534d9a1a4a6c94b8fef269a4c9c7a692f8a4fb452c86e534da69a343494d92971fde36d497b8b1f18c230fc97c822d13623d3493e8be721b24c646c2527d9e9a35d477a8db525ee30fc58f875508ce3de4989922d23324c648e491c71bbe147487a93689b0b37748e44f3b9b6a4bdc3aa84671ef24c4c916919926324b6a9a6cd0d25364a5c7f7934d1a1a4a6c94b8fef1e76263458f8db525ee30fc630875508ce3de49898b711aea48b497c8f7f2632471c8e48ffd1ef6377c6f58df71bf232647448f5f25de4da467190f50d9a02645d88d8524fa4ad279dcf4d25f14d369938f4d25f13c2e3668bd51bbe377478590dca22f37e48e1523f8a6a48fa98cc23512a24da295dc8711b963d4a82dccf519e6416a766cecd1fd94cb675a91b29d9b3d9c297536b99f63e7c9b553638656201c0678f2c9f7b16b411a89511f7940a622f9028a4fb24bc2b592c69b0b30fc701881b163e263479791c9238e3ff45e38ddb1bde302c64c86b521ce473c8fe8a52a57b16b461f91c91b0608d47de4fbb99ea33cc509905b91fa416a913d00f079a18249134c0f986e37dc6c14db5a6ca343481b92d11e923e346da8467181e3eec74992bd25e23dbc6c28ebd24fa39e43d3872326c64ad47669027216a095433c901f1e9a4be29b1d31316e242cc5d88be123314c8e7039234a6df0af4759527d9a16341c93e8c5d1fea3cd293ecc35206e3e346b2898d1a16341c93e8f7a9b0b40dc7c68d0d25a23eec95e92f11ede3a4c6078d65131a2a948078d0b1a0e318435392fb1b0a3a847fa8f3513c638249248f091176325c7f052f1a01e1c3c34b92f0a6e735d485992b71de94af660790371e9236d42339365257a4dcc9b78255216a4c8c9b98ebd26c649e47a692f8a6e7303c353937324f23d3497c52bd9f763a4c60790371f1a359458f92d11efe3434807931316e24af475e932d0f4e4ad48598bb1257646848089053263235bc88b8f6f0e964d32996d2bd265a3af295ed2bd04aa303c81b8f8d1aca4c4c5b88f3b14b224d495a90b317624d3c95d4f3ba5f23d349b99278a64739e43918ecd204d3eee6078fbb1d7a1a9c991534fa3424c1c808934f222d4c8e7dd8ebd181e40dc7c68d65154a3d246da846725a234348078cf719e64c8c65e8f3b1ede4bec7c88d851d4a3a8469692f91e9a407c9a5867905ce14bc12a90b526e24c7c98e8e8311e93cee9918f3b19da40dc7a49365194e3294720902f22121f7279dcfbb1d7a303c81b8f8d1aca2a9458f8f491b6a119c68692d1201e3cec7b792fb1f2236147528ea11b463d3480f92790cf237ec60e825523964d7c64d8f249b4740dc9688d0d1f1a403c6078f3b1ede3e447dd8ebd1aca368c6ba92651da230749974f3b9f763af460790371e9236d42338d0d25a23e348078d651b4635d479d93731aba49e412a8f4d216a468493292e315fe4c249838de71dc6445491a8e4f1de23a940a38d2d0dfe3e62991cfbb1d7a303c81b8f8d1aca2a9440d8f491b6a119c9688d0d201e3cec9918f4d203e4d2c33c852f04aa42d48f690371f1a359440d8fbb1d7a) (ReplayFast.packedGroup 6 0x4aaa717cce51c7e0af43ba8eb31c5e3a5a6eacdd523f1492e6978d35218d49de0a582c5227148ee91d92eca6cb3be497653419d5a48ec8cf532799c6368651986ab1db947065198edca13f3be468d52b19666487a858cb4d2161408e0e88ffea0b737bc90752ab87823b626add0390d1e46446818d5aa56b0d8489c4f5d98d231bc87652d183a23a82976d19f1b154c7e721931e99ef470c686c7ef23894c4e4198ce71c86334a76acce71bd637dc76b8fa6a4a3494477e4f77a4a23dda918cef9246148969128b7117ce46727d7cfaf1daa401c73193131aea343467b8cf325da401c73193131aea34346538ca5206e4b447a48f8d25f24bbc8618f4d1d863d7496890371f1a401c731931316e234345f08bb1256a143445b92aa9ebb46648598ef5256a20dc24592aaa5db4bb495a92f925de3d347ae905b1e9a34347ae90071cc633dc679850d116e4bdc94e8ce51c7e408a82dd1991dea20dc245929d25ee339471f9023942623f4811905b09a60e04659903d1d9640ec7998cfb2199416e72b905aa5374a6c6858d0725614aae93c92ab1d8a33946484ed59daa3ebe80393131aea3ebc803931316e22f84300909e9f5f46648598ef50e0a4ad276ad007262635d47568ed525da4ad47d792ed256a401c731931325364a5c6ba8ead1a1a470497692b5200e398c989929b252e35d4686850d1efe4bdc97c92ef1e9a38fc6d08fef264e318462081c3131a395c9a08a131f763d7c2698ce9258e40f47449365205d47068cc8f45222a3d346d08fef264e318462081c3131a3bd47bf8be317ca122c97b8e3f1426395c82c8fbb04fa134c132903d1ebe33a49638c911d124d927d7cfaf200e22dc94e92bf1eb242d412a8679203e3d3497c4fafa3323d147a68f5d253a20dc77a53659d263dea76ad007262635d476a9365206e3d249898d75194e329472b92ef1996134c7dd5365a55622dc41b91991de93b569898b71256a42cc8cc8be11761451663291f4a00f401c6d08f4d25f14da649791ae9b6b31949235007a00e4c4c6ba8db526d24be47bf914525f2401c6da93691efe32f476a8ced26ca4c4c5b88d75194e32945f08faf1ebe470493b919ca28b466477a8faf17c62f947af9145197a3b546769365194e329493b5145a28a4bba93bce3f074e49da9b4c56b200d3ebe65e8ed519da4d946538ca51c7a1dec93bcd991b2a49dc0068cbd1d7a3b5467693651a1a33dc679903b1d66144c866909719f63eba6dacdb526d24be47a68f5d24961a9c94e4f3f9ece35fa925d2f91b6a3dfc9b48e791daa401c6769365262635d44e6924b1e7e4bbc6df8db526d227349258e791daa401c67693650ef633e40068d95260d33e66da93691a1a4be47a6929b252e3b548038ced1c7a39e43bd92c7137a4d944e6924b1e7e3fbc993902f1d6640ec749859125e633e4059907e9b7f3d7c8e091991dea2f8c5f29144a0ff365484a51c197d62fa48a24f3f874e23f479f84d31d7e4c1e05990949bcf33b464883a71da54da6686929b252e3fbc9b493271e9a4be2798c7471c0e2d8488f4e299ac6324c7845369a62635d49b490071b6a343494d92971fde38a46ba93130eaa119c7bc922d25f23d3465e90a71e622a9476a8ced26ca2bfc9718de7260e3c846e7924b25de3a040598e3f074e3fb46dc9096a6d33bd48cc90071b6a343494d92971fde38a43aa84671ef248b497c8f4d197a429c7988aa51daa33b49b28e571d6e3a047908f250e8e1bec9b44f318ad6401a6f3d0a718c22a9457f92e31fc2379c457924326d14ba670290e6a6df38d49b74e299b6a4be47a68f5d253a3b548038ced26ca32f41c68c611c5200346ca8e571b3138a66868db525f24a6c94b9007071a32f43aa84671ef248b47bf898d1daa33b47f793651c523a4c3c384950b224bcc9748ed519da4d941d38d990026363482d52e9a5d23b5467693651b2a395c6cc52e999f23acc71e92e89c533d346da8f7f1daa401c6768d0d25364a5c7f79365237240bc2ce8e291c7a39047988f5f25e630ec0618f7b0d6e1ed49b452e9a5d23d7a67cc7a90cc6028c35e8d7526264bbc70092f91e9a10141458ed51b6a1d5467a8ca71a1633e46528ca1057a42fc6d391e3238233ec67e8fe720fe406485a8e811eb246545c48dbf1b514ba606192e89b7724bc80b86072125401e8038dbb1b6a4bb495a8e8725f24d747a682550cf2407a7c8d1271866201c7c88d6d115e3c426ddd0071a1a4a6c94b8fef1daa36d43aa84671ef24c4c5b88d7525da4ad46dd8d0d25364a5c7f792b9200e343494d92971fde4c4c40d93731daa36d43aa84671ef248b47bf92f925da4ad45e78ce51e9a2a9440d8be926823d7c71e8c41214e3cbc60693331e494dce8cc9372a5734c9c7a692f89b773af46198ce5245a4be46dd8f7f1e9a2f345e593271dea206c8cc934125722fa47af919d1c7a4cdc9a853438b7210c4788524b8eaa119c9254dbba5da4ad49898d7525f23d34993881b1b764a7c92d4ec98b7211947fe50079b6a401c94e8f5d1e9a4be2803cd0d25364a5c7f790071b6a4bb495a8ec91cf21d542338f79262635d467b8cf326864bb495a81c31d914d0e75e922d068a4d0c5f18be117ca4dac8cc8f3301ba363472b92a11f7644529a1cf7f25f23b5467292ed26262dc46ba8ef523324d0c72b9341233a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x492e7678fd72496434283bd07120ee1a6c6d653179fd24d02712c13925bb14ec79751e19c7e40ea6adc02d25a94b7e286929e975f2ebc85a8f5925be3e3c75e875508ce3de46ad8cc7199233ec6808d3f1a823aac79b8c1d174a3e1c33c934d203e49446cb91e11c46390c71f8e391f4e35747868c2f06ea3ddc6738cbd1066234c96e8b1f20b6398c849856b0fc62e4c009912f1d9636348db8645199e389296ecf791f0e19e47558f371a8234fc69d8d0119f642d47ac8eeb20823cec7f78f4f25b947866ad8cc9198e2ebc85a8f590eaa119c7bc8f870cf24d349288d97203e30745d28eab1a8234fc69d8d0119f64b7c7c791e11eee339c4699317030248e44698cbd19ce395c7c38679203e3aac6a08d3f1a76340467d8ebd05da334c8498e2f1f4e2e4c00982231be229e46178ecb1b1a3b0c8b68fad205e3a242b58f330de6443c1b08ee111fa36fa91ccd5d24723af46188e03163e06049288d9711a632f46738bb31cae37446fb856b1e0e1f8c5c98013044636547a5912f22663b2c79986450de630b46678cdd221e439c95a8249028a1dd47d691c3236e30547448e63260d48e67d386ab26594c5e5d790b51eb2356c3aa84671ef23e1c33c934d183a2e948f08f771992331c9288d9711a6339c80f8eab1e6e350469f8d3b1a0233ec96f8f8f1dd6410479d8fef1e9e4c5c75e90b51eb23bac79d8d411a7634fc8208e5711a630d47f78f4f197a339c5db901f1d56340467d82ed19a6424c7178fa71726004c6f88a791d9636dc2b58d7f1e66191477186f3185a3d0470885351f5a45548fb53179aba4b747d386ab26594b3e45b883724b540fe6199041131a1e9c9ad8f7b1e12317c62e8465207d47466f891d0a5cf23f47aa8edf20314b861d38ce71e1e41fa96ecebd186a234c65e8ce7176e395c85a8f591dd637dc2b58f070fc62e4c7658f330c8a1bcc1918c2d221e3d0477192b51c2214d43ba91ff1e1a05ec8e8ca791f5947865d790b51eb21d542338f791ab630745da8bb71766395c6648cc71f0e19e49a692511b2e407c7a68eab1a82340467d92df1f1e3af4619905906ea362c7d38f4519c61aac76e81530fd63c7c76584d323c2206c58f831323a2338c6648cc724a2365c3558edd1fae24f47678b8b1e3e2c042698ebd186634fc69d91391cf2284c0be8a251e5e398c961902ea3a3357495589c725b64a7c8e18e791bbe3ccc99583231d023b8c825903118da0b748e851e19ab62ebc85a8f590eaa119c7bc8f870cf2407c7558c1d06ea3e9c6718e5725be3324663934d24a2365c3558edd1e3e134c3f58f4d20b2362c7a28bb3174a35047c78ebd23c23d6450992dd116e4afa96ecf591d7a054c619875508ce39e450985a31e5e4afc8138795100e0cac89291271b0e3cb28f0d32b22723a0447e8b431aba4afc8ca92ab138e140c46187a71db6478479252c39f3a1d2c4de8f65251332c482e51e1a2ae02b289ccce31992331c9288d970d563b747678b8b1e3e2c042698403226e1fac7658d411a7e340467d8ebd1e664cac3798a47025623f45a1874b221e44e469f8d3b0a2646ec7468f9ca27344e43ba803323c23acc45f913ca3db0a9c1989274a557143424592749c3f35fc7714f3b9a7e34ec6a9cc7318ee354c79d4e2f99ca3aac79b8f0d1e1e4dbc7178b8b1c3e35a49554f3ba16e31348248f4f1e753e6645b883724e9356e5d790b51eb21d542338f791b463e7a96fcbaf216a3d6460e875508ce3de496f8f871ab54dc66198e790b46409c475880726e13bc67868f0f23cf44b478c91e6a65f047404a925a9da346645608ef49a1b34b48854d5b8cf23d5c92b52bf9a7e34ec82090399dd640e46a092bf1e9e3fbc6268d5aa41f10f4686920e993736b48374fc59c163f129afc6ab236530763aa84671ef2368c7cf8cc719923544928934d1f0e19e2928d251175a3bf26d1d2131e9a407c7c38678a5bf2ebc85a8f590eaa119c7bc8ba51f0e19e472b88f915fa4d347bb8ce7197a15ac96f8f9f198e332467d8d011a823aac928901f1b2e3e9c46986ab1e0e2e4c0098ecb1d9e4c666c68f331e2e291c99552df8cf2407c7a6927ea69b3ab49a68be1203e3d347a24c07a38a455c8fb535d99ce4d729a6d01f1e9a485a9b0c6ab26e53cee6818f40a657160c78a8f6b245d4ade7408eb9220642d47ac8467232a36b44a78ee30bfa3db27c7cef91d554c6e15188d3197a339c76b8cd31d9e004c4e88f07071a4262966c9d117164b327f1c7231fc54a860e9910ea59b4b34759536b98d231bc890532d997a15ac3bd932d1e0d4dce71e9372a66f051482752b596ae4ad29a8cb6719563c7c8d15373a6e6487a999d1b326e70db45ef52b98ad638f43bd8f5aa3cf3efc76c80cb23cd49c622f9270a6bb0a8c71e8cd2975f427c7f4923aa3d30bb48f4909299b332f41c686cb1b3141fe65e82ed19f247a66ca8e3f001a3aca657ce9d005a3bea67cc56b1b3136fe3a58e8d1f3938967a58e25221634ac9178b5706c21a4c89c8d171b7d4c1e6db8d8d260e35fc67c874b1d9632bc65883d70d263c6c37991e9245e431c2ec8cd920fd33e674b8e3119f248bc5ab8361175d41fe73a8644a60f3fb47b28e2d195e32c488586931dc234ac68b922e99f334ac3798ea69b7f183c6588ee0a13f2f847f4909ea3f339bc79952ab8eea) (q (ReplayFast.packedGroup 6 0x4e3495f4fc7a13e42d47ac934d27114a9e60e8f59216a3aa477f92391d6b49446a8538ba1c24de436582ed1cc64df45f08d1b1e6e2f9c6be90b71b921d542338f791f0e19e45d78bd3213e407c77790b51aba3d6467388d31f3e34ec6a092bf23262bfc8cd8f5326d6159484b8fa71c861aac99650979cce37dc97f50e1a6fa2f9c3aa84671ef23e1c33c8be11a364de45d790e1269a3e7c84f901f19f633f46808d3b1a823d3492b90970eaa119c7bc8be71afa3e7c7c38679203e4e2c6a090b71a7641046738eb519ce1d542338f79175e2f9c6be8f9f1f0e19e480f938b1a8242dc8c9919b1a76410485a8cff19f63e3c9a68dc917a637445d38e63254e4afc0f383fb1aba2bf47e38fa70aca1aac95d8ee32092117c78b87eb1e3e3ae42698f631ed62abc9174eb59d6a02549534eb5a57e2bf47d386ab01f6412475a5097997a339c46990970eaa119c7bc8f870cf2407c4698ce7197a2f9c7cf8d411b92310c5d78bd31ba22e9404a8aff21be3d4c86d920d0a321a142b58f071d7e3184353934318523c8461d930b1f4d425e95f838d212e0e344698ce7197a079c57e8fa705461aac98d8f071c4638dc3f18b9300263d2c8978ecb1d9e46dc78b93811596345c667922f1a2a23d284bd09704463afc8b685672696418c543902d197a4d7457e8fa6a05b3a347be50e1a6fa3d6485a909e9d6b4e0c75a8f16a54f2ebc5f38dc918862f4c6e88aff21be4a9c86d4fc7986237e46218d8320a6416c7e386cd190643849058de8a54f46246308c350d4e4d0c9538ffca6fb1d542338f79245a4de49be90b51eb240b43aa84671ef23e1c33c934d27123e7c67d8cfd19ce3bb49c6902d26f24df485a8f590eaa119c7bc8f870cf24d349c48f9f1d563cec9c7901f11a632f46738eed1066424c1118ec300263b3c6c58f4d1e8a350477590b72326466c69d8f8f175e4afc7d18f4d23da4b227d1cd5d1922421e4698cbd19ce20cc849822322da004c6c68db71d7e350469d856b19623a347ce4cb18e96411c7b290c919621aec7704eeda6f24df485a8f590eaa119c7bc8f870cf24d349c48f9f1d564e3c80f88d319ce362c7a68f451a7633f467d8cbd205a495c7768f591f3e1d542338f791f0e3cec7c78baf023a19e46a08f591dd642dc8c9919b1a76421c65e901f1d564d7457e8fa6a10f35746fc8c3f210d3bb695f838d212e088c75f916d0ace418c8508a871dda4d7457e8fa69ddb3df47ac8f9f1d561d542338f791f0e19e480f8ce71a821a1457e8fa71dda3e8a79dceeb18f63cec7cf538d906623f49c65391942245549a1868d1ff94e3e7b88baea71b03ec831937727054e2e1518afd1f4d40b69be90b51eb21d542338f791f0e19e49a693891f1e3bac85b8baf26f2398c8168cbd271620cc176922d0d9635749768d8b1f3e4afc69d8d411e76407c7a691931e8a339c469919b25923b3c009856b1e0d4e2e9be90b51eb21d542338f791f0e19e49a69379245a3e7c80f8f4d24ae35047ac93891d5619e480f88d319ce32f4342856b1e0e2e4c0098ecf15fa3e9c3558f1703a64e2a964cce71daa421c61b8fa71c863b5a843d08725923f1a9c5c031245d4e263aa84671ef248b47cf8cc719924e1e9288d96a32f3c1c910c0131d7e3b3c78b81d3244141267f781d320914c2e7408b5d261623948ca502d9ee22eba7d1c0131d9e1f8c7d1894903a63c5a9becfe924754e064698ce7197a386415186ab055a163c7a5910b0fc628e478350879c062f4c6e88ba5210d4b267018bd31ba22e946c186fb079a452c899871d0c0a4b22843cc670c123f1689991c8a6d70f343048fc6a23b31843538ffca70b234c783538391a642529bcd37927064de45f28be10eaa119c7bc8d1b1f0e19e49a6901f1eee4e1433c901f269a3d345f28f7711f2495a9c1d09f216a30747ac538586ea41647218fa69e7f3cfc2974d9b8296366a9bcd379216a3d6460e875508ce3de49168ba526f242d47ac875508ce3de47c38679269a3ddc5d78bd31ba23e3c7cf8cc7199233ec67e8cff1a0235047558d8b24a2407c6cb8f4d1e8a4e141ba8745176e2ed47d38e4327063dc45d753838d56338c8e08fab0fd6100c78f89dd0146198c76384d320164e0c73086791f3e407c7a68cc9269a331c9288d971dd63cec6a08d3b19fe33f47c787550f2a203c5a5806f240244748bf936b1a763bac79d8d4119fe33f467d875503864dfc95f88b71f894dae6ae8e03255630f48a78c670c0a2b149b58fc51bbe37ec8435383a70635047ac8eeb1e7642dc8c9919b1992331c9288d971a7633f467d85ad0eaa119c0e1937f257e22dc2a6938126563a045a1874b232a4df428c911d206240b47059196a70735749558c3d270238949c19026a70b19e480f8f4d269a2e947bb88f924ad4e0e0a582c521394e062d19027188238929bfca1320c323f454090629f8b454c056854d1f8a4df48ca8b2d20c14df62818a6520054dee47e9062a01742d48058ee2a6f33fa491d530b89a63b847b59221806243229baca591e5d3eae7eb8d67195600c48b34fc5a2a602b45a5911d1d021d2c8188fd5205a3f12983cce30d56470478f84d308061fac2d1927700664caa9b5ce030f2a203c5a5914b26d6360c7884c1599c646ca899c175071648046144dbf8fd634349254cd38a1a470a91ccfe92681) (ReplayFast.packedGroup 6 0x3fbc9799045169a32f46a98d0119f6492473784150ad63b02972cd9722c2494406e922f1e9a407c33c8f871ae641149248e6f171e4b92711c6b708ca3e026acc9e318ba30d46a9898d1a7e34ec6ac8d7b25a94c6e851918ea6173a7435b8ea09d831a1467388d31d823cca6d4cb891b5130a67da8d191fe1333667e8cfb071a418a9c1c19f20a545063558f16a16f340467d8cbd11e94b2e6a98b1f1a7e34ec6fb9356a32b3dfc6a98b1f1d5634fc69d8fa71ebe49e492b8df926ad437e86f8f492326336c8c880fb232a1a141b083232595437e2b591931e921a3c66d8d531a8234fc69d8cff19f6332466390df0d0a464c7a4868f19b6350469f8d3b216e39bc5578f3519ce234c935919106c22d5c95d8ee109a60e0407691411d7e451c75c916b27063c1c6668c2919fe33ec7278fc71c4e38547f890752132220c8244c29a4924bca86fd1071c2642ec1c085e713ba3d8c7378aaf1e6a343c93592bb21be4bcc7278fc71c4e41d46918e571dc14d0e6269044a1bf49246a9522fa5ea3ab26a9ceeb252e350469f8d3b2082354c7f750499a3e1a4a924cc5d1c12492295dcd3f1a763a2435d92f31c1231748fa50b7a326336c7a492cb06c24642994c9cd2651465667f8cfb1992331c70989dd06463d8a965ccff19f64b2c7b14e2f9c821e1c8174f3f9c9a20048d492bf8fd23fc2942cce525093dde81a8f76975b36cc7c6868ea4332f849765231a31e34247fa509fa13e3fa491d4f4f9d523bfc6cb92511fd24d0294dcc4d2536402c8c94f419dd6336c8c98d071e814a5e775929723263d3c66d4d7da036494a7accb7120373dfc80d4eeb9dd63d6485a8d7d243248c28d6cbab174e2d345d691aca4fb40d47bb927d206a23e47bb527d8fee493a75acea91dfe3ad28dad18b08394ad62169372a6f3469c2f352a9a2d603b26d7c3610b064dcc0e98daea4d73134935503997ca488e9119216a26b3bbc7c38d5ca10f41745128ee0a01736248c7938d9a063fd28f3cc31222e416c73591e71e194dee67e8cfb26f5496e19882a724b54c3e633930ea627439c1248faca04716b46578efb1a6e408a76acefb1c163a7465784c9269d383e707934ea60f39149795357987e360c9ab91c89da326b476851e79c6e479c2019332a4f737bc93d4e7b9f8639ea7cfcdfb1b0647240168f109fb723f47308b331fb54ac66748e3f25622ccc7c7cfd7127a35fa8c9c75508ce3de48c98d3f1f1e3e7c7c38679203e3d3493f520f9bde483a8f0cce523c136467778d909df33be48894fcfa6de38d47e74f8f9eb242d484f8fe924754a8670c87eb1e3e442c2698d2b25423c6a953ce51234d2ebe73591c2a7171eec7f8519b9b5a41ca9c4ce0923ed3be677c919ea47332cc9954c1d9a6234d48415193a32630747ac90b51d523bfc6a8923924a14d3663290e6a6fb30c482d507f99da41fa8c9d193174a4df43aa84671ef23e1c33c934d2712466c7bb883327162ebc9538f8f1fd24c1c755901f11a632f46738ed52126088c76180131b1a36dc5c98eb90fc63b1c75f93131f4e3d3479b8d411a76340467f8cfd19f642d44c6856b271a4dac8058e8d1962421c8138c911aba30dc6fb913523da40e49798c61139a049c9545135963e4c248e1913526f13b563aa84671ef23e1c9be8f8f232619e49a68ba523363ddc1768d5d1cc64e249c58baf254e3fa49838eab203e234c6738f371a0233fc67e8cfb197a20cc58f856b1e0e1f8c5c980131d8e3ae47678e8d26d6402c76a930926f244d48e18c371f4e1aac80b5135a26a3d2c735823f1e1a1dd41e092b5236a2b2a983c75508ce3de49168f9ea3372ebc953875508ce3de47c3867926fa3e3c7f4919323364d349c493070d5628cc6718edd08063b1c6808cfd1c8642d45e9881b20b24de49b59027027214ec93e875508ce3de47c3867926fa4d349c49193175e4a9c7c78fe9257e466c9838e4319f628cc67f8f3f20b24de480f86ab19c63b747eb893d1d9e2e2c78f8b010ace134c3f58f4d1a8234ec67e8405255622dc6ae8e2f26fe40bc81c8e9325864cac6588e8116864bcc8ca8e0b1bea42da93ecc411e5d4b0e519848d02fa4b0a9b5c14b058a168c84e53078eaa119c7bc922d1f3d466e755901f06ea3e9a95fd2bf2336338c7218679269a4e2451986ab23661fac75c8d4119fe33ec73190b517a6206c3aa8467260e402c813930926f2310471252bf8eaa119c7bc922d1f3d466e33c8eab203e0dd47d351938eaa119c7bc8f8726fa464c65e8679269a4e248cd8ceb054648b47cf8d4111a61aac8cbc56b232d466e33c8eab203e3d347d38afd24ad464e5d28679269a3ddc80f8f4d11f2495a85bc8671fa5356e9798dfb2392360c6ad50e196ce29bc88753799b163d5c7a24f3fa16a3b8c79f900a9e774a7c7978f451f96362a9c5cf71175d4ca66308c3526513f1e3288e4f20dd4df67ac90b5213e3fa491d52a7a54e1d542338f791f0e19e49be8fc727163cec7ac90b5213d4e2e9c59379197a43849be8be11a363cdc5f38d7d216e1d542338f791f0e19e46e48baf17a6427c80f8eef216a3d6467393131f3e3e9c67d8cfd1a7635048c9919b257e339c5f38f591f3e33f467d938d19ce20cc65e88d32126088c7618c9117ce3d648438f9ea57f357495f901f1e9a2f8468d8aff23da4dac93e9096a57f))) (q (ReplayFast.packedGroup 6 0x34fc69d92cb2716369c85b91d11d7a31840e18f7b26364d6c509918ea25f21b49775397a5e64e5c5a68d511c26458492889dd01ba48bc7a6901f0cf23e1c8228e0906c644bc6a98cff19f645147378b8f1f8d44be75e912f252e35047f78e7902fa3562897cf331cde3d248c9912f20894e5e7a491931aa64e3c8225395857a46ea86fce0906c610548fa512f9c120d8c8974fc79ec635ca972cf492326336c97286bb23214b969728f4923263f1c82250478b46411a972cec120364b9457e92ee9f8f3d248c98cdb23223b0467f8cfb1f8e3d2485b91929f8f4b949178f4d203e19e47c3912f1c2235cc70a8fc713ba32cc5d38d7d1992331c72b83751dee365c1b0832320b9321661791d0a25f354c62e91f4a6f34de47f84e29a52e3d246a0919326863fbc6a9898d0d1e34fc69d8e791c52464c66d8f491a064642714cf3518ba3dec9ad8a13231d4b2e94b901b1d2648bc7a68c391a823d249a18fef0d1e42dc969918f0f0e49e492f92caa5a74a5c6a08fef1aa626345fa8d3f1a7640fc3d392d31d794e2e6648cc7220e179c85d8d411dda343c726938a9ddb235c35d8fa8a5934a5c80d8d3f1a7635047a4919326863fbc96492f31d823bb49728e29225e42ba776d2971efe34fc69d8d411e92464c9a18fef25924bcc7608cc9198e3d7c91791ad1dfa3ddc6a8874b1dd94b966648cc7235a3bf47bb83751aa144be57e874b25dd42be6be8cc9198e2d348578d509c53406c6648cc710da0dd46a8874b25de4942964d2971efe406c7408ec11a823d248c993431fde354c202868f1afa332466392c91efe3a048c98d5306263d243478e29203e19e47c3912f1bfe38047af925711fa463c972931113fe35ca897cf7f1e923a04714901f0cf2464c89792971e923a046a0919326863fbc6429044a25f3d7c89790df1c12411286fd2971d8248bc7bb8f491f0e3de47408d4123264d0c7f78d53080a0c4c3478d3f1a763e8c8c7931125f6437c6b98e9d1fa63a8439f88f91f2e06bc92b52c9969a354492890af245e3d347af901f1bfe19e47c3886d25de23f44ff918f1ae6382c9c992c920f14e4e69f8d3b14d22d8496a52c986c64112897cec1245e3ddc8c98f490d1e4b948c788fd11f2495a972cebd245e3b047bb87a71f323cee6198bcb1aa6206c79d4fa39d8248bc7bb88fd1ddb23e492b4e29a52e35047a4919326863fbc7558fa7208a32166ff8d53080a34fc69d8e0906c641e474f8c8d1d423a746428bb723e93b0694b8cc91d823d3491791ad198e3bf46a88d411e92464c9a18fef1aa626343478eab1a7e34ec7148eed1f4e30ec7d18c5d271e4bcc972918f26b63dec353912f1d793e8e7a4904523254e3e5db9248a5cb154c9724eed99923b047a6922f235a331c77e8d97054633ac6a08cbd11a61aac8cb5381986a354c4c68f491ef631748224e29a52e33247608f4d245e46b46638efd1b2e35047a4919326863fbc7558d3f1a763dd497988d3216e3b947d350b78a6a41128cac6a71a7634fc9ad8d53154a3c8478e8aff24e93dd64f190449a2f079c817502d8aa64bca760cf492326411494b8f49203e19e47c3856b1d8235cc65e8d4123264d0c9728e811fde336c6a9898d06261a3c69f8d3b1a0233f462e8e11232240b46648cc71a2d40b692491f525764bcc29a8553231e40b45a686851b9a46dc8188ebd11f6339c4698c351d3a3c1c75087e31d923b1c391936b1aad40b67bf8cc9198e441c6cb87eb24a240b49174ec19e92464c972868f1d824a5c7ba8d411e92464c9a192e51d023fbc6a98405131a1a3c69f8d3b1a0233ec6648cc726b6465432892e4a32b4bcc8ca916101ba42dc7998d2b0d4e4bec79a8e9d13c638a47504ec188be463a985c7b52615465665e8d531a0233ec5a691952492105476051959e9241148c94f75831a4b926b3d01b0c423a046a98aa51a7e34ec86f92fb1d3a3a844578f251e064cbc2a692ef13fe35ca8dbc4151b9a15347089030a5cb3a34972535d9c8646ba988cdcd001e4c4286fcd531a7e34ec53492fb25a94c4670589b726214b967a4919325ca411268bc21f1a2e2d348b080dca5cb3dfc7a4919319b6464462e92e521be354c6648cc70ad61aec9ae92971e92464c66d91910ad64b9435d91b70cc635049a18c5d21be3fbc6a98eab1e6e33f467d8b4d0d0a0d8477084d31e3e359c7ba8ccd2032398c3659195259614d489a8d73043e491a7bad2e51e92464c66d91910d761a142b583611dc2134c78f8d6712063b1c75f91b70cc64c6c1bd87e9197a437c3478d3f1a76463c7ba856b1e92464c66d919118ba354c4c681811d563cdc6808cfd0a4a235c68f8e77270232f45528f791ae6355c7cb872314ca268c7928e6319ce33e29c0cf870cf2407c7868fa7187614d48e893811ef53dd67d48f7519da234c783535da20e365c8b087eb24a203749178f4d203e19e47c38d731c22345c8fa8535205b3d7c6758e451a2b1dec8d74d179a0233ec7378b8f1e654e063538ebc9acf39146b3531ba52e35047a493431fde1a3c69f8d3b19fa33ec749935b263546de6648cc71966384c34283611dc144be62e8c35131a060429a8f8105a20d6c7d68bb326094d6669f8d3b26b14b9694b8d3f1a7635047a4919326863fbc97990df1aa6340467d8cc9198e4b9494b8d3f1a7635047a491932686) (q (ReplayFast.packedGroup 6 0x3a247ba92f3256a3d347558ce3252e3d248c98cdb26861a3c8c78d3b1a7e35047f7935b25a6354c4c6911d23223a2c5e78f7525e63a24755925f0f4e3de4552881b17ea340467e8cc9198e395c8d787eb08063f5c78f91071d8e24f4006837b169a0d844a48ba5174e23e482c913d0a4a3e5c6cd901b09a6464c7a4868f231e3aac6a08d3f1a76398c2c388b724f246649b68d8f258632c26cdcf2f1cb2366c6ab8e25134601b45f98fe10e8e31f295acce3256a3aac6718e892326336c7a48cc9198e2f2c5a6910723221fac94152b5a56a398c9678587146e20dc45b91ad1dfa49e48cc8d971b1e32ac5198fab0e9644e478f893d1eca28942699288a56b3aac6718ebd2326354c4c6881b1e921a3c6808cfb1e5e16dc4758e571ffa355c8d78c5d0b461fac79a8ecb0de63cca92fcd53163e37ac71e92790b0e47226d5cc411d56331c6648dab22c2497c2c18ecf256a42747a68cfd19f6284c78e931921453c7694b8eab19c635047a4919326863fbc6a98b1f1a7e34ec9b085531ab649e26d5d2971a823d248c99343256a3fbc6a9868f1a7e34ec6808cfd19f603741408dab252e3d241408d4123264d0c95a8fef1a7e34ec67e8cfb0386284c851855325e63dd494b8d411e92464c9a18fef1a7e34ec67e8cfb1e3a4c2c97985531c52428a6d5ca1321463ccc2a98e6f0de64bcc9248f34a61734fc69d930aa5cb1fac8d752b5a52e497c84e8f4d1a823d248c993431fde354c58f8d3f1a764ad459f893725ca49e295ad2971a823d248c9934318823a4c7558fef19b634fc69d8cc9198e4ad494b8d411e92464c9a18c411d26497c84e8f4d1d563fbc6a98b1f1a7e34ec6d58e891eea4bcc722878724f2380c9ab905b238e376c6d381331d423a7462f932a9b574a5c6a08f4923264d0c6208e9324be42747a68f871ef23aac7608fef1aa6263458f868f1a7e34ec78e8e79016e355c6718dab027a0034331837b208e3a4c6a984051a7e34ec7488f7d2596110491c5047a5e6154c8978787210249e459991c7208e073479a8c5d1f014ad675e81c31426338c78e8e891eea4bcc8c88e450aa64a0c3f58f1f220e134c7b5532b9d56354c6648cc719c6051494a90e70fd62f2c5a69106a4bf406c94b909d1e9a3aac6a08f4923264d0c7f78d3f1a7633246638e6324be398c94b8a131e9235048c993431fde354c69f8d3b19fa33ec72b8bb71f46418c2a9932b25e5497e5a68d51220e49443f587dd24be49e46748e3d1c5e3d549b692f31d2631047ba8f1d03864ad475e4f1d9aa626347bd938118c23af27d1d2971a823d248c993431fde354c69f8d3b2632154c979932ba492411298cccc71992198c7098cb310263aac6a08f151ed6443a91cce810b264dbc6b18f9710ce369a6d5cd0119fa33246638dab26d6384a897ceab1a8233f467d8cc9198e39142a99063225e198a9cbd2971d5635047a4919326863fbc6648cc71d264d649a592790cc638f4897cfab1c254276664922f235a331c77e8d971f0e3aac6a08d0119fa33ec84e91931e921a3c8978a13245e4e5c92b8e63199246b46638efd1b2e3aac6a088fd26f6198c91c8812a13b427473c81c3016e355c2c18ce30d564dac0df884b05923c7c7659318a13b4a5c6208cc9245e46b46638efd1aa22f2c6cb8f491f0e3aac6a0919326863fbc6a98aa510361a3c69f8d3b1a0233f479d8f2f1d7a39647e58d8b1e8a14ec6ab814b0b46427442582c91b1a4cac7408fa31e3a463a897cf99231d4e5e300870524e93aae7bf92971d8235047a4919326863fbc6a9881b0d1e3aac69f8d3b1992331c9cb8fa71ebe407c9178679235a3bf47bb8f871aa22f2c89792f318824b2473c88f924ae391c82c8d8b1e8a168c5098d57231e14ec45b8f2e9dbf3b7c71752c99efe4a5c6a08f4923264d0c69f8d3b1fde44bc9798cc9272e3d7c91791ad198e3bf46a88eab1f4e407c33c8f871d823ddc9648cdb1aa62edc822919125764a5c68f92971e92332491791ad198e3bf46a888f924ae391c82c8d8b1e8a2edc72b8c411796365c6a093431fde336c6a9881b0d1e340467e8e311c9a3cd48c883612716134c4818f671d8e3fb48338e63195a42746ab80b725b9347e7a48cc9245e46b46638efd1aa223e492b8e4720b2362c7a28bb718822f2c6cb8d4126863fbc66d8d5310361a3c6808cfd19f641148c88361271603b44818cb322d63b1c33190751a3e39dc6ab80b70a763cbc73188b720c6463a897cf49232644bc822533d98be4cf2965cd53163e34fc69d8cfd19f64064965512f9efe4a5c76093971ebe48bc7bb8d411e92464c9a18fef0d1e44bc509918f1eea31049c992d2a25f4a5c7bf8f492326336c8c88cc9272e3d7c91791ad198e3bf46a88eab1f4e407c33c8f871d823ddc9648d4126863fbc67f8cfb225e03746c68fdd271639bc10f8fc6a25f3dfc66493971ebe48bc8d68cc71dfa35446a9912f24914e2e664922f235a331c77e8d9706c235446a992bb11f23b840cd9256a597418c93c8e6325cb30f46ad512f9a0233ec73784151e654e5e94b92c91a823d248c993431fde34fc69d8d0119f633246639397259244bc5db92e4a25f406c9648ec11992331c6a890af24a244bc94b8e47198e33246a89251245e3d347a48b4d220e204c76090af187235048c993431fde354c4c681810d1e) (ReplayFast.packedGroup 6 0x406c6648faf1e9235d4803925b253a0e3465e8ceb1cc636543bd8d98a4e70dec7be4ca1a03633247d78f491aea401c92d929d071a32f46758e632696198c6ca877b1b31331e6638cc91e92328494e92f91e9a0b2c6d39273252e33247d78cbd19d63d2481b875508ce35049208fef200e398c6a984051fce42d469f8d3b1d1213a46cc8d950cc633349a58e81150e3a4c9798df520f2117c7058ee2a4e73ebc65e8e5719923ebc67590071cc649ca650d01b1992331c7d78ceb200e398c6ba8ca11a7e34ec67e8e87265e496c97792f71c8624bc65e82cb1b321f8c0098223225a3ec46db8ecf1d8645b48d78c911f3a1d9c334905f1ec9331e664856b1f5d33266648cc71d5635f433c901f1e9a48bc8d68efd1b2e1aac94b8d7d0cf2407c7a68f49199248bc8d68cc71dfa35447558d4123264d0c7f78d3b1d823ddc79c90611aba4aac69f8d53163e30f46ad8e4520b2362c7a28bcb10363cec7d58f2f18164d648e34f3ba52e35f433c901f1e9a3d24664922f235a331c77e8d511d5635048c993431fde34ec7608f771e7241846ae92ab1a7e354c58f8c3d1ab6391482c8d8b1e8a23e492b8d970d1e33f467d8ebd19c63cec96d91c11cf23a4c96b8fd7231e198c89c4fab9afa19e480f8f4d1d8248bc0e18f76a2730df48514d01950238ba830cec11afa19e480f8f4d245e3ddc66491ad198e3bf46a89061252e340489c8f491a823aac71e8ce9199235f433c901f1e9a48bc8d68cc71dfa365c7d586630b063b047bb919326863fbc66d868f1a7e34ec67e8cfb26fe463c7cc8c4126b64b4c8ca8e891d0232ac8c88f1f06c2134c82e506191f2495a680cf49199235f433c901f1e9a48bc8d68cc71dfa3b047bb8d5123261a3c75e8d011cf23cec7cc8a13231d34067558ce9199235f433c901f1e9a48bc8d68cc71dfa365c9b087eb1d9644e46808cfb1e6544e67558e3d199235f433c901f1e9a48bc8d68cc71dfa365c2c18ec11eee354447c9257144a44e494b8f491afa19e480f8f4d1d8248bc7bb8cc9235a331c77e8d511cde23e492b8d411d5638f46748d971f56198c8c993431fde1a3c67e8cfb20c2463c7cc86f326c23cd43f58f1f221e134c9c58e81232935f67558e191d82464c66d8f491afa34ec6648cc7213a3ddc857922f174e3d3477b8d97270233fc98891411e3e3b3c2699045232231441b0894919be337493c8cf119d238f4966927126d6289459b83231ed643146b081cb0512432a9b5d2971e923e1c6808cc91afa331c760909d215e2e9c77b8d9719fa3aac9c091412326336c8c88f77245e3d3466e927908063b1c6748cff26224dac6ab927112920d8478f84d31fae003409e8e571a824d0c7f7868f1a7e34ec6d7905d140a463c7c48d6726da245c9795271a52e3aac760909d1eee48bc7a68cdd24f233a471e91411d9e33fc98892cd19e23d246648d7d198e42bc5d38ef71b2e464c66d919106c23c7c26984031d8e1fac75c91031fae395c9c08f871c3235049a18fef0d1e34fc69d8d0119fa0af49b58dd51aae44348d592710646463c82e8d670ca24bca66ed01b252e3d246648d7d198e3b0484e90af174e3bdc6cb919319b646441b0904522823c7c2698f7719fe4c449778bb71cae4e047c38eab1a824d0c7f78d5306261a3c69f8d3b19ba28941918f6b1ae63a048db9249205a463a66ed297203637e46a08f4926863fbc6a98b1f0d1e34fc69d905d1e3628148c7932f26ad337e66f8cdd19aa333c7a48cc91afa331c760909d215e2e9c77b8d972326336c8c883612282395c9c08eab1a821dfc51c92a0a72f1bcc8d351419d82427467f8e57199235f466390af174e3bdc6cb8eab19c6450267fcf491d56464c66d81d323214c4684e8eab1d8242bc7218e57199235f46638ba71dee365c98892971e9234fc69d8d4123264d0c7f78cff25e61d2c84e8ec1215e3c7c2698cc91afa331c5d38ef71b2e336c9cb8f4906c24642988c6ab236133fe84e8ec1215e3d248c993811aa60c4c7c38cff1ae63c7c2698cc91afa331c5d38ef71b2e336c3479311231e23f49cb836123214e5e72b938120ba12347704cff8fd63ae467f8cfb13fe0c8c7b151a99caa46a295fcfd7257d4e0694b8cc91afa331c760909d215e2e9c77b8d971d561aac6718f491d7a3ddc9178f4d1f0e35048c993431fde354c4c6868f1a7e34ec6808cfd186a4e0494b8e8d1d5633246be8cc71d8242748578ba71dee365c2c18ce31e923ddc9178f4d1f0e35048c993431fde1a3c69f8d3b1a0233ec73193972036398c7558cc91afa331c76090af174e3bdc6cb858319c63ddc9178f4d1a8234fc69d8e8724b64cbc93c92ef1c7a4d847d58f1f127a00341bd84d326da3e744de874b19623d945129288a72f463c5099397225e4bcc7ba90630cc63e8c8b191f8a0c7406c6a9840519fa33ec9bd906325de117c7db8d72a7034e0494b8eab1a823d248c993431fde354c58f8d3f1a7637ac71e935724f14e0699987eb08063c7c76384d326d6355c4039381252e3b2c7558d411e92464c9a18fef1aa61a3c69f8d3b1a0233ec5098f331cde1bcc79a910f249240b47b55381a31e4d6c39193811ffa3dd46168c5d25e63cd472686f326a1427694b901b1e923e1c7558d4123264d0c7f7868f1a7e34ec6648cc7213a3d346d5918f18824d6c3d392d324be)))) (q (q (ReplayFast.packedGroup 6 0x48fc04c8fbd184548fe6ba8edf1b3a383c91f4c2398463cfe6ef90fc9bcb338c7d34e0fa326364485a81811aca4be490a8a111e223af46338f291a7e47cc7af8fff23be494c233915502f6380c61f8fbd209e383c6f28dd31dc64b1479a918f16ce0ce479f523f9aea3e9c92c4d9d9c8e39148898fa7233d36467d78edf1aea3aa477f8fe926823be46c8925119c6365c3558d9d22121faa76fd22303023594794890d1bf24be495e8f5ea4473ebc0c08d3f1aca485492984671ef246144d68ac121aa488c8d652c598ce06046b292f91ebe4554962874721f935d60c08d6525f23d7c794890d1bee4af40c08d6525f23d7c6ba81811aca4be476f8bfb22aa43bc7af85ad230a34dc74e8c631c1a3ef487c4d759ffe06046b292f922aa43bc6fb8c371ebe3ca404b890d1f7a317429a91c519323e0276fcedf030234fc6b292f9242a46b46fb8c371ebe3ca44868a11225230047de91c49dbf3ebc75681811aca485492984671ef23e1c33c901f1e9a49945f08f449a7735946818f8c9a7f3ebc6b2921524a6119c7bc903920693d2690b91aca5f3464c6269291a3be4a447c64f5f9ebe3fba5d8cd371a723ffc7f74f5f9a123e3297ec09525c52eb663a92fb1aca494a6d9cc451896162a848ccc922bf31d463c92d4987340d48d68c3906c637fc6cf837521614e163429384a32344047658e7511e941de4ee831d20ed49ae6238c451e05401e8038d091d1a49ac6268f6f2452494a905c8711b9640c2990c32326413a368c98d091a063cd48028ea323bd33be5f38bed19dd35567bb925106ea09946aa4e9b9f5e407c7a692f5235a40d47bb837504ca3a6a810cb5706c245a2611cc231836408280ace6d1d1a40527e7cce5057a3f3a907cc31241d4da67218ceb26d142c666890b0a41331bc9044bdd97ba482a901cbdd240537566618dd49ceb32ec73a4dc198da31246e04f8da00e3e348c851df9f1a1a3a7c8cadf1f2136ee6758dba9a4b39846924f279cce3c9a930cd2d24c1404e6759012a48b339c922532d99d64cb2712cbcf1c4947a667691e899f332f467c531f99d64c7a9b1c72326c5379e1768de69d9330d47644fe3819e3f8a68bcced1a2d41fe1d3907ea6c3338c9b04f0b98ce3c2a991c9bb264548d62189234a5b3122c96c528399c64a0a921cc5f24853b5e6758ed6a4f730c493d4e0f8992383a9b6cce926d94dce6749372a6df33949b7521f99d2487a927d035249d44de6989137227e392c8ef52f5a5ea3ab2956ccc119863b629c6d335271a4012682d1931a0a34249565281a66a1a3c9408ea51f1936362d692151ff53ade65292ed203e3e9a652cbe1203e3e9c68d4ca7996e3d94660913aa00f336c8c9cfaf232533d66fd81d11de54a566718e3725293ebe7d78cbd19ea338c8038e630ef633e43f18ca7194a44ea683cdfb238933ce599935ca69b374c9a64cf599ea3eba685c1c31ef533d62b58cf499df466477a4bc997922f148734cf599ea395c67750df98ca437a677d0071cc633bc6538ca51b2a42fa67acce71cae401c7318cf51a1633cc6838cbd19f23adc0098d8d22be3c6c2ac9090999333246268db325024bf45d652e9999236cc5d6904325d23592929ccc9175936fe6648dbea4973324925501ba036494a7a3ccc917da0cc47a352efa0364bba94bccc90eaa3d1c946918ea00b33248025215a42a4a5a665ccc9199542fe66490bea277332489d5199a03646627bfcf7f1ebd430666490c0a19b332486650d199924342867ccc9219d44fe664913ea223332488850c39992430a7accf59176144266649108a66b33246d9519d9eb246727f7cfef252d33ee6398c7719453bae5ec8bdd21d933266648faf1dd632f467390071cc633ec2b5933505ce3afc72b8d989dd73bac7bf8cc9200e398c97c8f491f5e33d46858cf31a0e34fc69d8edf1cf235d47448e8d0d4e48fc94e8f5f0ef63c6c67592c701da32cc7228e3d22da198c7be934a9aeb3dfc80d8cc91aea40dc9778faf25f249747af8ceb1dbe39e48038e631e921a9c94e8cbd267d40de94b8f7f203633247d792f924ba3d7c6758edf1cf23d2481b875508ce35049208fef200e398c6ba8d53080a3f9c85a8d3f1a7633f467d932f253a3b4497b8e3d0ef64b1c4de92f326163edc8144ed1a03633248038ed11ae9497680d925d19923c046ba8d530302413476f8e791e9233248038e631f5e1a9c94e83a726f63fcc7dd504da5de30ec826525da036332492e8d749b6b2e3c6da4edfa52e3dfc7758cc91a16341c7a48edf1ee64be46638f5f1e9a35049208fef206e354c4c68bf51876318491f90a71ef53b7e94b8f7f1dd6332497c8cc71ebe35047a492411fde401c7318faf1a16341c6a9898d1a7e34ec67e8cfb1dbe4a5c7bf8eeb19924be46638f5f186e35047a492411fde342c6838d53131a318491f93591ef53b7e97b8ced1876318491f838d1ef63a4c98590a11dbe4bca663d2971a823d2466492411fde3ebc6858d53131a34fc69d8ceb198e31847a0901b1992331c7d78ceb1c32401c7318d75265e496c97792f7202e390c4978cf1197a1fac7eb931f1eb6003451c8ca11d653d0694e838d1e8233247d790071cc632f495c4f41a5ee4d6461f8f7b1d1246447a0877b258e278c9834ca194c6442a663ce8d198e332469f8d3b1c8a38f497b8ca124e6) (q (ReplayFast.packedGroup 6 0x407c7a691a1216634fc4fa8baaa4072edc858501598ba4052603cc631c1a37dc6b292f91ebe3ef429a8c06a1f33b7c67190f914ba395c78b50f99aca3e3279fcfaf174e119c7bc8f870cf2407c7a6850d1f3f122c6c54edf9aca4c760e98f8c9b0b2d2c3ca8ebd1862380c6b292f9242a47248e3931d1b094cde7d78ba708ce3de47c38679203e3d348d090b31a7e19243a290b0a30b359497c8fbd1ebd3da67d78ba708ce3de47c38679203e3d3463c538786624b6a98bd1ff102d3bfe7048d3a9d533ebc7548eff262e4e1a811cf7b18ba34ea6ced27b1e1940ae1b18d04a71b488c9c65291a522464a911d19318ea4a427c5cd3b1eba460c8754d3ba326359469d91df1e6931ee7d78c7b189a407c9c68f8aa47f3d646c78ef513ea2bf481a90b09cbb27d45d5cafd21612e9e6b2921524a543767d38ca525d9434e36588fd074e03ec6768de7192232d43ee8b8b221236dc6608f64a49b4684889924d1b1d3d4e5f18be91b153e2e7c586789d47079c92c8f3718fe49e47a6927f26ee3de47fd84669fdf1f3c97c8feea6ef3ebc89a5245a0ca4ddc922523da47a464a802cc751bc64012957d2af232531e697a8f7698eb1f3c63a8c791d4634e469e92d49bc71f3c7fa93351d4634e469e90909eaf3d5c97a4d8d9f5e3fa49a08eb4990331dc640914f9aca41047af4c71a38e3ebc64c851d18e23af4701914f163e0e2c2b28d3f1b1a46242338c611ffa3de411689b11f0e44cc33c8de3203e3d4c7a69274a29f326430d851d1c06303c6c18ddb229e434c5f290dca1a73ebc4c68c791d7a434c75e8c2713623ff2869cc611f02439c5e48e89240a434c5d38bab1cba2d34038927521763d347bf8e2b252a369a8a7cfaf1bb631c463c8ebd1a7e36342338c611ef23e1c33c901f1e9a43747a48bf321aa434c346920d1ffa26c48a752bd974e2e9463c8331054e434a6bacfaf0fd6100c8858f1919724ab48834d8b9e8a362a95fcebd11762e147f050db9f4e4bb286ecebd18c237745ea90dd24021c1c95f90daa1bb3af45ea8c611bba376c8a7915921ba1a3495fc22d1ff943ae8f990ea9e23380c0c0817b1e52359448692f91ebe34fc78892bf1d7a47cc6ba8c3f1f7a318495e91c71bb614748278bd5247d35d66ba8e891e52060469f92bf23e63af46b292f91ebe025c8aa817b1c0630fc7de8c611ef626c49114d75a57e3af46ba8bd51e52060469f92bf23e63af46b292f922aa05ec7018c3f18c2488e8778dd3209d35d68c98faf030216b46b292f91ebe35d490a925308ce3de47c38679203e3c4464090412446477c815918f1b3a3bec6fd90231e52243491f8c01187e4712815c331054e48fa6cecd9d1c9634b4158850722461fac4a385e71f2a3fc41be89392226467c7d39283252a40aa95fc1811aca4be47af8fbd23263ebc0c085ad1aca4be47af8f111e52243467a8efb026630c490a925308ce3de47c386791aea477c04b8ef3238e37ac6fc92bf1f5e464c6188f1102663ca448691c71de637e46f581811aca4be47af8c81208216b467a8efb1c96485492984671ef23e1c33c901f1aea477c04b915517c20cc4601850d231e0ac42328f691d1e46147448f8118ba43ba95fd23f257e3a242328f8118ba3cd45b38ca4a57f3ebc8c981811aca4be47af8f11190241048ef923f054e463c158848b1c96485492984671ef23e1c33c901f1e9a35d465292f524ae3ddc1be92bf26d146167a691a11f2a1fa47eb91851dea3adc6c8d3691eed46167a691a11b1d3c460c08d6525f248545088f11230a322c6438d9118623d7c794890d02f6380c99b8faf23263644794890d0302359497c921514223c448c28c8724f635d476f925308ce3de47c38679203e3e7c7af8fff1e9a46848ef8be1138e4b6c76d850d231e363c7d783391f0e19e41be8f3f1f1a29bc75b5337a47e2fec5fe91c7257a376c99b4f3f9e7e3ddc976901f1e6e3e9c786936902763f5c3f48fa89e7f407c7a69264a30b364461881811aca4be490a8a111e223d7c794890d230a3cfc91f89c722423ef462f90f89e7f06046b292f9242a28447888f3f0302359497c8f5f24063ef46104f3f8302359497c8f5f1e5224348aa8fbd18be3cfc95e4c219e5224340c08d6525f248545088f111b2230c4890915518be43f2890cddf19064712901c1811aca4be45fb92151b22284478891551c061e6c1dc843d2406448470690eea2434554890817a9f3f364461881811aca4be490a8a111e223d7c794890d0b5a45540bd8e0320463bec93d8dfb1c0e3e7c90191c5180248fc5fb8bfb2243448461090fca47f3ebc0c08d65242a494c2338f791f0e19e480f8f4d1a7e28447a491289b233b7c0c08d6525f248545088f111ebe2ec42d691551d7a319c6c8923f20463bec76a8dfb1c0e4b149a78e831176383c842859723ee43ba842d1930302359490a925308ce42d477191df231e383c22f9185142a018c84283231cfe1ca482a8e8913c63cd46958e551d4e1bc40a38fc89c1f06046b292f9230a28548aa907913c643ba91fcfaf030235946ba8edf25f2485492984671ef23e1c33c901f1b3a28447888ebd18ce3d3469f8f5f22aa39b491f8ead233e3e9c7de8e0f17aa02647a48c22a47f3ebc0c08d6525f248545088f111d7a319c92984671ef23e1c33c901f1a7e3d7c8aa8e6d235a) (ReplayFast.packedGroup 6 0x144c9964c919f5e2e9c2338f791f0e19e480f8c9118c63a2471f8ce51aca4be47af85ad202a3bec599874b26ba3f5c00687e91f1a4e449428c291c964102631d2c521b932467d78c9105da3da46b28e3f25f22e9c2338f791f0e19e480f8f4d1ea63d7c2d68c631df634647d78d6519220bb47b485ad25f23d7c6318efb1c7e2e9c2338f791f0e19e480f8f4d1ea6408c7eb8ed521ba38b49418f8ca0473ebc8c98ebd19220bb47b48c331aca477c540918f0f4e4be45d885b9204646241a385ad1ebe318c77d8e4b0d2e2e9c2338f791a5a398c71f8f870cf2407c3f491eb1d063f5474d8e8121ba26f47f84d19a0821c3c942800d1fae3b5486e8e2d25063e32670c74b1fe14e466b292f91ebe1c3c34b9040a72f34ac72693969c5b35945378f8c98c7464c64882ed1ed235948ef8a81231e4be47af85ad1a76382463191931f5e359497c8ba708ce3de47c3867924b23cdc7168f0d1a763e343d58e091e1e3af464882ed1ed230cc8ef8a81231e407c7a692f51c7e339467891a1216648546408a691a5a1e9c2328f0918ba2b0c9c891ff187239bc86e8e1919c21eac0068b8b1fae35a494a8edd1a321ef483d4ce1a37635246708fd71cae3b72670c2db255a42fc65c8cbb196a3384432826298c72ec474e8b611f5e318c75e8c33174e119c7bc8f870cf2407c7a68f530f4e3dec5619119223e47fc47d9337176e4752782c7dd1e0a43e665f8cc3221938b67d791931bea3a4475e8c9105da3da46198d6523be2a048c78ea9216a4be45d384671ef23e1c33c901f1ebe4cc43d39023012e3ca48c08c8521ba34ec7c68e0914ba415483c8e8f0e522bd48008fff0a6607d476f93731c3b3c7c8654c919f5e359492c8f3719ca2e9c2338f791d7a4be47c386791ebe16b46488e3f17160fd46db8e1d196a44ec65f8cc11cae3a5a70ecb8b1b6e38fc70e8cbf1982395c74b4c91a3c24dbc64890411ffe3c34749869708ca30d477d8af51bea405469d8c5d1c123e0482a9181012d38767d7800d22ca1f746b28ce519e22e9c2338f7925f23e1c33c901f1ebe384c65c8cb71f1a3874716910b1a5a41042ce81f50d26297487c90dc9c3b3ebc6b28ba708ce3de4672800d1c2632e47c68cb722ca3e1c33c901f1c3a16740fa869314ba43747d78ba708ce3de47c3867920fe3a6a70ecfaf1aca33c4672800d1c2632e47c68cb70fba38fc97c8f5f208234b48858e1d20922e2c6db9185171645746db8f3f243a478a79fce571d2d461672b8feca1f33ebc2ce8ba708ce3de47c3867920fe3a6a824cb8b1ad200348b28ce5057a1eac8248fbe980f395c7d78ba708ce3de47548d651f0e19e497c901f180e437487c8f1f230a134c7eb813d127a3b7c75e8c311cda42d47a68f5f0b5a3cfc7d78ba708ce3de47548d651f0e19e497c901f180e437487c8f1f230a1fac6c98f371d9e004c2698fd7027a24f42018f191d9644046718ebd186239b485a8f4d1ebe16b42b58cbd19f23c1c7318cb70c0e144c059913b204e39d466191e71f5e330465f8ba708ce3de47c386791aca4be47af85ad1c864ab48338f0d1d021d2c5a189ff1bde49ec77d90011dc62434705886723023f4a8f3d257213237e48f3838b121a46248b99181100e3e447d78ba708ce3de476f90b51f0e19e46b28e450aa64ab47938ee11e1a0c8c7c68ee30a66371c80092b71b513e4677d90151f023edc6168ee3064627ca8f3ce6123cd3cfe7b48f3f1f223ebc79f8ba708ce3de47548d651f0e19e497c901f180e437487c8f1f230a134c76f90b51e9a3d4c75e8f5f0b5a414c1c5890d2312357c8b9937122963ebc5d384671ef23aa47c38679203e301c86e90f91e3e461479f8ebd20a60e2c6af90b523124dc4486918122e637e46188f4d1ea646848598d3f1cfe464c2698edf174e119c85a8ebd1aca477c1918f1b210a3e3479a89e11c12409c40391931aca477c80a90791f023a0462e8f151e6939fe77183371b8e39fa8a5cefb22963b7c5d38d651b8e3a9c740894f1dc240042998f8ca2973b8c191865120a13e4692b8e431f923b8c7c8914b204e3f44740874b1df637ec70591c9121a460480a90789fa335947e88f8ca29702dc7d78ebd11d6452c79f8ba708ce3de47c38679203e46146188f4d1ea646848598d3f184610fc3a98d871e5e2ecc8588bc1100e3e0a8a5cfaf1e7e2e9c2338f791f0e19e480f91851d7a3d34407914b25b6362c5e68d849f23464c79f8ba708ce3aa46b292f9230a42d475e91df1a7e485473c85a31426409c8c788eb18461a343a993711b0e3e443ca4c239f5e3cfc6188ba708ce3de47c38679203e3d348a991571e5e4b6c5e68d8a9f930c8c6bf89ff204a284c8284ea79f5e37e45d384671ef23e1c33c901f1e9a46848598d3f1cff40cc47c90b0a10b34ac72a91a2a02b278c69d4c079aca3af47888df718624b147d680bf1f1a3ebc8c98d6523be340c79a8ba708ce3de475e8c3125f23e1c33c901f1e9a3d4c7af85ad180e464c6b291df1a063cd46fb8ebd25f22ec429a9014980f3a747d78df71e222e9c2338f791f0e19e480f8f4d234242cc69f8535180e367c9014e0fa2b247da962c5351a753b567d78ba708ce3de47c38679203e3d348d090b31a7e0dd413290b098433ebc5d384671ef23e1c33c901f1e9a495a5d5cfaf174e119c7bc8f870cf2))) (q (ReplayFast.packedGroup 6 0x3c6c7f8900b229647b489a4fc3989a4e342338f7926d233cc7bb8ce9091644d27c1d2751f0639fc723909f216a31349c68d3b0626206c6368c690a9a40347e18a651cde40045998d851e3e468c2698e4d20ba14cc9574d85a6d233cc7bb8c2b04ae3f427c1d29b1f0639fc63b8c7318a63fbc7258e4d1d3a4abc750862306723ea43f48fd722313e0e78d8e7f19c633ca611cee31c9e38549b187eb1fae1fa48d2cff120ea456c8888e491a9237541a88c9aa6c7393c73f8e4718a64a0c9578d2b2352020c9b191a50fd21bfc8ad913e9fa32f3c45b9374a347314c3f58fd71e3e1fa42698ff120ea456c82e8d2322224abc6a391a2a14b31ec7a692f49d4f395c73f8e4724b23cdc753909f1cae39fc70c8e47216a314c626938d08ce42947718e4f1c2a338c8d787eb1fae24f43f490671fe2456c6609111217e39246a38da89d4f4a6c7538dd11cfe391c626938d08ce3de47c3867918a634ec54091351c063d746f790851e193a9e7538f1b19c64d72753ce4718a63fbc63b8c731c62392c7268fed1d3a4abc1db8ea122d63c5631183391f51421684287eb1fae3c6c3f48e4b1c9a444495783391dd9421673f92949e37314c3f58fd70fd23fc48ad82b1222139fe5378b67255d42966268d3b062631b4634800f0a9a42928a5cc531fde31dc639870f0d2e4b5289bc7871a2e2e2c1fa8d811f523fc409d88d706a244da9b8cfaf163e3e4a643cff5266943667d78b1f186237e456090d9190e47226afce3b02763e526d4ccb9196a442a6d2ce9117ce2fb46d29199066e363a8dcc59d19ca46e295bc42d23753c9e64e8c9f217d34266848f91a71a45ce6f18f8c9b4b36946e3928e975332ec65b8ba8a0874cd47fd90431d41401635d87bb200a3e328f3d01f1f5e060479b8fa7190a3c329becfaf163e4df2669cdef047e334a8e5c51d2395464e7eb800d237543de7038c0718ce3d243a38b61014243dc8c98f209e63319c7984eb19c7a4a147589282a43b02847e94e1b9c02386c69d4e0f9f52188c7c64f3f9ba6318461a8f7b1e7e109c4bb8e0ea3c7381c88f4f3f986a31841ad8f80a2bb3fa477751859f364222824cced205d456e7f88d4b20e941065d384671ef23e1c33c901f1e9a495a7a4cba708ce3de47c38679203e3d345f18f489e233c446fb92c51b3d4be66b292f91ebe0ce41589040a4131b2c63c534fa69e48248ad5337a2d6283a88cce452505323672092849937440c75c8c9a9c4730d471151fba3f61faa648cba708ce3de489a8c909d3f41e46468e9e9dff1adc77f4d999c1210548ff51939a7e485408e91929f5f3dc46035193812a44a2811cd65204548c69189192a4433ebc91051979f5e465a81ccfaf2071427e7d7909e9e9f3ebc7a7500ba016464a89acfaf226943867d790e09b473ebc6d151499f5e45226c4cd89232545867d791609e473ebc791518fa31e464a7c3cfaf1f0d43267d790c8a21f3ebc88751679f5e459a687cfaf1a1d42ee7d790ba9e6b3cd48c94e139f5e384a883cfaf220d3fa67d78fe8a6c738548d4808313ba41c2827cbd3176e413c6f08d7099233cdc92c4d879a5a47ea6bccd6525f235e47af4dd59baa4432811c6bb1f19318e4db8fd29fab160c78b52a79a5a1bcc9534eff9dfe41e2863c2b12245301e7d78c07193e32745d384671ef23e1c33c901f1e9a4bd485f8d95218e3f546038c9d193e42fc7eb86ab19c6395c78b50c7a18e3ada7eacfaf180e327464f90bf1b2a2e9c2338f791f0e19e480f8f4d25ea431c76f8eb6a18f327c72b8d5519ce234c65e9314980f3ebc5d384671ef2301c863913517573cdc92c50c79f5e35942d692f91ebe431c74e9041174e119c7bc8f870cf2407c5d590dd1c7a3f54631870715863ebc8c985ad1aca4be47af90c71d3a477c811918f174e119c7bc8ea91f0e19e480f8bab21ba38f469f91251b0e449c2188c5f1922308485a8f4d1d7a447c0718d8b24ca4d8c93e9027016635947c68a5d2659318e8c98faf0b5a359497c8f5f218e3a748ef9023231e2e9c2338f791d5241047c38679203e2eac86e843118be3af461a8d3d18c6339485a8f7b0f4e1c8c7b490271f1a1dec65e80b314ba465a7ead19319ca33c46b291df25f23d7c2d68ded1c0e383477d8f35272234ac782928497573ebc6488c21174e119c7bc8f870cf2407c7a68f531755408e7d78c9118422e9c2338f791f0e19e480f8f4d1ea6408c7ea8d6525f23d7c86390410b3a339471e8f55001a3f5c9418f8ca0472eac86e4fd59f5e2e9c2338f791f0e19e480f8fd51aca4be47af90c7208212542ce8c9119ca408c65e81e7071a46e40068d951cae36627eacedf21b9431e7d78c9118422e9c2338f791f0e19e480f8f4d1ea6431c5d590dc9c3702845348e0920f13c1670d8f04a0473ebc6108ba708ce3de47c38679203e3d347a991a1216634fc7b488f913ea42c2863cd65218e3e3471e81d32505431e7d78e3d1c322e9c2338f791a5a32446108ce519e23af47c38679203e3d343f58fd7001a4bd493e8cbd221632e42d890bf237632fc6618d45218d318e7d78ba708ce3de46b28f870cf2407c7c68c63258a437268cc3631a7539d673a89f298c73ebc7448c91184233945d384671ef23af46b292f91f0e19e480f8f4d1ebe16b471e928314ba3f5c80a800d1df64bd49c8927d2376) (q (ReplayFast.packedGroup 6 0x42a47408df317b231ec7a691a121664e342338d3b0dd631ac6368c1720023b8c6e68fc324e9305e6f990b51fd24d045da8eb4a2bb45746e28dc7169a3b8c85a8f4ea2bb31ec7a6924c9b9731349c684671b963b8c92c90b522ba3cda854cdf321522ed45a650a982d237cc5ec8c7b1e9a42146e28dc31b1642a47a7519b86a2466a611cc5306720ac48664df39be62d346e88c23189a4e342338f7918f63d3492b92591e4e305c79b8fd7226a32ac57e8fa69957390473f8ce9195537ce92c8c23210a37cc6c28dd1189a4e342338f791f0e19e469d909f182e3c6c6218f5d1bfa329482b8e7f1cae417282bd13517553c6e6c28dd1182e427c71d93772096452c78d93949be736146e88c17189a4e342338f791f0e19e463d8f4d1a761da46378c6b1e6e44d47868e41229637cc7ae8c431b16177c7a890571cae2bf47358e6521ba30546749192a10b31ec7a69256a4231bfc6c3539599ca4e5278dce3b171640f46c08f1a982f313469d8e031bf23d72825cc4d271a119c7bc8f871aba48ea82ece3b229633a482e509f9b0a427c85a8c4d271a119c69d831318da31a474086511dc62edc8254d8598f63d347a98c23213e42d48d090b3189a4e342338f791f0e19e469d86eb18d631b49268d852536305c6c58beb216207e492c8f3724223c3484289ad1806180489a92c71d0224e47d09000a58f31349c684671ef23e1c33c8c7b258e38ec73f913725394b1e4fa90dca10b31ec7a68f53234242cc60b8d8b17d642c492c8f37189a4e342338f791f0e19e4611924d24223c346c2929b210a37e46fe913521ba452c6748e7f1c76395c8d785531a2142166298c7b1e9a3d4c8d090b3182e362c5f590b124b23cdc626938d08ce3de47c38679184649349088f0d1c76361494d8d3b051640cc74089f521ba39fc842521183f2313469d876918de31ac6f992fc982f308c63d8f4d249a3d4c8d090b3189a4e342338f791f0e19e469d8b1f0ed20a2c6378c6b18862f9485892591e6e305c63d8f4d1b0a4a6c611924d2296390463d8f4d1ea646848598be52162496479b8c4d271a119c7bc8f870cf234ec3b48c6f18d627d43fb8ca524224a7473f8d17001a3f5c5ef8e65254a3c346f992c6982f4c2489a8df915823d748198c171d02472474990ab1cfe39146889294a1573c341f992fd977e415a952c2bd25494a7663d8f4d18f136166118c7b1e9a49347a991a1216631349c684671ef23e1c33c8d3b0ed231bc6358d85253a4bf4626938d08ce427c85a8c2318f63d34926929d02463b8c6c28e8724b242ac7208e45261142ae79b8be11c9e4ddc626938d08ce3de47c386791a761da46378c6b21564ddc63d8f4d1ea6308c8d08c4d271a119c7bc8f870cf2452c7f887e9000e3f5c81e91471f1248fc75b50aba61244d48558f0d1cae0c8c8d19294a5fb49d45f292fd21623af492c89f51e6e3294722916d189a34ec97e8ebd1886030458f8df927063d7425c8c1ea2db44d48528f0d1be62dcc963c3f320ad3e26674936d235e1dec7c4529d9b0a308c63d8f4d249a3d4c8d090b3189a4e342338f791f0e19e469d828b253a36146118c7b1e9a49347a991a1216631349c684671ef23e1c33c8d3b05162f9404a90b1206649646f58df91be63cdc89a90a51e194a766c58beb023a42c481992591bd637e46fe8df31e6e3e9c9bb8e57226a3c34908914b20bb46bc688cfd71e3e34426c2cc2318f63d349268f53213e46848598c4d271a119c7bc8f870cf234ec1458e81215249d45f28095216240cc4fa92591bd637e46f98ca51e6e39fc67191351e1a452c78792a4a1533a0485a8c7b1e9a46848598c4d271a34ec3758c6b18da2fac85881f90f162f04854900098471d2c6114fc397d6140c85884111f4134463f48f1a984731ec7a692f518454c2663d8c4d271a119c7bc8f371f4e4c2489a53778f761aec9574c239846391c626938d08ce3de47c3867924b23adc79b930926ee452c6888c9d193e44243ee90491aa934466118c4d271a119c7bc8f870cf23adc92c8f371a223e0c7bb504985da4122984cc11189a34ec7018df71eb93e0e6aa826506ea33426cecc4d1a761da46378c6b181630147a84d11a296391c626938d08ce3de47c3867918a60bb4676902f171640f46b48db71b0234441768d9d1cd641fa6cecdf1189a34ec3b48c6f18d63d4472f83a71ec934467868f1b1a22392c6ce8a4f219d34465c58d81229633c461492af1a223c12753c56b1bcd4296672914b19e20af48dd8b8b207a35a46c08f1b1b3a30a49578d2b1e0936767108e4d10324abc68e8fbe9e37314c7f88fa91c9604ec8674c239cfe338c6798c4d271a119c84f90b5234a3b8c7eb87e908063c643f58c2319c63af473f8e191c8e314c69d831318da31a478d87e91cfe391c6298e211c96393486692af0c4629747d48e932296353c7df8d9d1e6e496278dcf1b1fe241d48ad900b222239246a38da9214a235c1a892af20023a9c8d350a59baa32fc85f4ea794ca39bc8254d9d989a4e342338f791f0e19e469d8b1f1b3a44d28d2cfd70fd21fac73f8e191c8e314c7278e152349308e73f8e191c8e427c85a8c53189a4e342338c231d4e42949278e7f1c8e31ec7a68f83214a496479b8e7f1c8e31ec7a68c4d271a119c7bc8d3b2612398c5998fc31fae24f43f48fed1c62) (ReplayFast.packedGroup 6 0x32946c292fd1502402c5ec8c531fde4cc49c684671ef231ec7a68f531eba440c92c8f371dde3fa469d881b1cc62eec62093751d7a395c7c3867904ca437460684031d8e3c645df8bbd178242d471f898d11261da46358f2f184e2f3493a8fe31ffa409c74581cd0b4635ac8718f0d1e1e3a141658ba9255a44ea9bacbcf26e94bf66298fef18f6496479b8c4d271a119c7bc8f870cf22f6467d92fd1bea3c345ff8e5f21b93f6665c8cb705594bf66c28c7b189a4e342338f791f0e19e45ff90dd1e9a3d4c7ae910324b23cdc72b92fd24363c3272fcd85194a2ccc90d4bff98f63d347a98f5d04ca440a7c7d2af16663e3c6794c0d9b0a33a4957935c9ebb36146528e3f18a63fbc5ec8cfb189a4e342338f791f0e19e463d8f5d1bfe37d486e8e5720b24bb479b8f0d243636146528e3f18a63fbc63d8c4d17b233ec7ae905918823d346c58bcb1a762634552881b1cc62a0480589bb0f4e3cbc94f8c0d1d7a3c9463081c11ef53d7663d8f4d26ee362c7ae8c0517fe397c5e58ca51b0a31349c684671ef23e1c33c8d3b103631047978e5706ea1e9c86e929b19d24abc54088fd26ba3f647b24f5d98f63d349bb8d8b25da2f2c6e88ca51b0a31349c684671ef23e1c33c8d3b1cae0dd45da90dd1eba33a49578c2518324d742018fd71e3e3d2c0068c6f0f4e478494d4c6f801a36146748ca51c7e314c6268d3b131a31bc7498ffd1d16367473188b720764a6c2c890cc9b3b36146748f37189a4e342338f791f0e19e469d881b1e5e4a7c72c8d9d1e1a3c3c1658aca98df3cdc6c28ca51c7e31349c684671ef23e1c33c8d3b0ed231bc63591bb1cd63d4478753779ba231349bb8d3a994b421463d8f4d1ea61fdc47c9102a3c336145408e3f18a633948f0902f0b22433a6c2cc4d271a119c7bc8d85226a3cdc92c52af83a600c49574e7f9e3e134c8284d85987e36146298fef17b233ec6fd8e7f189a4e342338f791f0e19e463d8f4d1a76101458f8c6b18d2049c82a91c918023f4c74480c31cc647b495592751d02329494d929d125e4da407d84031fae3b3c49e8013194e42526c2cc7b1e9a49346298fef17b233ec6fd8c7b1e9a313469d8b1f024e30fc8e48c01158249d28d3c083234d36866d08fd71e4d39fe73f8d851cfe338c63d8f4d1d5a467c984921718a63fbc5ec8cfb1bf630ac6268d3b163e2fdc09391c89b0b46b46718c531fde2f6467d8dfb185631349c684671ef23e1c33c8c7b1a7606046c28c531fde2f6467d8dfb1c06313469d8dd1176a3d726c2d10321ba030c6cf4e7f989a4e342338f79226a3cdc92c5377988637247ae4c01980247226f9ce4702d23fc25eccbd9176a37ca5eccdf31bba2f648819377189a4e342338f791f0e19e492c8f371e1a4bf66268d3b0ed231bc6358bbd25f9440e63d8f4d234242cc626938d08ce3de492753779be62f6463d8f4d234242cc626938d08ce3de49bb91031cfd4dde9bb8d8518f63d346f98dcb1b1631349c6846724b23de47c3867922ba43746ee8d3b163e3a4c8a5904b186e300497f5377a6ee42a471d8ff11f5239346554e7f976a493e8589039249d300660091c4a2bb45748548e3b1be6377463d8f4d189a34ec58f8e7f1b5a3f5c8d28d111846372c749914b2016362c8258331187e47226d6ce7f252936169bb90a91c7637cc6e78c531c9e36147f8915b20ea0c744ee90cd06a236b46a4906ea6ef45748548e3b1be6373c0038f6726ee395c83353779be64ddc3f48fd7000e4574626938d08ce3de47c3867918f61dd47a790b51dc637348a4910320d2001c6f98c4d271a119c9bb915d0eea3d3c85a8ee31b9a452402790011b9631ec7a68d8b1cbe45ac50790a91bba34ec3758b1f18d631b461d8bc11f363a14281808b1e7a4a6c813904b16a6452c8355069a52a4372835ca8120d5440e6f98ddd189a4e342338f791f0e19e463d8d3b03023a2473f90dd1876367a9bbd3771be6373c85480071ece457471d85e71c9e440c02790691cc6305c3f491a9255e235c8a18fd71bba31349c684671ef23e1c33c8c7b1a762c7c6c98f3726c644d43d590dd186e2ebc83d51039d72440c64d8dad20e715dc8394c17800e40f471d914b2729457671d8df31b9e2f6463d8f4d234242cc626938d08ce3de47c3867922ba393c60b924d1b8649d45f590b11d6a27d49b88fc321ba412c3f480071c3239fc6748cf122963f5c81e8e33237628b49434eb598a6305c6f98bd918f63d348d090b3249a370c93a8beb2162496479b8eef03f22d3475a90b522ba42a471d8ddd189a4e342338f791f0e19e469d86eb163e31ac63690a51aba26b484f919b0fd2001c2f38fd722ca46a48a19295255e437497f88d70f5630dc5e08e93222e3cf47cd8e6b20024ab49309109222232e465b81f50e19466e60b8c7b1e9a49346f98bd9234242cc6e1927517d642c484f915d1b0a37cc71d90a922ba393c6e7831d13ba4ddc191919b20e9427e626938d08ce3de47c3867918f639fc4fa90dc9b0b393c8548e3b20ea46a4655c8d7255d3f0e60b8df317b231ec7a691a1216649346e1927517d642c48ae8e4f215238ec626938d08ce3de47c3867913ea4dc486e904b1cfe452c7f84c17976a37ca75acfe926823be46e28eb4a2bb31349c6846722b942a66f98c4d271a119c8548dcb22ba31341be900b00ce))))) (q (q (q (ReplayFast.packedGroup 6 0x41d43f480071b0236547b38e9b1b4234e469e914f163e4b4493d4da1a26a33b417690852126327c8604e9b9a12119c7bc8f870cf23a6a6bfcdf51afe368462e8d049b433f9461a8d391a7a453c202898d1a0a374c4f18e0924923e047bd90791c460d6c7508e9d1c0a4cf48738bfd177246d26bfcfe5186a34242338f791f0e19e480f8f4d1a7234f48a7898d18c234144f18f7b038631e29bbcd0908ce3de469c8d3d229e2c7c674913525a249ea7cfcf9f19c63faa7cfcd0908ce3de483e8f870cf2407c7a68c791f3e4ddc89a507d9a12119c7bc8b331c863e1c33c8d391a7a453c58f8ceb1fd641f41768d391a7a34242338f791dde3fa46758feb25e62ccc7218e19216a3e1c33c914f080a35fc1768cf11a6a34bc49e81b51b6e36548869093197e43026bfcd7f1b423b8c47e8b432462400494d90db26ee3c326d0c2ed19d62ccc7218d0908ce3de47c38679203e3d347b292f5198249446d0801304463b3c7618edd085a3aca6d0cceb1666424c6d08d96a0fb44d46188caf1ab649ec7318f0d197a0b2c7f750db9bea219c6314feb9666390c6988d2f0e9626f483a8feb235d31ce29a8d049f073e0c7bb52af985e34242338f791a7234f48a78b1f03024abc71c8e691a12119c7bc8f870cf2407c7a68d391a7a457c6988d2f0e9631cc71c8d351a621fa400385e71b2a450c7b38fbf21b641f4660910725aa303467682ed2125303668484671ef23e1c33c901f1e9a4bd46aa52d59a12119c7bc8f870cf2407c7a692f51cd630bc69c8d3d229e2c7c89a8df723861c9c73192ab210a3dda639cfb520ea3a4c7448c73226a1e1c918903f25aa31e2957d2f31bfe34141b18fad255e39a468484671ef23e1c33c901f1e9a46848598d391a7a453c0c092d525ea30e463c52af817e44d46578d06a60738241b18d0908ce42d469c8d3d229e34bc6998db521be451477191491cde38544ff9302a5ab34242338f791f0e19e49704c73985e34e469e914f163e06046fb91c5017e3eb29bbccf119c6390c70c8d351a6234bc16582bd1f7e0b6c25b8f191fae44341fa8edd137e3aca86dcd351a621dd483e52d19a7a34e44a892d09fcb34f469c86b70f6a4872839cd2f1a6641cc7f24f5d9c12341294dcd3d1a724a6a5d5ceef1755440e68484671ef23e1c33c901f21b93b3670a8ecd1fc9493e3ee936c9ea73e1c33c901f1e9a46848598f53249d31de68484671ef244d479b92589f3f34e469e92f3229e2c7c6578bd99bf630f45ec8c011f3d42168428cbf1fd942166ca8e13212732d465b90929a8734c46978e2f0f0e350c5c553259a7234f48a7898d18c230fc9928f7b191e4b4611a921c995f34e469e92f325a232ba89fcf0d226a3296245937ca53729a45b0921d9d423a7285cc4671ef244d26c3c3ab1b0d33d67d78b1f201e3dbc67a8ea0a18f4a5c91490c718a54a067c386789b4b34dc69e8ea498fb35cc7c35337a66e3ea26c2cd85163e380c75e8c61187e360c8e490e7046a481c63e4f5f9b4a3d7a8afd15f1ebd42468488f5e99b7361466d928109d636ca66dc75519b616b485c8ffa976336145d84caf995e3d7a9abd3571ebd356e6ad8f5ea07f3d7c6c2903ea44f3614913530d9b0a4c32979d2f31ebd3ef67de8f5e9d33361474c5331a6623d7a978cd8525e13b166c28ec4a6b74d6c7af4ea59b0a3a9280ed01d1ebd3a7674e8f5ea1df361487751839b0a460a627cd85189d44ae6c2912aa1e73614879500f9b0a403a7ffcfff1ebd2f766c28bdca1e336148784c7b9b0a31f2651cca31ebd3bee77d8f5e9edf36147b7533b812a4cea626c68926f947ae7258d2d0a0e47aa67dc69719ca46ea71ace352729318e7058c6297b337ec61e91c8a00f1bec93489351e49474e36693019c0e4c028dac987086a034c8ea91b523a5456e6468e41171636048ad52299ebe48a48038ff52669431670c8ce921893fbe2b58f5a98a736149404f5f9b0a1f3c7af514fa29e36166c28c531fde2f6467d8c4d271a119c7bc8f870cf231ec7a68d3b0302487494d8ca5227e421463b8f5321ba37fc61d80c31b3e440c8698f5d243a4a6c652913f18a63fbc5ec8cfb18f6380457e937721b53d7690e929b194a44fc6298fef17b233ec63d8f4d2342444c6c78f5d233d31de6c28c531fde31dc639849525a932966528d8518f63d340f38c78a27f36146748e3d243a4a6c89f92af235e1dec84252d58b224b5289fc4031fae00346c28ce91c7a314c9b6903b0b2244fa842cc4d271a119c7bc8f870cf232947ab8f76a43b314c7f78bd9266248748428bd918a63fbc9988c0d189a4e342338f791f0e19e463d90dd1a364d044978d8517b2314c7f79331243a4bf467d8c4d271a119c7bc8f870cf234ec2028c6b18d23bbc7f48f8f1fa637d490d8f0c9a373cdc90cd2191a354d065ec8c531fde4cc4606921d25fa32946c28cfb189a4e342338f791f0e19e463d8d3b080a31ac6348f771d5a4d048cf8fe91e6e3e9c7c78fd31bea3c34599921a9f1f361467490b51c7e314c7f78bd919f631349c68467136e3e3c7714c0d98a63fbc5ec8cfb189a34ec2028c6b18d237fc06190549ebb4ddc6ff8fa6a5fb31ec7a692fd24ad48766298fef17b233ec6268d3b080a31ac6348e0124394bf66528d8518f63d341768c78994b36146268ca525fa2a0480587a7189a) (q (ReplayFast.packedGroup 6 0x30ac6bc85ad17623a747ff91df180e324471e8edf0b3a3da483f877b184246bc7eb800d1eaa463c3538f310a3243da756d303188230ac8cf8ead1eee32f415186ab244215ac9c24d798b5a2ec474e8d79174e119c7bc8f870cf2407c86e4d799c0e381488f9015180e31845d384671ef23e1c33c901f1e9a46848598faf1e9234fc6088c3b1bfe35e461d8c111c0a301c6308faf1a7e2844933817a9af3367c7d690b117a62ed487591811bd241541968bdca23f16b435b87b5223d408e2d685b90862447e5d88e9ca583392c37d90071fc23a0474192c0a4cf499c88f50e9997a4e127eac6ab1fa944a66038bd31ba23ebc7a48d3f242a44a486a920d21d12f0e67285ad1786496480f8f4d20464bd46728bb11aca477c6bc86b71876301c6308d191bfe4bd45d384670d4e3dec04b91811a62386c77f893d1cae495c4db8e1e9af3463c6bc902f1a620032811cfa717621adc80a901f24b23cdc7a68ba708ce35948ef8c071c7a495449e800d26de4a8c7868d7915ea37d48c79023012e460470d8c6324ae3b8c59986bd1c2a390c7f68e97035e3c9c8f250238d6e342c63c8f8d197a1dec52e8fee97873bec5e19303203e3d3497a8ce51fae36547209391204640bc3ee903d272e43249418f9f1d6d2f0e0068bc2a4ab3b7c6b28fd725063e32698cd951f3f395c67c8f829787390434b902e978f3cb48048bc7178642c2881d09127194866387928499f73f5c00687eb1c9633ec15e8dd4a6074c0c90c9103193a327c7cf8d3124a93e7e7cf8d0908ce3de47c38679203e3d3475b8d4324ad440e7cf8d0908ce3de47c38679203e3d348818c77243233b47208cf11cae34d46978e19137a46bc3f5910d197e4d6a769cced03ce345c65e838d1da5486690c8bab1a8631dc68484671ef23e1c33c901f1f4e38f49688d3911a61aac9964d39a5a234e469e92f31756350c68484671ef23e1c33c901f1f4e32f463b8ce91c7a38646788e571e9a34d469792f50ad6365c63b8cf11cae34d4697800d0fba36548868f07197e32dc8834d979b2e15ac65e8c7719d238f470c8bab1c0233c472b8d33196e3c1c5c980131d7241cc7678323235e3a247f28f5d1d0202847b185fd2461365e6cb9251197e38cc925910d1602487c8d78b930c1a33e478381e716b64baa698ce2b21854b4668484671ef23e1c33c901f1e9a4b4463c4bab9f3e34242338f791f0e19e480f8f4d24ad31de63b8f9f1a12119c7bc8f870cf2407c7a6924d17563af46188d391a7a453c58f8d3115824c92698cd311ab52eae7cf8d0908ce3de47c38679203e3d3469c8d3d229e101469892f317563fa46ae90b5195e49348e58d0908ce3de47c38679203e3fac7a993031f3e3d349268ce71a7234f469892f3175635746fd8caf1fd2453c5528e7d1d0617f498092311d3a332c0cf80a11d4249a46c54e7d9cae34e469e914f163e39f46ca8cf91cc64d5a73ecd0908ce0c8c73e8d391a7a453c1458d2f1a66277483b8f6d1b9e3a0422f9033033e48c28e5cee31f6e472c62c8d049fd734e469e8d3125e62edc7f551cb9bf634242338f791f0e19e480f8f4d1a7234f48a78313163e382c19b930f24163a746c58ea1135a472a7aecd391a7a453c2028f5d20f13fae69c8d3d229e49246824d319f3e34242338f791f0e19e480f8f4d22064c0c72b8f9f1a6234bc7228ceb137a46bc7eb8ecf027a1fa4009907519f2154c84c5103a206495c6a1cafd13ea3d4a9adcceb1c8a26f477291af196e441c3f54ccb9f3e34242338f791f0e19e480f8f4d1a7234f48a7933b249941ce7cf8d351a5e385c88652a9a5524142992cd0908ce3de47c38679203e3d3469c8d3d229e2c7c75e8f931b154c0e9688d0908ce3de47c38679203e3d3463c4e9b9fae4dca968cf9f25a234242338f791f0e19e480f8f4d24994b4647c87f71ea734242338f791ea5334e61e8cd29f3f3e7c92c50499c7e4122685cc4118c2342a7cfcd3d1a723e7c97992d11a12119c7bc8f870cf2407c74d93031f4e338c79b8eef1fd22ccc7218e191a7234f47cf92f31fca3af463090b51e9a453c4c68d05249236d45c28ee31ef64c9470a89ff188244d48398c790a5e0bb46788d351a5e3afc7199093197e332a968c9e31a094c0e69c8d3d1f3e4bcc74d8ebd1e6e3bbc7f4914f030230ec6ff80c31b3e4c0c6824f9f9d363af46308d0908ce3de479b8eef1fd242d47c38679203e3d3469c8d3d229e2634723874b1f3e34242338f791e6e1d2c7238d3d1a724b449ad9135246233945408d429f3f3e7c6718fea9f3f3e9c61d8f9f246231cc7bd81c3170a482468292471dc617f472b8ecc9f3f30ec6308d391a7a453c4c686a718e63dea83ecda9197e44ea74dcd0908ce3de479b8f870cf234f469c8e9b20fa3e7c78693771fd635fc9794e9b9a12119c7bc8f371f0e19e480f8d3d1a7234c46978fa71cae3a6c68484671ef23e1c33c8e69255e40ac7878607183a33c471c8d351a5e0bb48f4936f196a335c3ee8ec3221a32fc8614c1d9a12119c7bc8f870cf2407c7a692f51f0540ae9578d0908ce3de489a8d311a7234f46178e65229e06046fb8fad20564bcc3a58d2f1c723a2483a80071ece450c3f48d0908ce3de47c38679203e3d3458f8357078205fc60e92f5198235548428e6326ad3a6e8f38f0d1d1240ac9798e470e96) (ReplayFast.packedGroup 6 0x324269dcba708ce3de47c38679203e3d346c5504f976a301c5e98dd11746408c35385ad27123bec86e8e451cce39cc6308faf1a7e48548278d3b18ae43dc8118c070d4e16b49c48efb21ba38b47228ba708ce3de47c38f491a7e48547018c431c0a3a746968bb121ae16b47028e9d17623ebc6968dd91bae310c7018bb7180e2f4c5d18e5720461a9c9c48efb21ba38b47228e671ce631845d384671ef23e1c8b7917122ea45dc8bd917d1dce199c2564ee7a2fe32248df8ee70b5a381474e8bb11a5a310c7019023180e1a9c9c48efb21ba38b47228e7318c23d2469f921522a62fcc9ba8e25180a475c8c285ad1c0a3a745d88d2d1886380c8118c070d4e4e2477d90dd1c5a39145d384671ef23e1c8c4834725824e4496251859ffa324c8c2812f068e44948c38fb90b163a0c648939119d2448c9724ee78d1a02b47fe806d1932324c64b91d71dce3f84792854d211237047cd8bdb25824e4496250d7919a435c96093911aba48ea87bd0f721d644cc34680ad0bca1ac43fd82d721fa31ec8b78ffd18e232240368c93192e41648eb8fe11e4a44a48c2854d2112085c6f4866705c242326f4cbdd1bd1461637d9023271239cc6039007230a3c4a962cd5d2475413e6e890231aca301c3538c611f5e34fc7bd87071586025c900904f252143766038d6518c22e9c2338f791f0e19e480f8f4d234242cc8ef8faf1e9234fc86e8c1118764b1479490dd1f7a16b49c48efb174e119c7bc8f870cf2407c7a691a121663d2469f92f922b243742d68c8119062bf47de8ba708ce3de47c38679203e3d348d08f490b5a3b548f78ea3241241b28f7ce570b5a4e2477d92f91a5a141c89188130b8a1f7472591ef1b0236dc69b8fbd174e119c7bc8f870cf2407c7a691a11f6a3be488a8d5d1f0633b47174c839d3a320c6b28c3b1c0a43dc6038c61258a2edc8fb9290990316b49c48efb25f243745d384671ef23e1c33c901f1e9a3d246408e051d3a34b4283912310263b5457e904124120df4832838d18f1320660390dd258a30ec63090f70d1a3dec7c08e79170a273426a8c070b5a4e2477d92f91aca43749628c611f5e34ec7c691db23ee32046f68e571a5a141c2a99123215945668588c9113ea3b5492690d318f13ca68c786a720463dec3838ac3012e1a349008f2922b237646cf90b1209e4a428accc0718c22e9c2338f791f0e19e480f8f4d234242cc7a48d3f182230ec96290f722b242c45e792591b3e3c447b48f371bfa37c464892e1184146160818dc1230941b688a8f829f6b391c1be8fb520ca3d948368add0f6647627ded2c5187630446038c61174e119c7bc8f870cf2407c7a691a121663ebc7a48d3f1c063ef47888df721622f4c87b913309aa1a348e28f7b1f023ffe4e68c9923b543765d384671ef23e1c33c901f21b943f66038c610e8e43f47068d3a9b1b16b49c48efb25f247aa9c4cba708ce3de47c38679203e4e2461d90dd1b1a35949c48c3f1ffe320488f9015180e31845d384671ef2477c7548b4d1d5a3cdc89a93610b063b7c3f58f1f254e134c79a8f8d1c1236641b088171dfe301c7548b4d1aca405463091df1ffe32045d384671ef239cc9c48ead1e6e3b7c61f913526c21fac9538f351b3217e45d18c3b188238046444effa0aa3bfc6498e811e1239e477050e98ad643a2754cd65271230fc6208c2b1ffe320480a8ba708ce3de47c3867923be3aa46488f69216a38f43bd8edf178646bc0f382ed0fd6463c61092a71c363cd48ff88169b1b3594561929123ff35949c48c3b187e31047ff8c811a5a40546038c61174e119c7bc8f870cf2407c7a68e091b323e348ff8d8d18f239bc5c78c9121ba42d465e856b1dbe38f47718a5d25061bfc99687eb016646429c4cfff1902447c6b29015180e31845d384671ef23e1c33c901f1e9a46848598f491a7e4e248aa91571bc2380c6ec93170e0e2b0c04b912723023a7c82a8e811d1e2bd464a8c931a763e348ff8d991cde2e1443e8b8f1b1a42c45e39259192242d46cf8f3719ca3c3c8138ee31f4e3c3452e85a313c2176437f8e531dbe38f483882cb19c6277429784471fae45948a18c151aee41ec9568ca91e4541c68388f851c4e134c78f9332a62f4e248ab8dd91bc23ffc88f9015180e31847bd8f81170a324c69d931720a94e2688f9015180e31843468f7b170a4e2469d5157a2ae35946e99290a2af3ebc7ff8c811a5a392488f9015180e31845d384671ef23e1c33c901f1e9a46848598f491a7e45548ab920721ee45645a68d8d21622f5c5e78bd51362496485a8c7924ea3dec79b8ce7012e46046bc8deb1bfe37d46fd8fa71e1a324470c8edf252a0b2c15e8d749af32e9c2338f791f0e19e480f92591ffe320488f8d65202a477c6cf8c011f4e324471e8bc303ce0bb48c78e1b18413ffe88f8d65202a301c63085ad1ffe2ec474e8e071af23cc49c28f310b5a2ec474e911f202a301c63088bb170a478c5618f7aa70b4e1487d8ba708ce3de47c38679203e3ebc70290f719c6363476f90b51a7e481c8ab8c071aca31847a691df01321d1c36684c922b2463c93a8ee31ba6376c6008f35192246a471e859d001a3d5287dd0fb1ae24a429c2cf310b5a2ec474e8e07223e40546038c610d1a43f41168f7aa1ef301c5e98dd118c23ebc69f920722b13cc66b28c3f1882))) (q (ReplayFast.packedGroup 6 0x40047d25255a4aa482a775ceeb271144867169120a67b4cf49c44c719c5a31c2935ce0f24d54e1e7169386a57f383c95f52f9a5f230e29a6d34d27112f265e49388a61f4c3c9c451b7a4aa46da8a2d1452711437e86f93889b6b36d49c4538fa71e4e22924d249271144767a4911ca4434c0c91053839c5a4e0a8cbd303232d321697c8c84a12f38b484b50e1a6064382994cf492651483e716920e9c4b2e9c7125227a606489a982d30527113b267a48ec89d334c0c74c52f1a6064bc2762d3031d894c8e99193889cf7495473d4c0f9c5a303a96dce2d25b548d691a9388a53f2e9c94f52fba5f64e22971d2e327114b6696c9388a673383c99c50539c5a414a752d3031d4947d68fa93889e27383c7895243a4864e22771cee31f493bce7168ef29b0738b46c150d1a6064342867d303219d44469819110a1934c0c864510fa606443a8b3d30322cd343e9818d0ea1ff43fc9c450e3a1c64e22813d0271f49403e981900e9acb35949194fb79a7e3eda876d0ed271143d687a9388a1cf439c9c44f6fa6063dba6b6cf491ad935ee7a48d7a9f5b4be47d64fa19b1a3e826cfd2f91b3d35be7168d6e9db738b476d51c99c5a47228e3ce2d238d41e669f9078a38b38b48e251c39c5a470a86ecd650b15358e69f8d62a0ab34fc82a4fcda1ba3f32818d25520613c967078f24a007383c8014f039c1e3c0a7b0ce0f1ec1403692a900c9ffb3d247fe4f7b9e923dea790ce0f1e413f867078fe09e133d247844f819e923e02795cf491e553cbe5d38f2ea013453c8044fe9a16a4e32986d2f91d7a30d49868c5d27194c36986823518a63a549098f7f262637dc6cf530da61a3fa49c6530da7124c0c7168ebd24f6496461a8f7f1ed23e9c90986791b4e494c6648c531f0e4c3471687971d7a30d47418e6724ea300496d8f931bf6398c926922906fa0ce409d93371d16201c6ab894313de36f2986d33d21ea4c349148ddf224235cc19c813b2392073440085fd1cc64cde7a48ffd1f0239e4744933720c9399e71693891d7a2ff45fd91c72392051498252ed9e9238b49c48ebd1862380c6e98f81039a0d6c8e290e71bbe2ee48fa5173a2e64e32847cf49186a11944a88f80985324f43f48fed1c6230a25e2cbc522f247525e2cbc5165e423a7f4d2f91e9230ec29a8df71b3e3eb475e90b505a23a547c0823518a54c4e29a938c9b934c0c9c48e9119ea369401691d29b8b37146e4919c9fef17f47fb50b5a712317475e8c351ba214d45db91f51766316e6ef8de118b5323e7a48f7b191e3caa7e8cba71fa13e9685a8fa4a4c74e247018c3f24c5408e981902323bd316e9c492f918b6315c9894cf79c5a33da7d2cfa51fd24bb47778f36a09f38b48e191c71bf639848c783cd0c12328a83ec0fb0d0a3b8287bce471c8a3dfc9364e61a6063dbc8ef535397ce485a66dd38918ca3a4c8488339252e1a9c66d8e0d26a534966928d72992332449c45133a7121a5c9148c91990e49247464c0793c64e32664ccc92719408e80793659b4a3a82652ceef0cf238f471b8d5d194a3c32621cc4326c931ee9c48ebd18ca1a9c6d98dd3228a37847068c7a97634cd480f8f4d24fd31ee9c48f491d7a1a9c8738f7b240e16e463d4db39aca36ca7dfc8d71f7d338672582b11fe13da692c901f1f4d4e46909928f1d2a27d47bf4fafa606391470c8f950c46235c8888e491ba934ee7258f949a7f10149c44f49931a4e22707caa5271136363759388a4ab0c4c9c4514f91264e226b2c4eb271138b658f9388a1bb1da49c452f983024e225d3c81b271316b49c48efb174e4be486e8e2d1aca154c8a78ba70b5a4e2477d90dd1c8a49546c6514fa29e383c2d693891df643747168e451aca3f5c9418f8c9c1f1fa47074ba79aca477c8c785ad27123bec86e8e2d1c8a2e9c2338f791f0e19e480f8f4d234242cc7a48d3f1cae34ec8588ce3235e3f5c00687e91f5e4e447b492850fee453c9268e4b19c13ebe86e8ba708ce3de47c38679203e3ebc6b291df231e34ec5a685ad27123bec7168e571c8a338c8d787eb272e3e3452e8f351ba63f5c49e84031e962ec48118c0718c23d3469f8c911c0644cc86e8e570b5a4e2477d8e451c5a2e9c2338f791f0e19e480f8d6523be463c69d8ce3235e3b3c0098fd7027a3d348d090b31a7e3d248588e610fee31e484c8cf8a26749343a58fc5220e4d6c65c8cb718f20ab48f68bcf1cd644cc8e34fc5997e33048334d3b9cae2ec46038dd117a634ec47c8f691922408c6038c611f5e34fc701819f1bf23f1269dce570b5a4e2477d90dd1c5a391470c8d3b185646bc3f584031fae003487b8cf127224a148a78d2d20fa33ea69dcd3b209e398c5db8c0717a62e8c81186a721ba399c2d693891df639cc6308d3f242a2f8419888b71912089427f85f922a244948a6911b21fa31ec7fe8e9d00da34b47dc858b1d0648ec9c89123249d48ee5d384671ef23e1c6ae923a9a7734ec8278c0717a637445d190dd1cce39cc6308faf1a7e310c41b90eb22de32227b4c5ad27123bec86e8e2d1c8a33a48d78fd71e4e16b49c48efb21ba391467493911c5a46bc7eb800d237633c470c8f69197a3b949ad8c8d14c632fc6df4bb18b5a4e2477d90dd1c5a391470c8c2b21ee46bc67893910fd6100c7eb800d250a453c6968da9227632fc67d50f7987e) (q (ReplayFast.packedGroup 6 0x31847bd8b8524924e32845d229180e3a4c84592291bb23a4c6038e0b1ae631d47bc918b1a3a30d46ec8e93180e31d47bc938d1f1a382462e907920aa3dec7c080a10f62170474787230f4e3a2c1688f972392355c3d58e550c6249e45f7936f24fe00347bf8f9122d134766d38d0b1a3a321474087b11f2e49fc7bf832325263e4461a8c071d263dec7c68e790a6632d47e08f84a3173d34909508b9d7a4afc61d908b188a3a4c6238ebd0d4e3c0c0508c07257e30ac7bc87b11f2e3a047c88c751f1a14cc6eb928ea1173dfc93f529398ba4e3295fcc610d4e3dea6eccf791bb21ec47cb938d1bea38046fd8e93180e382c5f38e73249231748b992bf186a40345e252bf988e4afc7319213251e4a4c7a687ab009e12947e792789bb338046fd8dd91d26301c7058c4517da2f9c6238e7324d63d8435387a72116057c8c5938d2492480c8ea500d8f4e3dea5e2cc5d2492376461a8f7b1f021a9c1ad9203178a4c12705cc451892382c4db900d1bba41e272ac3631f592eb65d6933b1b153aee19882a71b153ba61918ee913fe3aec82851a79caa469a91dccef1eed3a766308c3f024e3dea7a2d001235d444e8d08d8f22262f847a24be597ca2fac93a4dc7986a37ec09391c5039a3e027dfc7ab1abe38ec3cb8e211f7d40c68188dc7249943f64a88ef2a23708d462f8f80a29b04cc8114dcd9b9a087c7089030a24b3f5c72b935e9a3b41e4704938ca36746bc68e91b2a2a3154c78a4e5da0362f945f18e5c991337e45608d82996b339471e8a5d26654c567ab8f76996f32dc65a9314a1873f148614dd7966633cc7e090869f1729a48114e7f9cfe46ba899cf871ef235cc2338c5322663f7a7e6cdf51f9a375c7c54fb39c7e33c42018fd71e9624f40068fc5217e32e46df92850b3a3eca862cd2d2189485600687dd1baa344c8b34dbd9d26395c71f92852662386471f924b137a4d7267dc9bd1cfe33ca925ccf119f6492a6f2cbeb17c22fa41ba8265266f3d648584f9398563f445dd8c0b19ca496461588b71f262fac5f4837521624cdc8594f939f26471c93c8de4a66f4cdc6fb8cf6a66f40449594f93a4b233946718fa7118649e279bcf3724b12eb608e8baca31b46348784d8d9cc240742c8918ea467164424a91109cb716e472d4c3992a231c2905cc610d4e3b2299cd313190935b66b69022a0433194706874721e92eb65d680a1204629a480351b79ef2119c74085530ca246da6f0ce09242d488615186ab19c648848744f2b8d4e4cc46308f7aa2b7408c8c751b7a52e46dc6b94e959d2a484c6cf8f7ea2bf164424a915e9b6730d47648f7b1cb710c4811526f8b4e4cc47bd4ed7993e327471e8ed71c56430a936c70f0d2e457a782ce4d1e0940067eb87e91e3e33848678f1522e543de4819086a70f2fb49299227270d32965a69297194a43dc46184310b72408c800900518661e9c7e58bcb11f249e47a6926d24de4cd472d938d0e9645cc0cd8db3216a456c7d35001a52e2d3461987a7179637448008e89271a3174795835b21ce2edc6f091f4a0034a5c87b84310b72408c99a8b4d0f4e23e44618e5b194a4004725917322be486431181f520420032800d29721ee10c42dc9023266a2d343d388f91186396c7498ca5252e1e9c8008e812672398c672902f0fba327c64e91089b6731846d984152719400664f8c9d1fe245ac86150f7a71a2d345e592970f4e30cc7e58ca518ba3dec98988f91d123ff476491731ba20d6c8738e571c0a408c99a926b1d0243dc8ad8f7f24fd4bbe3a39242a2b7338c8d78f1f09a60d848434ca5969a48a49c68bb72491485e20a91449cb730cc7e58e5b242e38f471f926d06ea3dfa90bd26f24f23d3490b926d1c863e0c7d34fcb97963f2c41b8f2ea5f34be49c6529f916e4a7a8cfd113233e3cdc652926c9f23074c7c8538f9c9238647228e4b1ba9310e7018d5d1885389e0e98a5d19c6389c65f928308063d2c85f8ba7997232dc24952879d7a4e3463291731e9a3f5c9438ebd271a31947a68c3b2626395c5df8ba71c26367c6ef8df723ea49e45c2938f1d263dea9c7cf4d203e19e47c393131d7a4e346da8d7318764e3c6cf8dff1fbe27fc91491031c9e40148ad538f9c264e3c9148e4f02d240147ef915b22054a1e7bf8ce314ba074c9b9928724f248a461f924913c6049c5c28f7a977f4e347a6901f0cf23e1c75e8d951cae2e9c70989f5177e4bbc9478f8324a6339c2b58cbd201e3c1c0598d57203e19e47c38db51ae6319461d89cd1f5a323c7bd8dff1bee3a84749922924f2393c802865122b52e9e7a6901f0cf23e1c75e938d1b6a35cc6598ba517a6105486f9229200a19441919051142630ec63d92969c272d340388cd11c254e263f485531f51383e8b991eb0c46440a9a9d353266a383c67ac23512a2408a707ce0f19ea3dda707d1a1222a414c560921699eb30c447c926d091641646f591c8a6a748dc9a988f91eed342e93c927b1b4d480e62e8ebd186a374492489e317723e041ad90e69dd7374c61783631bfe367c5e491f51dd6480a669ce0913c61ed483c4e2d9c5a334a7a4cf491a152f667168bd8a6074c0c67a50079c1e401a6c2cd85271130067168c009e7f3d2479f52df974e4b7a683ce2d1a0d4c069809388a3a7474c9c4533ba6764e22711cf491c4549ee716927a9f4b) (ReplayFast.packedGroup 6 0x415475e929722423bbc33c8d5d203e4e1c7a68ebb24a64cd49138d8b1adf30c46b782a71bbe471c91a914c9d7719e480f8f4d24fd41567c892972242415493c8f4d1d76396c90993349d77448482a92791e9a3aec7c3928f1ff64a5c67186a71fae1fa42018f4b0fd63ae47b8938d204245cc52e8e2722e64a3c6039229242639148b08c530e9619447258e171f5d389e7848db51d1635cc5d383231c4e4a64722865122c14a669148de1169a484c8838c53198a1bfc94c5007a04604748035055a51e3fec94b86a71fae1fa43f59055271a30fc95f9021180e45cc9148e4522c23a043a5865124d6385c6298e4b1f5d415646192969d773cdc33c901f1e9a44847778d5d252e3dc475d88c3271a30fc9778c712046484c99a4ffb99c6395c78b8a5d22e54496671877b1e2e29748b9520ba416396c811902127194bbe70692eea24344848928e3d19d238647fd8cdb19e21fac7eb800d191a44446968e4b1b453fee88c91729b4736a487c9108a24b29bc8b951219c7a33a48909125193e327485f5121a24234b463f8d37271a45cc9148e091c7a33a466d8cf11c32301c62e92491f2232d495287eb1fae36a4883893d001a43e48178e531cc6368c6b98b8f1d7a388c7508ffb188e31147af8b3315023f1494b8e8113763d826d1cf37180e3e1c6d18679266a3c348118df515ea1adc82a5121a20645cc66d8f911d613abe7208c8d0c463aba847ccf5186a423c7c08db32046073489092430d82471a89ec5d913c244f2800c55320013d167c88e450aa63d12670c4731e0d3c5652e8ff4a2c345cc7d48ff10c46392c8814cd1969a45240388cd1000e458478a8ce121a12e968b9938d11ae2e946e69280974b496480f8fa7176e2e9461d9313216a479c5e98c7a983733cc8894c2b9582362a818c6391e5d38467089030a72b390446b93951d5f3abc7ca4cf7a6764932940cd7325014c3e11a930ea51f4e3492c8cdb1bb24a5c9479173211629bc72292831d2631843538cf71ef630fc615902121161fac7eb8c1b1e6e3a4c63086a719ee3dec61a8c3f1e123a2c6da902122e6422c5e2921724a6314c6f692f11a9244d46b983231c4e41da60dcb4d1836314c946926d20222ec2947d28b1d2633dc95f4dd9a1160ac419c910299b7422c978926d24a5306e8458e451c3239246968d451b5243e48834cf79e6e49648b9908b1d12316467b8c1b185630fc66d8e490d2e34b46a291352516386472292830fd63c7c6d484d321f2441c5a683610b06376267bcf3718b214d47448e9320421a9c8b98c6121163ff47458cf7251e3cdc92c8cf71d261a9c6308ffd1d16316429a8e89204245cc8458bd3178a336c99a8697204644d493c806d1aae3e9c4f085a3236e39149418a5d19c61fac2018fd71e3e44f46eb84d311ae4c848d5938ea51f2d349479253266a314c97890231c9234b489a901100da355c7b489e11c3239149418a5d19c61fac201913d1b52235c8838cbf271d33de74986a718c23ff462c85351d1240846e98e03179233dc5e98bc524c64cd4811846518e2481495e4cf79d261a9c6308ffd1d1645cc845928f266a408c2328c9900da31c467b8edb054e37ac6f792751e9a3dfc80f8da72506297433c88d7080644f47c389e11aad4a3e5a686a722e6422c7498c47188a368c909926b1aca3f847bf8e8101822f3c7318e45251e2ccc83a8b332116391470c91731d263924696932913c2375c675923aa653355c99492872506338c49e87eb1c563f146d490baa0eb440c31190751fae33bc6c85075927a1fa47f68e3120e9358e7778f36992732447c3867899232f8c80f8f4c97c72fa45f19274a06b2f9480f8f4ca07340e481a4bc597a6422c20a8d6519b61a9c15892969bb346dc843508ba116368c79b908b2452301c92993351bb23cdc99a908b1f0e19e480f8f4d2452301c7498c611e922f1489a8c9119ca39bc45d8b85267a3c247bd902318763da463c8c931c7a3e442b5877b1ac63a0473f4dd99d7a4c0c89a8ec5252e3764991508ba452301c749908b22be422c99a925324523cfc7629297264631749c64f3fa452422c9298c07260649e46ec92591e9a468485993351e7e30d4929900f180e3a4c7bd8f811c464e347fa8e8b100e0d6c8118ea11ba638249248d571c0a4cf46a592e91dd627849018bfd1f4e46d47c88ce314ba334c8658deb17bd457e75e8c6122be3af4630933524a63de46038e9319223b1464388bb170a4a5c746933d1e123dec7048db520463a2c0368c97185630ec6b98c931aae3c0c7f0905513c202843d88e631bd637d47cb92b11b4e12947e785ab1f2238749994fcf9efe1eac7e7804f22254ac692c8f4d1f4e444c52e92b0a2bf457c92c928b18ea29748b94c75a4b24a2c6158e93180e4cd45e292791e9a31d46038e931e924cd445d8b85267a3c24811806d18f2355c65e80b30ef6465a63ad2492719457e7bd8b8524924e325e2cc61187e341c74e8f81045a326499e9022a63f02cc98f5323986a301c7498e731ef6388c9c687a720464cf499188fb01a62f146694dd998ba4e325efcf1f17bd3cfe6038e9318c2388c9c690231c12381479f933ca6074c0c6e38c5f1b49422e914908b252e37648af92131e9a49e46038dc718ba4e32705cb8524924e326ecd15f1bb230fc93c8f4d24fd37666038e931d7a)))) (q (q (ReplayFast.packedGroup 6 0x4cd472d90231ec2119408a8f811f2e4c4c62c8ee31efe3842905d12124161a9c99a939117a610546b24e7593c239d2803d161271a3af43289121200e3d347bf901f262619e46da8c7ca00f452494b8ebd25de1d2c740911324fe4cec99a8d8b1cb6401a8b0d0051c82336c8a4929722c21fa42f38cb3271a395c943927f1b0e401466d8e4122c2179c3f48e57250e49fc929900f271a001c81e8d9519e2452494b8ce5191a46ec8818ea10a2631746968e4b1d92368c73c87a719ae3c1c63c4d879d7a4bbc6298d2d1c96448c6c3868b20a14a1e8028cdb1c8245843f48007207a44847a68f7f250e38d499c8da6a2934964701912122923e9c93c8ce524b2380c89091491f4e49e47208cdb0aa640148b08007207a345c8b98f7f1a0231e492b88f90fee33428a4ce57142640148a485531d0e3a448b9938d1bb22edc98990b5228a36d46f68e0d215a431c0768cb322d63ea2863d0510efe0c8c1d58d73245a431a8a4d38d1bb2395c2a9900514263bd48a48e13000e3ea67078fa89deb401461d931318ba367c6ef8deb23ea458473792a8a47f48fc77a91aca08702fc75e4e03a242380c75e904326263dfc7369297270e230c93f8d8b1ade4cd2736d04322424c4c7bf8e6d19ea49fc99a4e6da4b23764890904326263e9c80f86790aa64e3462e91731f0e3dfc7448e031d7a39b49458d0b1c76235c3d58eed0fd2001c1018cb31ece44f46ab88071ffa02dc9048b4d06c241f2904cc7919ce48245e49112a0fb41f4843819b26a52f269b88c2b20a5482690483a72109410e8908e0320863dfc5e4921326692f267018ebd224233d45e48465271a408c62e92ed18fe423c9869296979349647369121251633d47c08c5d271948062868dc6a087496475e8e6d22424a2c6fb8fad1fd243f41688e952236410a701d00524b2318473691212516380c7b8920117924e3492c912126263dfc9008e6d251649d492c8f7124024c4c5f892531bc63a7433c91211efe3d1c2a993351f4e3e1c630928f1cda4a2c6f58def1bf245846d3924d0bce080c3d588d71d7244f47fb8d571ae627349878ffd00da408a93acc0124ea2f547b8920126262fc46e98c5918ae39cc74e867922423dfc7a38a131d0e2f947c38e9118e2398c5fb848b15822fec63c924d1cf6391c1d38d2498e3496499a8e6d22424a2c6388d851e16408a5e4cf811ef626c45c289cd271a374c9a69145179247f46ef80ef238a32648ed4f47a4b24cd4736912125164a5c9c692ef204631c47a382a724e92fc689093131efe484a900d12119ea4cd490093131efe484a900ccf5266a44849008df71efe484a900d2591d3a19e44618cf5266a480481c8f7908ce2fc499a520192a23e1c7b88c611cda44849458e031d2a37445e9926321d64804906917522fe09840dc905522423a545d191bf22423a545f68be71892311c94b8a131ef24a3c7488e7306ea2bf472b8db1238645cc9c691cf1b6a485c55e808f1ae63d0c6f68fa10bfa3ba47cb9237177e14949c450559f5a3dfc93f4e9da4b23dc47369121251640d4648901f1e9a3e9c8d08c11262637dc8598d9f21622f4c93191fd01de3ffc67a927f26693ffe6308f811ef63ffc8e24cc59f7e45ca6e3c48b1b1544868908dc72452331475e8c07271a3a745c29248a2433cdc662912119c644d472b8dc724523af482a8a131f2245cc9c68a5d1e2e3c7c2698c07249236d47378d7308be41426e3ccc51d7a4a3c82a8a131f2239142a98dc722c245cc3f48cb31cae46c46938ee0998b338c6628f9122e6297472b8f16998b415450991211fae04f43318cc5270633148908cef1eee3bbc9468bed17ce3e4482a9121166649fc8cc8bb11e9a363c808868926fa414c6d381271c6e40049144eef9dde3d1493c4eef9e9a49fa9c1d253266a4e0c8078dc72452422c7778c071c46408c750933d13de3a0c85190a111fa42026e3cf9120aa39148005303a452301c9814f4599c641547a29229180e371c62e938c998b3b3c00987eb1d72338c82a8a13224232f4910877b19b23c1c65b8f450166441c9148cc51dde48b47af8d7306463022777cf372452301c61a9253266a4e0c9818e23226a408c6ab87b5100e3e0282ad121252e338c82a8ebd1f223bbc7c3920f24f23d3493f9253266a403c8a68cbd224a1dec2b584031d9e004c78380b30c0e30d49c18d570e463aea8a6d121241e49e47a69011192240d47c88ce318f2453460d840320aa3af46199121241e49e47a6927f24a6403c99a8eef1f0e3e4494b87a727063c5475d514da34242cc3fb88f921614e0e62e938c9d77396c6d98ffd1d92301c4038ea124523fd46ab86232279483e7c890551d7a4a5c6189387241e3aec7a68da7252a1fac2018ecf1e32004c4619383229a3bbc7c890551d7a4a5c9078ebb1e9a369c94a88c3270638ac20182cb1f0e32942c192211eee46746238c4b244a1dd493b8d570e46201c8a790091cb239c485e514fa29e3cb28cecebd270630c499a8d6f233a1dd493b8d570e46201c7fe8c5d271945368cc914d270638dc1658ce317ce33bc6c78b33244e311462387a70b0e3f82913d2271eed453699a8d6f1b1e3bd4599914d1eee1e9c2c391c7039a04cc6b6514d9c6e0b2c6719227a65a32dc28992ad220d3aee94b90551d7a4e1c461927f266a35bc6c54eef9e6e) (q (ReplayFast.packedGroup 6 0x3a848138d4b227940fe3fb90b0a367430c74a4ff1a4b2301c6728c5b20363e1c33c8ff11d26407c7d38e191c7a46cc6038e931f0e19e4387878725e21a5c7ab91df207e3ddc4de870f197d46ce7b7900518ba3e3452e8f571b1a40347bb91b319ca33c43f590c5180e3cdc64990391fae00342018f4b0fd636347c38679203e3d3462e8e9319ca34dc6a68d4f207640746bb8e6305da3834977910724ae47d492192351d7a330c47d8d8b186a2ee477888d10bbe49bc7bd90b123aa2eec31e917921c9431686292f2a367395c8d94ff1a4b2301c62d8f870cf23fc46038f870cf23adc4de91211a0231446728e412186393c7718db51d7a3a547208ce51dca1dec2899193235d3fc67b7901f1f4e3fc40e98f8ca18b351c6a28da2a01b31048064d8d9cc236348c78c7f092a4bca8efd1df231d40fe7a4903f1d793fc66038ce51c7a3e1c33c901f1e9a3bec7b78e6119e240147c68eb125064bcc75087eb1fae3b3c006936d237631747f890c5224236d49088ee2a18b3af465e85b12189465e3bd8ebd197a144c8cb4ff1980e3e1c33c8f571eee310464787a7231e2a0493e4e4f9c9e19447f887e91fae44648b34d019a02492c5378b671fea3cd2925cce51c8233c47828c8d197d444e8b3800ca4af301c7c3867924ae444a65fce191c8233943bd91af26b632fc9254f05801a3c147eb911922cd3c166958f049a03339474a90c3937a38647208cf119e61d2c59987eb1fae38ac6eb893d001a430c6808da9197621946168d2d1c0e34b46958b33044632dc64e8527076e29c488791110a66074c6908d2719e6100c7a58d770b3a1e5c81291e51ec9381e3f58cf303a626f428a833f247a3e347528f6f1c0e4bec5b08f331d0643d274acc071f0e19e493e9257a03e3d3292ad1211d021d2c32892551b1d42ce29a90b29be7393c6f950b3a00a4bc49485255a4aa3b8a62dcc5b2166495a7bfcc3b18c2439a62dcce51e4e36548744c2f985e2f4c6e88c5b242d42ce6038f870cf23d5c7c150059ede4a4292bd259180e3e1c33c92571dae407c7d35257980e3e1c33c92571e4e3f5c993927d203e3d32762d2911d8a402a5dccc351ba23dbc9488c5d1f020d6c2328ca31c0a38348738bb923e9495e60392591f0e19e480f8fa6a4fb301c7c386791eae49f492b4c93980e324a81cd039180f3de4890c4671c07380c9149121180e4014859927f1efe37fc61d8e951bc24e32859d121266a42cc9458e0b1efe406c8028e032452301c99a90b31e922f8c63c856b197a2f9484591211bce444c5d68fb7252e35cc70190052452301c6f0938c9ae742c46b981e70ad632f4701908b0646117c2fe924520ca159c409903d232246e46968cc89ae735cc7c3867913ea3da2945d2591c0648a48028c0721663184890928b1ef62e14924938c9c1740146308e032452301c61d8e0b1ef540167019229180e448475e8c35200a49fc7bf8dff1fd23a52802d259200a2f8c5f2933521663af470192532606403c8038c352452301c8459121203642c48088fa722e649e47468bfd1d7a4cd497a8e032452301c3d3938d18ba36ca97ad2971426406c80290b324a6403c8038c351c0648a4603912119ca4bd497c8eb722e619e47468f871ba6492462e8e231f023dec8118ea106b6201c99e859d25d2355c7418bcd13de46d46698e3f25cd334e6698e0122252ff66e98e092492317463c8e231f023dec65e856b1bce408c750835b22264cf49748e0117fa32468da9078a02337fc0f18faca00b4cd48598ebd186a380c9148c0722423dfc8b98dff1f5a3a341688c5d1f0142ce70192290f6a1adc81150079d7a380c9148c07266a45cc7468c5d1c46408c70287b52405484672992109c073cdc92c8e03200e49e47a691a1216640148088c91206a44847d3913522924a5c8b9938d19b63af461792131d264c4c62e90b523ce3dec8588e5711ae1eac39189f51aae49344f0913d0e9643da909cf3724b24484701900724f23e9c66d8ebd185e4e348088c91206a3d3489a9149252e484c3288d731b9a311447d933520464c4c62e8e5b08ca3e02909d25919b63af49c68e03200e49e47a691a121664044648903522423e9c8a492972626317485a90b12426395c99a8ef51cf236ca6e6d1a121663a043a58dcd249a27d48584cdb9c06401c93c9149252e49648908fa718764c4c7a692bf1cb6484c99a5007a71a401c66d8e4122021f7467291bb117e144c73592a31cc632342f3884b22c21e2c328874b1d0240148a492972122317463f8e4b1f2a3a3c6918c45266a396c81184651d9218f487f4d23a2e6452494b91211a462e949c893351cb6408c7b08f211d0a04544578e791f2e426c8135101a4b2401c8b086510e96401466d9149252e44849c691011bda392c848920b191a2e2c6b48d81198a314c890939124fe42d47bf4c5398a6490c47d8d731f0e19e475b931323cd4406802938d22e63b2c880900722c219443a58e811c82336c6789149252e44846728f711d5e4e548818c7f1a5a448c7418e171baa335c61a8c5d205e45a4463812b1ce945a68b48ba527224cd472d902308ca3e049898c591efe3adc7089280a2d333947208f95000e40f48dd88bf085a45a2817d38d18ba401c61a91610f1619443a58e81200a390466d9149252e448400687e9205e3e547318ba52722) (ReplayFast.packedGroup 6 0x4a548618def23d6398c6159257125e424a69dcf6f263a360c9524e6198f232fc9168d631aba4a9433c8ebd197a39847b7901f1e9a34ec8708b930fd636ec8f94d3b997e19e480f8f4d1d7a34ec861927b26fa33d48f64e6198f232f475e8cbf245a3fc46b18d5d254a19e47308cbf1ac6357495289bd197e19e49528e45197a3af46758ee50ef615ac3038513235e3d6c9ad84031cc633046618f1926fa3b648614e61a03e3d347308e891bbe398c9b892571c8624bc88d88071f1a409c52e931ea23732f475e8c312236328c87e89511bde3c248618e792691398665f8679203e3d34730922d1ac635748f68dde9b0732fc33c901f1e9a3dbc6758c3f1b06495c721892f26d23f5c7678e2b127a004c8498e630d96413c8ef9331223a401464c92ef1945360e61f8df91856360c99391c89f7f39146758e57235d4a567eb87e908063c643f58e45252a3efa8f5cc3f201e360c8f591c8a17733ac72b91ae985726b46155093a12648ac85d51eb846a4d926d2c9bd245a36947c68fd70fd204f449e8cbd1c8a29748f5877b0ad64d6c7ad8cc1268e42628f5cfd70fd21fac8f59151222136967228ceb0ef646ba6ddce6326e236ec92b51f3a01e30c465f867926fa47cc8618ea10596369480b823520a6495a8f6cebd19d64dc492b892f26d23b3c00991ed19b2463a6efcebd186247cc651823518be472496d8ddf1b16399c87a5371a6e230aa63cccbf245a358c6ae86791eee30f463c901f1e9a42e47448c7f18c2070c7a48c8f264d31fe9008c7f1d7942e663c92a521723dc480d8ce3197e48b46b18d5d1eee19e480f8f4d187a395c81f92571836390c7eb8f1f127a04f426992ab1f923c149878c39194542e665f8679203e3d349168d631aba3ddc75e92ab18ff30f48f98ca318fe08d485c92db179a362a85cd01d2172317c8e491c7028a4c128f9c13312a2471a63ccf77254a31e475e9315137a32fc33c901f1e9a3af49168d631aba30f462191f31ba631949a690eb182645bc6288ebd038638b28f9ccbf0cf2407c7a68ebd038647ca94acce31c8a386494a87eb1fae1fa47264f77997e19e47ab8f769c5b374c93f8cbf0cf238b46e98c3d203649fc8d08e73254a338c75e82cb252a1fac2018f4b25563cbc6c28e59177640fc7fc8ddf0926495c20a9255221e34846eb4e2da18637bc7168dc71b0947ce61e901b25563cbc5dd91f31ba246ca63cd22d137a32fc33c901f1a763d3463c5315997e19e45e79314a5bf2f3c61892df1b1641642459031236534ee6718e451c324a543f584031fae3c643f48e4d1f7f443c46b8fbf1a7539367268d2b1abe368c724911098f332fc6b18d5d0cf231e48618c071c5a362a7f8ccbf0cf23fc480f8fa70d56338c7448c9f193a395c78b91090fd534ee69d91109fe33fc465f8679203e48847d34ff1997e19e47f8901f242e3e9a993c2351945485e64e8c9f242e4c9c88487eaa42f338c7b78b4d242e32fc33c901f1e9a46845a6922d226a37146c78f76a42f3af48028db5242e3e347828ded1c1a074c80e8fd51a5a1bfc8fd4d8f9b1e38dc8cf8c4d218537166188cbf0cf2407c7a691a11b8a44549328c8917a243646514ff1993e32747f88ce31c8a395c9af91090fd547ce75e9263230640e48f94ff1997e19e480f8fa6a68f391c3a589bd268d4de66958e4d1c8e1d2c3dd93789b1f406c82c903f1b1d48b6916901b197e19e47f88c5b203e3d3495f8e932166363461d8f2b1d7a32147018f0f24ae401462e900d20fe31e295fccbf0cf2407c7a68ff1257e3d5c7538f82a57f468472e92569d4f32f475352f1a42e46ca9bcc6f326f1316e7f8901b197e19e462d8e93203e42cc3c392f118763d349488c5d23be403495f8c791d7a321470192e124ad316e7f88c5b227e32fc33c8ce52566390492b8e5d9cba48fa720ce4120920bb41d3874b001a2e2c6db90849c0727d457e91b2a27f32fc33c8f571f05301e79b8c07227d42e679b901d245208d485c4d85a07236127d2ce031f4943ae81c90eaa26b301c89a8f36a12f425c92c52e1a5c23cda906d0392419481e81c9206a3fb40e48fe4f05a2423b8a65fcc071f0d3e9e7d39258a45b301c9165027a242409a8d9d039192642c2861cf0d1e6d435681c8c9321a93c3e7878f36a07f324c81c88f9207d4a9660392591f0e19e480f8fa69fe349646038c5b19e23e1c33c8ce51fe23a249529259180e3fc47448ce518b63e1c33c90c3203e1c3c7d38cbf2365430e6038e891f0e19e475b90c319ca39046788f05191a32fa861cc0720363e1c33c8f571eee324c81c8ce52186495c47c87f721614a967b7901f1f4e386471e92a51d2636347ab90051f1a315452e92830fd6100c76780131a6e3d2c7498efb1d1644f475e8ba72042441c862901c9a6f34dc7bb91210ef63a4c70c8cb7265a441c05990f9204e3514391901d1ffa4bbc61a8ebca54b3cdc6038e3d18b63e1c33c901f1e9a3bec7b78e611d1233949528f0d200a31547c68a5d25063ac43f58fd725e63a8449e800d26da46ec7318e6b2076412468b919724ae463c99d8d8b0bbe1bec9968e5921c540ee6728c071f0e19e47ab8f771882398c71e8e1919e234b46d48da3220e38c4660927d15022ccc833918f1d024cc43d38f25192e3ff269bcc410f4e3ff2862cd4521f144f68908465100e))) (q (ReplayFast.packedGroup 6 0x119c99a8f8b245148567d9921f26ba297416592151b7940f69b6800d207a3f5c65a90c8a37732f46788ce50fd63f5c78f8ecf001a004c8dd92851e0e433c5318d0ca223339471e8cf11c3200c48d791110fd5310e62192a51ee23b2c79a8e351d2632fc6b18d5d19e238f46748e19186a33cc65e877b1fea297465a932d1fde1fac05983c70882409c8858d89100e30b43918ffc99e730d47658e351d26406c65f8d631aba33c471e8ce91c3248b47488f7719e632fc33c901f1e9a38f45e58d2b196a1fac9198d890f4e416494f8d8a99e746cc6798b331a56074c52e8cb50fd6100c7eb8f1f246624f46c487a7220e30b47fe913d201e4a4268ac0311a2944467eb800d250a44446948e511b45441e6d48da3220e35147e289ff1ac133ce7bb87f724ad34ae7fa8f349d9738d465f8d631aba3b2c0188d2b1d2619e46788e3d19d238649168cf31a063fd2679ce9519e62ccc3f584031fae3c7c91992a71b52368c8d38f19127a463c86791071c423c146a58d4f19823f148418b431f4a430a765c6f3006234ac71e8ce90ad632f43bd91af0fd63b2c8829233254e469c8e687f09c6b32fc6b18d5d0cf2407c7a68e351c7a33a4018927d0fd63f5c78f92a7001a4a14867527da35e33cc3bd927c9c6b38d48618f35197e358c6ae8ce91c7a33c470c922d1fea074c52e8cb51d621fac7eb8ecf222224f40068d2d237636a46d19197218238c47298e9519823f6c7828b3320ce36245a189bb1f4b3e9469f90da9c6b38d41658e9b00194d5637980310ad61dec9aa4e619c7a398290ec591092a4872621ccbf0cf2407c89a8fa71e4e1aac7eb8e57243d48b665f8679245a310c7f88f831d26319c84b901f1e9a40146fb8c37238a30046088d8b24fe2fe45fb8bfb21d637dc61b91c5182249ec7798c55269a2c947d68c5721da43cc649934ea1e72f748794c559822410c0a28c551f5943ae75e8c65269a43ac906917517ce37a430d8c571b3e46f47d64de997ce2fdc30d8de898ab31548735005a00a32fc33c8c671f063a4c7f88df7186e407c7a68c01212e362c153900b1d324a42633d22d22693e0e7c18c672342353480d8cbf245a358c6ae8ff10a6a36d48fe92f09f074014633d1a12036353465f922d1ac635747f88c671f0614d472b8db525e23c14706856b1fbe37cc75286bb1f193e0e7c191a118ce32fc7f8922d1ac635746178e8919ce1d2c1d393791cc633e46dc9084a6f34de465f8679212e33d479a4c2fa03630bc6a691a11c8e319c6738cbf0cf23fc49168d631aba310c72b874b26f23d5c5e98e631f3e365475f8c2921912f4e61b8c111bee367c8d98bd3181e460a633d01b1fe23ddc1ba826523654bc661b8df71b3e4bc28c1d18321e2319c87551a1997e19e480f8f4d23423fc472e9256985f353480d8cbf245a358c6ae8ff1185e353465f8ff1245a358c6ae8c43197e19e480f8f4d186e37dc60890fd21e208d48e28c01028a362c5ea8f7e985f14d461750859c8e42126f9c74b1be60c8c9545085a10a3fb43f49344985f30dc6fb8d9f185e46ca6a6d01b197e3fc49168d631aba30dc6fb8d4d216a46cc29a8d9e9a9b35347b792909a9b406c7f88cbf245a358c6ae8c371bee30446218d4d17662bf492b8c3718223af46fb90fd21ea317a6a6d1b313ea495c9bc8f351a9a481c6fb9291225647ac5fc91f09a9b3af487e8cf518bf43c48e28c5f1a99481e1328375236547f67828e0d1fbe407287accf526f23cd2878cc4f244643c25f3cbe717f643c470690f4a4c730dc6fb8c1124c647f490380ef21de14d47ff4f839f06339c64f8c9d21d244ec3f14f83997e19e47f88f571f053fc69168ff118f24a946518c3d197e358c6ae8d83197e19e480f8f4d1ac635747498e451f7e39146758e931792495c4978ddd1c5626f49ae4fbf9f7e30fc7a54d839ede4c746c14c3d9946406c65f922d18f2358c6ae92a51fe23a4c6218f77262a30f465f8679203e3d3490091c9238e37ac6f78e6b2186338c61e92012392376c6f591c725b64b7c6c592d900463532671cce305964ccc3f58fd908054da64978e2b26d13d2e2018f4b1e321fac65f8679203e3d346758df924ae24bc7158e632392471c6f78e6b21860b2c9564df99bf230ac8e44fbf937a3efa6eecc311cc61b2c8e491c725b637740998d8b1e164b8c8ad4fd99e323d2c956d2ad1fb2441a6a6c14521cd328e65f922d18f2358c6ae92a51fe23a4c33c8ebd186249ec6518cbf1ac635747228d4d1d26391475e927b1862338c65f8679203e430c7a682cb2402414c8e392571cd6395c60a87eb08063f5c4de874b272e3d2c49e8fc51bae443c8838d211aed35366a68f769947407c7a690c31c6e35347bb920125b647248e38d8b028a04cc5e692d91946322c9825093a02e24bc715cfd71d9e38ac49e80132125353665e8e931d7a49ec6188ce31c3232fc33c901f21863d341658bc924ae405c49787eb08063f5c7678e2b1e323d2c49e80132126398c8e38e6b255a441c6bb8d4d222239246a38d7498f331e469d8f6f193e32747ea91090fd53f56671931d1fa934ee7228c9f193a398488487ea9cc31aac671933298f332fc33c901f1f4d3fc69168cbf1fe2358c9528d5d18f2398469d89bd197e36949168d631aba32fc33c901f1e9a391467590bb1fae3b3c715893d0026) (q (ReplayFast.packedGroup 5 0x3c2473788bb00da4c049b2931d26d239fc92b8e811c0241e270cc77b0ad638f46748e19245a3a9c8dd8ed324ae32d48d7923d1c02028474489bb20f131967bb8e3d19d248b475e8c651d22406c4f19249038631047958e6f1af6323c8119365231e4c745098e57207e39fc47e92569ee3310c95291351ee24dcc6198e93245a31444f18c5d186a3e04403932d204d30ce65f867926e63ddc6198e93245a38246e989e3249231747c08e231ef640341ad8e951666477c220921d2436381499e90c32406439c6fa8bcd19214cb60598cbd1c7a33a43bd932d19c229746878222a3bf48f48ef8a5d03a632d4807913d08054dce62893731eee4db474a5365a6ca403a9b9ce3d19d238643bd856b237632d49b99113256d4db69168c5113c63174711900d26da00347eb8cb522254db671e936d250a2a04750900f23bd40364dd900c9887310c81e8ce5226a3c9c7eb8e6099cb32fc33c901f1f4d40f69528cbf1ac6357475e903d19ca38f465f8679203e3d346788d031e6a1dec7fa856b197a3a4c672922d0fd63b3c009923319f23c1c6c48e6305da02cc3538cf724ae409c6c580a106563c927faccb51fe940f665f8d631aba40f475e53699c7a0bb49b44d038ef615ac65e8d0300621bcc68a93551cfe100c76789552262004c9b391dc99e333c40188f7719ca48b480d903f18363b143f5929125f64a9c7524cf19eee3a4c71e8cf119ca38649168e9120363d2481f8e8924ae306c7628b330fd63f5c78f929125f624f47528d47220d40f671e8e19207a15ac3bd91111e6a46ec65a8ff4a07b3ddc80d903f24ae2ccc888903d203632fc33c901f1e9a3ddc620903f24ae070c98a922d1cc62a047978d89177626ec97d911d23663f2c8788d8b192e44845e78a59116e2fac5f08be917da31846208e251fa23e4c5dd8e151dc63d642a690b11e262edc21885b921ba46347dc4f939f26379452c88b717d62f845f48bed1fa22eec99b8bb7200629645f48be117d63e4c72b8fd117764cdc5da8bcf253e2edc6058c051cb2379471f8bed1d0244cc72b8e3f19e23adc7c38f7908ce396c99a4eb78cf23adc70c8dbd001a1f747eb921f26ba29741658dd51a26459a899cf130a9a1d1c56291330cf23adc79b81a1166e39fc7448f489e6f3cdc6e88bcf1c3248547d9921f26ba39941658e891bc23f3478686791f0e3de47c88466a42b386471f8cf1242a1fac7eb893d001a3f1485f8cb91b5236fc6969219203948569ae8e891e91400e79290030a9a1d1c89986791d6e386452c8bcf253e2fb47e88e591cae38fc678921519f61d2c9984cfb966e068467d9330a42b48543a589ff1dc6) (ReplayFast.packedGroup 4 0x6218cbf186e48b46ff901b1eee46cc7018d9e9eef310c65f8c37245a37fc7bb8e031a0e30047d68bb32086437c91192629eef32fc093922c997f32fc7bb8d631aba406c75e91b3245a310c6ff8e031876367a75ecebd245a310c74890df1c0630ec7958afd2016495c76290d29d7b3af4701cc43018648b275ecebd1886406c65f86791c06321497092569eef3ddc621901b04ca0dd48d94c43a45a310c7d38ceb189e32f27d3ccbf0cf2407c7d34cbd997a48845ec8dfb187e32fc33c901f1e9a37e47a58e4324ad37ee6758cbd17b23af461f8cbf0cf2407c7a6922d1bf6341c6008df91b16495c8e9901726ca0b2c30d90c299d748b4093922117b232fc33c901f1e9a33ac9168dfb187e47246fc8e6324ae390c4978e2b263a42ea910d22117b1313e01681d126c92f669168f77024e2f6265eccbd189e48b40938ceb186248b46fd8cbf0cf249ec8e490c31cc6407c71b82cb1e9a2f248499256997b313c151922d0d56234c65e8127186248b46fd8cbf0cf249ec8e490c31cc638dc8094c4fa45a3ddc0938bd9a45a32fc33c8bd9203e3d32911d22d2446313c9488dc921a9310e6218f71254a44d49168ebd1c1231446328ed7265a409c70c8e93245a1dec2b58e3d19d238244f19249139a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40000002200040080045000000000020440000000040400000400000200 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40000002200040080045000000000020440000000040400000400000200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have b56 : plus l z d 56 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 56 = true ↔ _s 55 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 55 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j14.mpr trivial)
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
  exact peel_all [9,34,58,66,102,106,113,156,158,162,175,186,201,205,234] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b29,b33,b51,b53,b56,b78,b79,b81,b87,b93,b100,b102,b117]) rfl
