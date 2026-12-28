import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 124807791796355)) (leaf 645)) (.fork (leaf 4489697) (leaf 43085619283))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 58039191)) (leaf 112713566560333)) (.fork (leaf 52212482138) (leaf 4538829)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 62126769446957)) (leaf 4260161)) (.fork (leaf 70926889607261) (leaf 437737251523))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 657)) (leaf 5218911)) (.fork (leaf 665) (leaf 132504104607917))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 140202833862863)) (leaf 4522397)) (.fork (leaf 44535388905489) (leaf 4227345))) (.fork (.fork (.fork (leaf 54696447) (leaf 118207768879239)) (leaf 463241732871)) (.fork (leaf 861672762837928402911926845516) (leaf 4538781)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 58384737)) (leaf 96214716899343)) (.fork (leaf 693292364427837485998026178580) (leaf 41743278143))) (.fork (.fork (leaf 4456959) (leaf 4325717)) (.fork (leaf 4309317) (leaf 53331750363153))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 45099130993)) (leaf 4391267)) (.fork (leaf 53205321) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 4506057)) (leaf 69827243728959)) (.fork (leaf 1188499817268455153417153937504) (leaf 4243797)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 44535522664463)) (leaf 53330676293649)) (.fork (leaf 35737416622125) (leaf 463107498759))) (.fork (.fork (leaf 122) (leaf 440690401997)) (.fork (leaf 123709622493385) (leaf 4391293))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 123709085556937)) (leaf 4407783)) (.fork (leaf 99509896388629) (leaf 112711552966797))) (.fork (.fork (.fork (leaf 57285435) (leaf 140200551833759)) (leaf 24740957888517)) (.fork (leaf 55530505150469) (leaf 475188568873)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 4260209)) (leaf 56892171)) (.fork (leaf 136904298930329) (leaf 56335047))) (.fork (.fork (leaf 140202833862871) (leaf 698225385127853240133640929290)) (.fork (leaf 139100905971885) (leaf 4506059))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 35736342749209)) (leaf 99509627953173)) (.fork (leaf 4276503) (leaf 4473289))) (.fork (.fork (.fork (leaf 4538837) (leaf 66524279119897)) (leaf 871577492225609516479488393296)) (.fork (leaf 4407711) (leaf 1134023806189564056888371396682)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 53331750395921)) (leaf 4358525)) (.fork (leaf 53008689) (leaf 97318524526737))) (.fork (.fork (.fork (leaf 4538779) (leaf 62129722695761)) (leaf 4325657)) (.fork (leaf 455456154355) (leaf 127008962797667))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 107212249784323)) (leaf 87420906365063)) (.fork (leaf 4522423) (leaf 478410187567))) (.fork (.fork (.fork (leaf 51809779796) (leaf 99517815234611)) (leaf 58384669)) (.fork (leaf 55073325) (leaf 62129722662957)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 117110136348821)) (leaf 134705544077493)) (.fork (leaf 31339638497305) (leaf 57252663))) (.fork (.fork (leaf 4440533) (leaf 5021748)) (.fork (leaf 434515632827) (leaf 55974555))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 40] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 1257824460501553204927940493436)) (leaf 124808194449539)) (.fork (leaf 4227437) (leaf 4456863))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 125909316690019)) (leaf 4358451)) (.fork (leaf 16079734143533146123) (leaf 452637237995)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 70926084202601)) (leaf 1188499817268446144018875940960)) (.fork (leaf 44535523123217) (leaf 4260119))) (.fork (.fork (leaf 4506083) (leaf 132507191861423)) (.fork (leaf 80814775779332) (leaf 141303956250849))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276549) (leaf 42334217674757)) (leaf 4530727)) (.fork (leaf 137997233119323) (leaf 55530236715013))) (.fork (.fork (.fork (leaf 54352341) (leaf 4555255)) (leaf 122606218076311)) (.fork (leaf 37934560485379) (leaf 455858856691)))) (.fork (.fork (.fork (.fork (leaf 4489629) (leaf 56302275)) (leaf 1153833264669796396540917596242)) (.fork (leaf 4325697) (leaf 96210421866511))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 124805778268291)) (.fork (leaf 58186665) (leaf 51133264076869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(monoC true 20 4 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 40266702889)) (leaf 4506061)) (.fork (leaf 58384665) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 693292363247137775041065943048)) (leaf 70926889394241)) (.fork (leaf 110511187435657) (leaf 51132995575837)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 461630923525)) (leaf 58384685)) (.fork (leaf 99516339658901) (leaf 4391245))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 4243805)) (leaf 62128917192781)) (.fork (leaf 4538821) (leaf 56695539))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 97318390276241)) (leaf 70926620958785)) (.fork (leaf 4391295) (leaf 54483429))) (.fork (.fork (.fork (leaf 58384681) (leaf 437468783299)) (leaf 4522465)) (.fork (leaf 59928820162629) (leaf 141304358969585)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 68727732084829)) (leaf 101717107974313)) (.fork (leaf 4473319) (leaf 53328528777233))) (.fork (.fork (leaf 136901614280873) (leaf 117110136316053)) (.fork (leaf 69825364418591) (leaf 85214097530899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 4 (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 62127843434573)) (leaf 58384717)) (.fork (leaf 469013799703) (leaf 4522461))) (.fork (.fork (.fork (leaf 53598585) (leaf 29139004465157)) (leaf 123710025162911)) (.fork (leaf 100617059360903) (leaf 688339999733882083300511727622)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 139104664461493)) (leaf 4342043)) (.fork (leaf 4325729) (leaf 732911281978507899821858521096))) (.fork (.fork (leaf 4292987) (leaf 68725718491165)) (.fork (leaf 132507057627309) (leaf 92919001391241))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 4358445)) (leaf 35737953542169)) (.fork (leaf 99515801968661) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 54499815)) (leaf 435857973953)) (.fork (leaf 4325725) (leaf 693292364427837482149534138376)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 86322064891931)) (leaf 4456953)) (.fork (leaf 120406926319643) (leaf 62127843418185))) (.fork (.fork (leaf 67626206978075) (leaf 460288582399)) (.fork (leaf 4407759) (leaf 47830836387863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(incC true 25 50 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 4243717)) (leaf 132507192058031)) (.fork (leaf 4473317) (leaf 4276579))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 53332555702301)) (leaf 473980461859)) (.fork (leaf 128107132035209) (leaf 132506252353681)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 4342041)) (leaf 629)) (.fork (leaf 57105189) (leaf 51129237069837))) (.fork (.fork (.fork (leaf 450892194535) (leaf 140204577906811)) (leaf 55827081)) (.fork (leaf 68727329169461) (leaf 137997233135739))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 14844950634499)) (leaf 58006419)) (.fork (leaf 4587981) (leaf 55990941))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 132507057823917)) (leaf 4268551)) (.fork (leaf 130) (leaf 54155709)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 121510330736797)) (leaf 4596271)) (.fork (leaf 57613155) (leaf 120406925860891))) (.fork (.fork (leaf 55614063) (leaf 4227441)) (.fork (leaf 35737416605737) (leaf 441898509007))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [104, 116, 68] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 66528037642341)) (leaf 965653078595662189055595044870)) (.fork (leaf 70927023349823) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 56679153) (leaf 836910939368709853920291733522)) (leaf 1129071441495734758279361364040)) (.fork (leaf 112711552868493) (leaf 432904823479)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 46734412161093)) (leaf 62128917192777)) (.fork (leaf 4235779) (leaf 4440549))) (.fork (.fork (leaf 138003407790235) (leaf 127008828055651)) (.fork (leaf 72019286728707) (leaf 4522393))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 53328528744465)) (leaf 120407194820635)) (.fork (leaf 44) (leaf 139105066262651))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 85218258296859)) (leaf 4243739)) (.fork (leaf 4506055) (leaf 66524816023605)))) (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 113810124972175)) (leaf 452368769771)) (.fork (leaf 58384693) (leaf 55810695))) (.fork (.fork (leaf 4374801) (leaf 57731139051561)) (.fork (leaf 54494462076) (leaf 139105067032699))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 22 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 85222151577731)) (leaf 53778831)) (.fork (leaf 732911281978543932467369525284) (leaf 53746059))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 4555261)) (leaf 4424093)) (.fork (leaf 95117218521101) (leaf 139104933028021)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 16084304263614980227)) (leaf 4276521)) (.fork (leaf 50601672770) (leaf 1138976170883411369896294056012))) (.fork (.fork (.fork (leaf 43756789853) (leaf 53975463)) (leaf 54335955)) (.fork (leaf 473846227747) (leaf 4342045))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 438945358537)) (leaf 4309253)) (.fork (leaf 4334095) (leaf 133))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 633)) (leaf 46440415236)) (.fork (leaf 101716972740661) (leaf 4342021)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 4342101)) (leaf 85214231765019)) (.fork (leaf 66527500738601) (leaf 84122371432583))) (.fork (.fork (leaf 136905372803241) (leaf 18144022437911)) (.fork (leaf 24740152582149) (leaf 478275953455))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(monoC true 9 5 (by decide))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 443375084243)) (leaf 48934106603603)) (.fork (leaf 4358513) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 120406926254107)) (leaf 25839664226311)) (.fork (leaf 931005867408065628105368862776) (leaf 4473299)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 649)) (leaf 469282267927)) (.fork (leaf 68727060930605) (leaf 734096635537178628))) (.fork (.fork (leaf 95111044505613) (leaf 136905641074869)) (.fork (leaf 1129071441495703231432567619656) (leaf 100615985504407))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 72019286745091)) (leaf 1084509830362490931464203714614)) (.fork (leaf 1134023806189555049689116655690) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 4325659) (leaf 70922862534689)) (leaf 767577834835439091427274276886)) (.fork (leaf 55204413) (leaf 96210421899279)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 141304358904033)) (leaf 990414901474535384244131266576)) (.fork (leaf 4374813) (leaf 54319569))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 1208304440598833875863278518376)) (.fork (leaf 96217938911367) (leaf 140203773255855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [28, 16, 64] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 4440477)) (leaf 52229017165851)) (.fork (leaf 51407077454) (leaf 56711925))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 4440525)) (leaf 54122937)) (.fork (leaf 76425118900227) (leaf 47782756376)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 4366867)) (leaf 51944013910)) (.fork (leaf 911196409186092210184164016208) (leaf 136904298930389))) (.fork (.fork (.fork (leaf 48453926946) (leaf 4276581)) (leaf 136904835915977)) (.fork (leaf 35737953558581) (leaf 4309289))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 4211019)) (leaf 1143928535060736335292688089166)) (.fork (leaf 53795217) (leaf 4227433))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 51129505521691)) (leaf 4407803)) (.fork (leaf 4497955) (leaf 460154348287)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 4440501)) (leaf 861672762837928402911926845468)) (.fork (leaf 439213826761) (leaf 26941055115281))) (.fork (.fork (leaf 53017886822) (leaf 53002939)) (.fork (leaf 4309361) (leaf 43891023967))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 8 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 4522453)) (leaf 40669405231)) (.fork (leaf 461496689413) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 132506252353737)) (leaf 89620063739907)) (.fork (leaf 136901614297269) (leaf 123709890863261)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 56875785)) (leaf 114912858317001)) (.fork (leaf 124805644050563) (leaf 51272843340))) (.fork (.fork (leaf 134702591025205) (leaf 57731139264581)) (.fork (leaf 4424161) (leaf 4391297))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 92919001325703)) (leaf 136904298930377)) (.fork (leaf 1247920940039705221736103870584) (leaf 4424081))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 7129)) (leaf 39033669476355)) (.fork (leaf 70926889525345) (leaf 1084492905179650891422031331382)))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 46173003905)) (leaf 4596271)) (.fork (leaf 4358441) (leaf 54628696190))) (.fork (.fork (leaf 120407060602907) (leaf 4522493)) (.fork (leaf 141304358985975) (leaf 58384753))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 139103322218709)) (leaf 57645927)) (.fork (leaf 4292909) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 4424189) (leaf 119311441272983)) (leaf 56138415)) (.fork (leaf 68727597867061) (leaf 99513654517813)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 2163392811492445440261135065858036871672676356)) (leaf 4522491)) (.fork (leaf 1079557465668652625655670014100) (leaf 4571551))) (.fork (.fork (.fork (leaf 4571523) (leaf 138003542139035)) (leaf 141304358985919)) (.fork (leaf 807196751205662006868798095366) (leaf 4211043))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 4374835)) (leaf 45501833335)) (.fork (leaf 1124119076801860423673539772486) (leaf 4522487))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 4292941)) (leaf 732911280207620468745741565960)) (.fork (leaf 48856629288) (leaf 70926084087873)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 125908377215173)) (leaf 111610833232003)) (.fork (leaf 55761537) (leaf 822053845287203942044074016780))) (.fork (.fork (leaf 44964896879) (leaf 14844413698051)) (.fork (leaf 139103053652125) (leaf 16084238292916330507))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(monoC true 17 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 57990033)) (leaf 4440531)) (.fork (leaf 62125695672361) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 470893077275) (leaf 47380054034)) (leaf 470758843163)) (.fork (leaf 70927023611969) (leaf 128108474425541)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 99509359386645)) (leaf 461765157637)) (.fork (leaf 443643552467) (leaf 58384657))) (.fork (.fork (leaf 49796268086) (leaf 99513654550581)) (.fork (leaf 56531679) (leaf 53332555735117))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 114912724066501)) (leaf 439079592649)) (.fork (leaf 48051224604) (leaf 466194883345))) (.fork (.fork (.fork (leaf 56367819) (leaf 123709085573321)) (leaf 4391281)) (.fork (leaf 70926084153425) (leaf 66527500738633)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 812149115899509319876720754696)) (leaf 841863303177095435342177665044)) (.fork (leaf 29138736029701) (leaf 125906229502117))) (.fork (.fork (leaf 107211712913411) (leaf 681)) (.fork (leaf 53331750395977) (leaf 55531042054213))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 136904835670185)) (leaf 464718308107)) (.fork (leaf 623) (leaf 4358465))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 4465183)) (leaf 34637770743823)) (.fork (leaf 56482521) (leaf 58384719)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 136904835915945)) (leaf 110512261111943)) (.fork (leaf 66526426865689) (leaf 817101480593356630685620125706))) (.fork (.fork (.fork (leaf 4424185) (leaf 4555257)) (leaf 53332555735073)) (.fork (leaf 106114751783085) (leaf 4555259))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 4538849)) (leaf 4587989)) (.fork (leaf 57662313) (leaf 44025258081))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 56515293)) (leaf 4522389)) (.fork (leaf 4243835) (leaf 70926621139033)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 53025075)) (leaf 131407143362735)) (.fork (leaf 53332555767837) (leaf 812149115899473287231209766920))) (.fork (.fork (leaf 42682916941) (leaf 26941189365777)) (.fork (leaf 812149115899509316028228730888) (leaf 39058595863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 4 (by decide)),(endC h 38 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 44] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 55630449)) (leaf 35736342749201)) (.fork (leaf 444985893593) (leaf 4571545))) (.fork (.fork (.fork (leaf 4227393) (leaf 34637770743847)) (leaf 139104127393965)) (.fork (leaf 4211023) (leaf 911196409186092210184164016176)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 1247920940039705221737177874552)) (leaf 4399639)) (.fork (leaf 4489725) (leaf 24740957921293))) (.fork (.fork (leaf 57056031) (leaf 1247920940039705221737177612408)) (.fork (leaf 4210967) (leaf 1188499817268455151218130681952))))) (.fork (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 469148033815)) (leaf 45631544647683)) (.fork (leaf 95115071037453) (leaf 4456873))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 458677773053)) (leaf 56351433)) (.fork (leaf 101716973658265) (leaf 1138976170883411369896697168012)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 123710025113807)) (leaf 123709890928845)) (.fork (leaf 1158785629363652716749034520660) (leaf 440556167885))) (.fork (.fork (leaf 7194383321030331514884) (leaf 4506087)) (.fork (leaf 457066963705) (leaf 4358523))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 50064736314)) (leaf 4505993)) (.fork (leaf 54663675) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 54139323) (leaf 4268551)) (leaf 911196409186092209084383756336)) (.fork (leaf 118208171548823) (leaf 827006209981051255601953849358)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 4292973)) (leaf 4588001)) (.fork (leaf 117111747322053) (leaf 70925010083873))) (.fork (.fork (.fork (leaf 55941783) (leaf 33538661785629)) (leaf 113811198828687)) (.fork (leaf 35738356211759) (leaf 123709622395033))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 970595771292620742025836265480)) (leaf 57088803)) (.fork (leaf 58203051) (leaf 140200551833775))) (.fork (.fork (.fork (leaf 4260137) (leaf 455321920243)) (leaf 125909315919971)) (.fork (leaf 583) (leaf 467671458581)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 72018481422339)) (leaf 70927023743073)) (.fork (leaf 127007083520135) (leaf 1178595087880760525202285363292))) (.fork (.fork (leaf 70926889525313) (leaf 742796666782183246296282071052)) (.fork (leaf 55401045) (leaf 127004935774343))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 18 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(incC true 16 32 4 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 35738356146207)) (leaf 54876693)) (.fork (leaf 53330676293661) (leaf 70927023825007))) (.fork (.fork (.fork (leaf 42817151055) (leaf 140203907735783)) (leaf 455590388467)) (.fork (leaf 132505178595533) (leaf 95115071168557)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 4571575)) (leaf 822024830477183337389646970892)) (.fork (leaf 128107132035271) (leaf 4342033))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 827006209390692394298373619726)) (.fork (leaf 80823433846787) (leaf 135805324288227))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 4325753)) (leaf 1005271996146377638875499642902)) (.fork (leaf 4530727) (leaf 442032743119))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 1105924)) (leaf 41877512257)) (.fork (leaf 4506001) (leaf 4465183)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 57219891)) (leaf 42336097181701)) (.fork (leaf 4432411) (leaf 5014111))) (.fork (.fork (leaf 53565813) (leaf 62129722466349)) (.fork (leaf 5014110) (leaf 51132727140421))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 116] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 67, 91, 107, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(monoC true 25 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 911196409186092210183895384112)) (leaf 4497955)) (.fork (leaf 1119166711812874212685653246020) (leaf 4391243))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 53762445)) (leaf 671)) (.fork (leaf 123709622509721) (leaf 59930430972003)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 58219437)) (leaf 121510330736837)) (.fork (leaf 53330676293663) (leaf 4276531))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 56924943)) (leaf 15976151900248694787)) (.fork (leaf 635) (leaf 54712833))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 4243741)) (leaf 443509318355)) (.fork (leaf 647) (leaf 70926889590897))) (.fork (.fork (.fork (leaf 55450203) (leaf 89619258433539)) (leaf 72018749874179)) (.fork (leaf 935920755438411884356153589818) (leaf 1208304440340565946931072008296)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 23641312026627)) (leaf 473443525411)) (.fork (leaf 128106594902153) (leaf 141304224751857))) (.fork (.fork (leaf 4587973) (leaf 139103053717709)) (.fork (leaf 35736342732817) (leaf 101717107974297))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(incC true 28 56 7 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135802505322647) (leaf 61027123585067)) (leaf 55253571)) (.fork (leaf 1010214688548219814063071363096) (leaf 470356140827))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 54843921)) (leaf 136903762026697)) (.fork (leaf 458543538941) (leaf 134702322327605)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 4522395)) (leaf 445254361817)) (.fork (leaf 136905775308983) (leaf 1119166712108022117865006071876))) (.fork (.fork (leaf 55220799) (leaf 56859399)) (.fork (leaf 792339658304644129070137081888) (leaf 136904298930391))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 625)) (leaf 53332555767885)) (.fork (leaf 4243795) (leaf 1193447346517305449837751713954))) (.fork (.fork (.fork (leaf 4587983) (leaf 127005338427527)) (leaf 57269049)) (.fork (leaf 4432411) (leaf 43433863553039)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 4366867)) (leaf 4325755)) (.fork (leaf 114908697059465) (leaf 4260121))) (.fork (.fork (leaf 130307497500845) (leaf 475322802985)) (.fork (leaf 4301323) (leaf 4473337))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [95, 75, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(incC true 26 52 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 14 4 (by decide)),(monoC true 23 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 104] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 4374837)) (leaf 827006209981051255601953816590)) (.fork (leaf 1252872095844639916863203786938) (leaf 4555265))) (.fork (.fork (.fork (leaf 475054334761) (leaf 66528037642313)) (leaf 85218258313243)) (.fork (leaf 437334549187) (leaf 38521659407)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 673482905652448238364382052364)) (leaf 130304007577645)) (.fork (leaf 14844279480323) (leaf 1228113899115955198964373520496))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 585)) (leaf 476799378221)) (.fork (leaf 52883652708) (leaf 29139004497941))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 67626072694811)) (leaf 56171187)) (.fork (leaf 4276505) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 66528305913909)) (leaf 54680061)) (.fork (leaf 56908557) (leaf 26941189365801)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 48934106112023)) (leaf 653)) (.fork (leaf 1005271995260933923337441165334) (leaf 4334095))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 452771472107)) (.fork (leaf 615) (leaf 891386950410734484999266664520))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 29 59 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 140204444672215)) (leaf 98)) (.fork (leaf 141304224751841) (leaf 53401953))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 4309347)) (leaf 53582199)) (.fork (leaf 58399683) (leaf 124808731320451)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 577)) (leaf 4473241)) (.fork (leaf 45636067449) (leaf 132506252353743))) (.fork (.fork (leaf 4391269) (leaf 38655893521)) (.fork (leaf 86322065793051) (leaf 53385567))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 4342039)) (leaf 140202833862815)) (.fork (leaf 64328477483107) (leaf 70926084186217))) (.fork (.fork (.fork (leaf 4456857) (leaf 732911281978543932467369508872)) (leaf 35736342700049)) (.fork (leaf 138003407855771) (leaf 118210990497927)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 68726792429613)) (leaf 250)) (.fork (leaf 464449839883) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 123709622493337) (leaf 4342113)) (.fork (leaf 70926621122649) (leaf 881482221023039860632889884708))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 44] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 1163730740281207899548793618518)) (leaf 1015176725534081272640691126410)) (.fork (leaf 42334217707533) (leaf 47245819920))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 99509896421429)) (leaf 74225826193411)) (.fork (leaf 4538777) (leaf 1247918824308831417896466317432)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 15971647750865510403)) (leaf 4210999)) (.fork (leaf 4374789) (leaf 62129856700463))) (.fork (.fork (.fork (leaf 4342099) (leaf 841863304062557166928214392852)) (leaf 4555191)) (.fork (leaf 4342093) (leaf 72019286777859))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 46574649350)) (leaf 4440573)) (.fork (leaf 136905641205941) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 435992208065) (leaf 87421711769627)) (leaf 4506085)) (.fork (leaf 140204713140347) (leaf 1143923699357457876775989264462)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 4505991)) (leaf 4489675)) (.fork (leaf 132503030833297) (leaf 901291679798411096616602468428))) (.fork (.fork (leaf 17043571204103) (leaf 467805692693)) (.fork (leaf 68726792233005) (leaf 861672761804897222335639683100))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522399) (leaf 53286355050)) (leaf 52822711)) (.fork (leaf 113811198697607) (leaf 18143888236557))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 58384705)) (leaf 44535523156043)) (.fork (leaf 53959077) (leaf 53328528793617)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 55040553)) (leaf 58383297)) (.fork (leaf 53332690018391) (leaf 55417431))) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 55024167)) (.fork (leaf 940910596906454227163330347068) (leaf 673482904471784551806394269704))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 822053844696854088489839919116)) (leaf 464315605771)) (.fork (leaf 140204578660475) (leaf 4522489))) (.fork (.fork (.fork (leaf 476933612333) (leaf 136904835899561)) (leaf 4506089)) (.fork (leaf 458812007165) (leaf 53614971)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 443777786579)) (leaf 599)) (.fork (leaf 4588027) (leaf 43354087511))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4211015)) (.fork (leaf 136905372803303) (leaf 95110776004621))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(incC true 22 44 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(monoC true 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 55237185)) (leaf 29140078370853)) (.fork (leaf 4276601) (leaf 4424141))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 61027123585063)) (leaf 4227333)) (.fork (leaf 631) (leaf 472235418401)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 4424089)) (leaf 114912724066449)) (.fork (leaf 51132995575877) (leaf 64328208916533))) (.fork (.fork (.fork (leaf 53926305) (leaf 473711993635)) (leaf 4506063)) (.fork (leaf 4424149) (leaf 4424137))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 4489713)) (leaf 123710025179351)) (.fork (leaf 96214716899367) (leaf 1188499817268455153417690808416))) (.fork (.fork (.fork (leaf 4227409) (leaf 110512261243017)) (leaf 792339655980340863884071403552)) (.fork (leaf 83022322917507) (leaf 131404458745903)))) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 97318389293101)) (leaf 55958169)) (.fork (leaf 53823291506) (leaf 53188935))) (.fork (.fork (leaf 56122029) (leaf 125907840344261)) (.fork (leaf 4522421) (leaf 70927023743041))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(monoC true 19 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 1143928535577249675704961974350)) (leaf 1247920940039705215139034103928)) (.fork (leaf 822053845287203943693542834188) (leaf 42414448713))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 464584073995)) (leaf 1084509830362490931463398277174)) (.fork (leaf 62127843385361) (leaf 70926889607277)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 30239724216359)) (leaf 123709622509769)) (.fork (leaf 56187573) (leaf 4456929))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 472369652513)) (.fork (leaf 69826572574767) (leaf 42280214599))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 4440571)) (leaf 639)) (.fork (leaf 464852542219) (leaf 39192829977))) (.fork (.fork (.fork (leaf 4309357) (leaf 1188490447982663666200514658400)) (leaf 110510650499207)) (.fork (leaf 101716973494325) (leaf 945862961526514563876414799934)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 62125695688749)) (leaf 55056939)) (.fork (leaf 4456905) (leaf 4456911))) (.fork (.fork (leaf 132503030849709) (leaf 1010224360840251973481186525208)) (.fork (leaf 54303183) (leaf 466060649233))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 57072417)) (leaf 4587977)) (.fork (leaf 47834058006599) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 57629541)) (leaf 140204444672231)) (.fork (leaf 18143888236565) (leaf 54893079)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 96211495673871)) (leaf 87421443301511)) (.fork (leaf 4571549) (leaf 89619526868995))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 4456849)) (leaf 4522391)) (.fork (leaf 437603017411) (leaf 132506252353741))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 87421577420827)) (leaf 136905775440087)) (.fork (leaf 55528894341157) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 42145980485) (leaf 1129071441495734758279226654792)) (leaf 4309293)) (.fork (leaf 58384761) (leaf 679)))) (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 5021876)) (leaf 99513654485013)) (.fork (leaf 123709890896077) (leaf 950815326183454880137596502112))) (.fork (.fork (leaf 118208171532423) (leaf 18143888220177)) (.fork (leaf 822053845287203943693542785036) (leaf 95118293082253))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 127007486189767)) (leaf 139103322218701)) (.fork (leaf 673482905652448238364382035976) (leaf 136903762043081))) (.fork (.fork (.fork (leaf 4292893) (leaf 137997098901595)) (leaf 4227357)) (.fork (leaf 655) (leaf 4407687)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 64328745918563)) (leaf 931005867666333555936184696888)) (.fork (leaf 58022805) (leaf 4342085))) (.fork (.fork (leaf 40132468775) (leaf 48185458718)) (.fork (leaf 54532587) (leaf 4374811))))) (.fork (.fork (.fork (.fork (.fork (leaf 55384659) (leaf 53221707)) (leaf 955748349207967563039883952259)) (.fork (leaf 58384725) (leaf 451160662759))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 1262776220732490710621275799678)) (leaf 35737416605713)) (.fork (leaf 85214231748619) (leaf 42951385169)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 69823216607263)) (leaf 4555235)) (.fork (leaf 123709085556881) (leaf 132506789404873))) (.fork (.fork (leaf 56548065) (leaf 4235779)) (.fork (leaf 62129453998121) (leaf 26))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 15 3 (by decide)),(monoC true 3 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 52642485)) (leaf 68725718556749)) (.fork (leaf 4243837) (leaf 4440451))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 643)) (leaf 136901614280857)) (.fork (leaf 4227405) (leaf 4505987)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 445120127705)) (leaf 1158785629363639204299945443412)) (.fork (leaf 139103322218653) (leaf 470624609051))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 109410601984131)) (leaf 70927023808625)) (.fork (leaf 100615985488007) (leaf 4292929))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 119311307448473)) (leaf 69823350956063)) (.fork (leaf 457201197817) (leaf 127005875364007))) (.fork (.fork (.fork (leaf 4325757) (leaf 4489631)) (leaf 4301323)) (.fork (leaf 46734143692805) (leaf 85218258280459)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 4243781)) (leaf 53942691)) (.fork (leaf 641) (leaf 87421577519247))) (.fork (.fork (leaf 96210421899303) (leaf 69825498701855)) (.fork (leaf 4571527) (leaf 132506789388489))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 76424849481731)) (leaf 70926889607285)) (.fork (leaf 4210971) (leaf 4243789))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 4374849)) (leaf 67626341195803)) (.fork (leaf 85214097530891) (leaf 116008879808643)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 4563499)) (leaf 673482905652376172523805573128)) (.fork (leaf 1143928535577249675705230868558) (leaf 4243757))) (.fork (.fork (leaf 55531042021381) (leaf 4538755)) (.fork (leaf 4309265) (leaf 1025081454921766890906921844766))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 43435608825863)) (leaf 1138976170883411369896697167948)) (.fork (leaf 127008828317795) (leaf 4243813))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 931005867666333557036501762104)) (leaf 822053845287149898848545570828)) (.fork (leaf 57039645) (leaf 53689057392)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 1010224360840251973481320742936)) (leaf 95115071070253)) (.fork (leaf 4243811) (leaf 476665144109))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 96217938927759)) (.fork (leaf 99517413531813) (leaf 451026428647))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 5 (by decide)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 56154801)) (leaf 46732801122309)) (.fork (leaf 92918464454791) (leaf 4374825))) (.fork (.fork (.fork (leaf 455724622579) (leaf 18144022454287)) (leaf 4473301)) (.fork (leaf 105015642808479) (leaf 226)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 457335431929)) (leaf 436126442177)) (.fork (leaf 141304358969569) (leaf 139104127590573))) (.fork (.fork (.fork (leaf 58384741) (leaf 58384767)) (leaf 43488321625)) (.fork (leaf 1267728283084202655529647472768) (leaf 1158785629216065251710269030484))))) (.fork (.fork (.fork (.fork (.fork (leaf 831958574674898568059919335440) (leaf 4227369)) (leaf 62129454227497)) (.fork (leaf 575) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 4260113)) (leaf 55433817)) (.fork (leaf 4358501) (leaf 136905775440055)))) (.fork (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 35736342732825)) (leaf 4571547)) (.fork (leaf 99509359501333) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 31339772813353) (leaf 4456919)) (.fork (leaf 1010224360840251973481320841240) (leaf 762606125262424593148619816980))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(monoC true 19 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(endC h 62 true (by decide))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48, 56, 8, 104] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 1084509830141125496230477217846)) (leaf 911196408632676376074215096368)) (.fork (leaf 4489679) (leaf 56498907))) (.fork (.fork (.fork (leaf 4563499) (leaf 1158785629363652716749034913876)) (leaf 87421577486363)) (.fork (leaf 473577759523) (leaf 112706183602245)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 1049843277800703140339202981928)) (leaf 66526426882133)) (.fork (leaf 96214716899371) (leaf 4555189))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 172)) (.fork (leaf 1119166712108040132263515553860) (leaf 123709085573325))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 141304224686305)) (leaf 46843117578)) (.fork (leaf 4522451) (leaf 58384765))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 871577492225609516479219892256)) (leaf 673482905652448238364382052360)) (.fork (leaf 871577492225609516479488393248) (leaf 57596769)))) (.fork (.fork (.fork (.fork (leaf 673) (leaf 140204310323383)) (leaf 18144022437905)) (.fork (leaf 70927023825015) (leaf 29140078338053))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 55777923)) (.fork (leaf 4456887) (leaf 688339999733990172990103502854))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(monoC true 27 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c125b4cb0704ae09e25b3cb070dfe09e24fcc9f9160d2d96583826916092d8e20f8b0696c303145834b5f92522c1a5aec617160d2d6e1768b0696b31e2c5834b578c8a06fa5aac5ff098e14343708235103e05443e8884f07fa01ba5a9cb1702512d463b88284969f0d542554afd95fa14641634b4d8e9a2c1c5108a1d16112cc619d8a7314de29a459686fd125a14ac4d58b210c562cc423f4b49964a2c7c26787d9122602cc295894916052d2e41d861509c22cf4296840d16962bf45698b3906021074163834b0a32110c12e812d16912d2e15b8385058d2c661c58b1903a92d2625281d4967b205c5698b3c968f094c37d8abf1586206a5a2c1bd15aa2d0e11481d496832b5459fc817167b21f40ea4b3995f225d45248a47048605ec3288afe96772c7c4ef89dd13ae2cec4ee89d7165a09b45448a8d167216da59dc92d15162a4413685b70cc602ca59ccb0b0cc6088459bc913166b14ac4a44b3395ee203c4b189e113be01541d8885b08fe24b439c8397166321dc1e84b2f930a27744eb84050b42009c5934b2d963e0cec05986fd0cc614ac2db894915262cae1108b0b91ba2c2c4d089a310b611fc03f843a96172bdc40780eb0e7201fc42d89a708fd2ca65928b1f1652133c489852b0fb202cc5818949044201fc585847f13a22a341364b0b8c0a133c489852b01661f645854b29963e2c943ec84cf016627544ed8b2784da2a242db4b258c0a2c7e0f18b238f56088446e8b211646268c4d38b1e96472c8c14886c70f560c2c110892d00fe29ac23f4b2381d610ec4078af71342216c5318a6508fe24b42ea830b0d8d2c864d289a9163f258c57b885b163b1ce44074b1b856e0e142064b19894a1d0a58bc4050676040c37289690a96033445d80e310052c4e2028a95151e2c4a58ac8170ae621f43a18b0c9627261401385a1162316dc4e8826c961f0f4423f4b0d87162b340ea4b0b8b6e2c0c549894908fe088403f4b098446015a582c8d716092c1e2e88b058dc60f8a581cb0313a227641368a8b12592c0e2db8a89152209b44e9892c96030fe452286f495ff0fe457486f495fb240457dc89315f325d41954af78c8a151257ac58d09d52bce1fa84ea95e300ac2754aef841613aa576c4eb04f60682575c4eb0ff20682574c4eb06b60682573c53d0b7d2b960f985be95c71a7c2df4ae1875216fa56fc04b0b7d2b764ac85be95b71e8c38f4ad98e5a1c7a56bc6730e3d2b5638f85b908552b4e38f826f08552b4638f80cb08552b3e38f893108552b3638f879108552b2e27581b901a92b26275836b01a92b1e275801301a92b16275898d01a92b0e38f872b06b12b0638f843106b12afe38f80dd06b12af638f880106b12aee16d85be95731e042df4ab7825e16fa55ac8490b7d2ace0f385be95631a442df4aaf873a16fa556c03f0b7d2aae2df802904f12aa62df848b04f12a9e2df814b04f12a961ac80990e3d2a8e1ac85f10e3d2a861ac82b50e3d2a7e2b880d4953b1b3c06a4a9b8836035254cc0d5124a1fda54bc0d505d21fda54ac0d508f21fda549c0d510ae1fda548c0d50a7e1fda547c0d503ea1fda546c0d507561fda545c0d5009a1fda544c0d512b61fda543c0d50e5e0d62542c0d501c20d62541c0d5100a0d62540c6610b7d29fe19c85be94fb1f5c2df4a7b86b2133406a4a79931e0d6253bc34706b129d61ac8135000129ce1ac8851000129c61ac8535000129be1ac81ed000129b61ac8697000129ae1ac83a3000129a61ac80430001299e1ac8953000129961ac86390001298e1ac83150001298608981a094bf14840d04a5d8c46068252dc2ff0341296603581a094af23240d04a5585020682529c7270341294621781a0949f06844cc84ea949b068433c84ea94970d4c0d04a49834209c42754a47834224dc2754a4583421e642754a4387b609e2520c08b04f128fe4758278947b178c13c4a3b854a09e251cc75104f128de0c9842a946b22dc2154a338b6a10aa518c26b085528be389842a945b10ac2a1871e945707ec2154a29834204c43fb4a278342212c3fb4a25834214bc3fb4a23834207a43fb4a21930609e250fc16304f128764408278943715dc13c4a19845a09e250bc6d504f128561ec82789427239c13c4a118bba09e2507c2a104f128363a58278941709e403485be941309e446385be940f170c13c4a0584f209f42df4a0384f21c8c2df4a0184f2035c2df49ff84f21fec2df49fd84f213bc2df49fb84f206942df49f9880e09e24fbc4150fed27d605f87f693e7247c3fb49f18d321fda4f7c9550fed27b631d87f693d70c5c3fb49e98fee1b6406a49e78fee022406a49e58fee23a406a49e38bc21fda4f0c7f70e9e03524efc7f701f603524eec7f70a1603524edc7f706ee03524ecc7f7003a03524ebc7f712f203524eac7f7065e03524e9c7f70f9203524e8c7f7098a03524e7c7f708fa00024e6c7f7027600024e5c7f710b200024e4c279060a16fa4e3c15504f1271643882789387158413c49c1843609e24dfc6bd04f126f61e282789377000446987f6937300042e687f6936f000414587f6936b15d400049b386e200024d8c017000126be000882f06b126b6000851b06b126ae000879b06b126a6000886506b1269e000855306b1269600083b906b1268e000806506b1268600088c306b1) (q (ReplayFast.packedGroup 6 0xfc466d4cfd88b21bd467dc7c507e133e625d8243056e0e141634ce38886338c2b94cf7983e15cc221834b0c2a10742708301102e33743684cf588de2aac0954c7189f231c2637c19918dd32a6654801495fb2bf42d34c2b847a30aa655ccab04cd329e65385da98f331e42524cf3858e1dbc1c2870699e318441aa8200984f2b4456a8c2695ff12ec57f4cd399a620b2677c917130e0b1a623c1d90abe10cc1a887170f260edc2598c47191a0ab435d852b0a460a1461f8b25166133b61428ceb8a461aea674c3550a3d339e238800299cb0fa41b983b499c70b1c41d8ce1870a32d266fc3a701dd337657583f9058e20ec2c5868f19b7116466cc987122d32961d68ca499af1a3c41d4b1998f22b4456a8b1899ab1f441fe4c99993202aa669c6f519a31f143774c8597f63212623cc471855333e21a858103b933361aa8610961b06f4368822901e62c32665c45915ff0fc42c587c515fd319e5d98c6699932fd434e4cbd919a32f260fcc1f058d331e383876e998b03bc3b74cc3855a198a660c15100de12b4127844b0cb1321e64382c6997f12b42254cbd97662c143e78c6699771d8c3534c978cb2325a65cc263124132de34786d0996b10342964c45985608f44b4854b188a0332621cc43117532ce5e5883098ef2bf42d38c7699630ab40a0805b0b0932be0a0805b111d32b6493895c9957264c654c299194f058463ccc7915fa0972652c57d023e112c651c6590df13286202833b055a322e6458584993f185464ec659075a326e2be844a99331f44270881f0c2a1b841d6895d0afa22243c4844b02a21f9c32c802f049e0e840374c97849e01ba64ac38515f6029a649c4d90c79324649f8b070c41323e38b8792991b244c2678453111e322e02d880302821cc427384229913108c0a0805a990f2bac1fc8b1b90762be458d852c988f311c11e4c85950e2b0c56481a6990703cc45a4c81917631fe37280cd0a9625a263ec4e1124d31ee3a184e098f304b441d4c6780e6255c63386b898ef14b441d4c75981a10fa639c07706ca31c62dd8c6f9266080c32483e7185531b64b1885a98d7305c22986e512d2152c06688bb01c61aec0ec85230abe10cc398835109ce1c5c211879302820edc02d81710b0a23ec15680270cc6101448981290a562c0c43b8b0f125a25241108c3f050931a640f87d098cf1d8c1734c6586aa211a631c803035a1cc43f74c5998b2268442d843b1652114c37289690a96033445d80e31005318652683ba98bf204c4fe8294965b2c7c5968663125a2a442db4c5d937a2f7c1938c5b82de27cc11b4c5995ee203c0758b2908a61b944b4854b019a22ec071880298af2c944964c55975a06ea629c6e5100625a4628c0e30a9622ec0664c4f9346268440180e3117603342a589690dca114c5948b49087615a442d8c4d8baa312e531847e989314ac37e826c988f25a42a580cd188b22ec621c0e310052c865fe8283109e2eac0a64b0f93562c3c5904c41972a0a4c3a683b296070cec31583970a56244c37e8663160530fe5348a6f161530f63b18914987706ec40a891d18731a9c2584c3786e60fa261ac2e718671d8c0e84b3194e629bc49689ab13b22c8423f8b3107a22c0c43b8663185e18aa618c94912592cde4e889d30b6e24b43318b36985f244c2954c2d82060cec58f86fd099e198c29584530b6e06544ec8a67125a2c2c592c949044130ae28a8c2b104a061c5924c2b969206541108c2994ce29b45854c278716075443e80f2984b0fe41638af918470adc1c24c2198321bd260fc243056e0e14206852d1075307622c858b07f1306e0ec80ab0fa2207c370895d124e13842b98b3d08860d2c20e83ad0afa112c32c86f9023e0a1260cc9750ca12be657c817a95f72bec04d4c178fb22c9258fc0b3163d2c8e4228b22982b19144464c13812a23d2608c5ed0555303e3ab844c981b03fc4104c0b8a260732604c3810045301e4c0865c980b0cdc3ea4c0389960612600c8a50b3d2ffe12986fa97fb10040584bfb921e18025fcc2cf0eed2fde233812297eb0e4c01a4bf3928a189a5f8c3070f4d2fbe24c815697db21cc2b14beb843a1b025f4c3cb00f52f9e073880897cb13ec0db4be39316199a5f0c3430fb92f7e45585aa97bb097c3854b0589a22c125edc18b16092f664548b0497af16945824bd584b62c125e9c70516092f463228212979f19143594bcd8c8a0efa5e5cb0507c216fa5e4cb05012216fa5e3c50f16092f160e48b0497870df45824bc1866a2c125dfc7d316092ef62648b0497770a345824b07960a1ccc5834bb9960a06d45834bb7960a0d9c5834bb5960a19945834bb3960a1bb42df4bb1960a0fbc2df4baf8c8a01d25d6c8d116092eae2e48b0497530a245824ba78c8a210a5d2c64508ee0d625d1c687160d2e861cc8b06973f00e45834b9d92962c1a5cdc62d160d2e661868b06972f2c1c0128278944328845834b95960e197c13c4b9392222c1a5c8c603160d2e3e1688b06971b1de45834b8b88d22c1a5c4c125160d2e1e0ef8b06970b0e545834b83960a19a45834b81960a0d145834b7f8fbe2c1a5becb0709ae2c125bdcb07115a2c125bccb070b5a2c125bbcb0704c22c125bacb070e1a2c125b9cb0508222c1a5b8cb0701762c125b7cb0712362c125b6cb0705be2c125b5cb0712a2) (ReplayFast.packedGroup 6 0x207c4c28b2f004e2e2437085a10602015c0ff895d13ea249c2db84e115122d041368c770a5a27bc2068afb014e2c6c5cc8d5099bb29d41428a6714da2c2c5388da119ba314441d8cf915da365468b8b409b2b13841808cdd1b2a257409e878f0dc20ae41f9881f0f1a12143e880ab14ea0a1429186bb10063114638834d07862e244fc8d6712d61a3c6cf8a2a98a3257430d86e11b16207c09487d10156148c35d8b169b430b1c53a828514ce36bc6c786bb08b2148c4c380ab122e1f445a2881f116a1b8458cc78912b9367e383845f0edd36ae49d8a75050a2abc5568a091b561fd45598a09149e2d0463b883b0ede14b42068afb014e367c58c8b41155e28240be8c1f172e368258cc73d14722c626d5c4e11b5629d41428615075a15f422586590df2047c2af8aed14da29c4628892d14ce2c2c11089490a5624ec0a48aaf155a2acc5048da914ea0a1430a83ad0afa112c32c86f9023e157c5338a6d161608845388c51125a2524295893b155e2ab45048da5014a0d344018b8d0e62139c2118b9500ae050421e83d300b634546b74da594ea0a1430a83ad0afa112c32c86f9023e29b462887f512762abc5568ab3141236945018a010abe299c5368b0b044229c449689490a5624ec0a48803171a1cc427384230282016c4b5834d111e040c0ff805713ea365a6d2c73d02fa2e346d24da98ede31dc4018b8d0e62139c211814100b636a453a82850dca223c4b4834d0a9627e4066896b11760b140718c270d7622d429187891b2536a60818da89b57029c6d5895d0dc2207c3e880ab0a461aec6d64d9594ea0a146ca8dac9b6329d41428d7f023e291c37c8b1b0cb22d046c34dad94ce29b4585822114e229d41428c51125a25242958aed100636b453a828514ce36a26d7cb3b100636b664081029b572bb43c48927116a0c045a28b39122e0b1c2f989869b532cec180892712ba1b8440f87d10156148c35d8c451b360d326d3c6e1103d36965ca81fe9b4727e41024da192762e340ff4d9f90722c6257dcafb070a0b1a6cec9f912d6117c58c4d9b972a2e2402b8d99887a365e1e98d6e992b32541634d958d76249c2918d9392ba31a605586e118d1314657689d313b2277c5878803060221dc493862b12ba14ac3708d6f103e040c3e886e5015631425a2cb450d1e20ea6c8cb3b10060ab42c2805b0282108c27387310abe047c1424d758c2a0eb42be844b0cb21be457689ad050a047c0ca855f18b21aec29180ab0fa2207c370895d124e0c0459d8d751005363e5238a4915fd36364ea89db1ade040c37289690a96033445d80e31005362e01b849f02b62c3c1cb892c9b1315cc221834b018607dc0b682a7003e166441e87710df20a1432c8b3d1b0f112c270857d0c2a0eb26c2c0eb0876203c42d89a115ed360e05384750a2e357260fcc1f1b032c6c6104d7f94ea2b5468982850696047c37c8659089615f41d68615083a13841808c87167d35f636583ae9af728b45f38b6712d6050c48188190cde35e65ab8b7d0fd535de22c8a23144e291c5248b3915fe17cc13b80a7173a068a6bac731055a35ce2738c89991216126b8cbf312ae29e429c4d6f8676244c37e8663164d314629189690d7631426b6c4cf182e2c7c5934ce1858e338459e4d6b94760dd40774c239672308c1634d6994d231640ca4d6794ea2d1414288b507220bac2ff863f098e023c2864b3595322a5c54a8a8f06762c0c59b887704da2c3c37e8b3512592c065768aeb15f3090c57c8c19160135965ef81210e761eea640c0e31901358e63888029ac311c41b14d5f937e175c3dd4b0994422fb45078b8d08922c226aec427177222f26accbed172a35626adc7690b8a04526acc8111716151a6abcbe3022935565fe8ac3157a32444b38cbb997607426a9cbdf142214940b74d51982623946308a3b0edd353e12185f29a9b06043e188be9a972af455f81f09a93093c44f8659023e112c142857d16960eb26a3c17111f532761aa87f296a30c0465581f702da0a9c00f8599107a2d4437c8b4b19392c6e57483f916360b1a6a2c3af1a871b2c1784c6598ca1fca6a0ccb90f7134fe2298c170b6d321e41d852d190e1032657c423195e0d3268ccbe91a3134f639886590abe34ee37c811e9a73221c69bc3730159321e5768c869a6b2eac42785e6990f321c52286f5058e3064699c38504860ada66ec78919ba22d266cc8170da220ec1638cd90d1d34c65d0899a96872d0c0de4d29897634a2696ca6314de34b2697ca6514e634b66768c589a5711641f88d298b161f145804d2590762b4c69281bc9a4f1e0c4774d25858e261c0ea89171a471a3c1144d218dc203f268fcb1509c1347615c80091495346e40b84e09a331e943ba4c7d8b620c8c63e4d1799f21034296883a98cf171c6334d15911e040a689cad5088631e40ea4d1197fa266a66bc81719ae1b42687c987016d34365158a4b0c32153c0d44c7d957a2afc5608cf518fa1152685cb3d09c1329665282849a13303c3754d078afa1d5410a4cb5996a20ea682c8030e62139a681c0a707f22be42f94c6797aa195c6334d018d7e2eea63ecc370c0d336e28f8355016933765a2883b19ba291467c8cdb081a0c042968c7c99ff2d042704cdd8f1222d45a284bb19ba307c1808c7d968231f266dcaed0dea0b1c41d87c50d1e))) (q (q (ReplayFast.packedGroup 6 0x1dbc1d68b33147215f4444844b0cb225f437c824f023e36442af8a6314ca1cc423f892d09ce2e542ea84230282016c2c2888f055a0d346b7845f171214ac4a485690c3626f46bd896b17de0d8433881af0286121435a806f1932054448183f310c213f4357878f0d0a281c087891503fe24746098c3895ff2bec05587d1103e1b844ae8a4f19f22acc5768301124e138466b8cd90e0e11643b78aff03862bec05587d1103e1b844ae8a4f1a2e34bc5768301124e138459f8da1156633e466b87070ede336422c8aff1006306c2af873109ce108c0a0805b1a5a258c0ca8585055a2cb45cb8a390976090c2f98b69155e2ab45588a0916060d34615888f191a25a42298b230a963134066861b1b621fbc4de8b3d00ae12041788903048a1abc1d78a070eca1eea628c7eb16e606ac5ab84bd05352cf64b98b8117162e345c280a7035a1c5414f85170c8618941708527015a0b8c443819d04ea2c1c1ef4b0395662bec05587d1103e1b844ae8cf9149e345c5768301124e138466b87070ede34bc6d081951836157c650812910061cc427384230282016c2c282ad160621dc66c845915fe34b45318b0f165a2e5c51c8c7107862cf414283910976090c2f98b69171230c46284d2d832a16141568b2d1836157c6508129160621dc5cb8a3916d22ab45048d851652114c0e1888f069a2e2422f8d2d134a30c44b54d2d9a5a26a402a8b0e9a5b2e245568a0912d630c65578a090286121466e890307e61abc3c78a07021e07fa697cafb01561f4440f86e112ba2bb468b8d2f0602249c58a84e0965b268c4d589af13aa276c4b18d6f16162cb42958221151630c2596c9d513b62cb41364d6792061abc5034c4d96522d246c285691899337642f848505720fcc117878f03fe015c4fa89ed13c531162a78484989f12142a7878e9a5f2bec05587d1103e1b844ae8789116a20ec1638d8f08b2261c48b868f16192bee40181d90abe1cc427384230282016c2c28da1032a0ab45578aad15662ac45048aed149e311c57d834d08b22e545c48cf91b1e2bfc180883b1a5e29a44b182850a461aec62780e30c3622ec4de80cd0a9625a437284531b6231146b689e516be33742a380571ace295417a81ef112a1e12697cd2f1a5a07642af8ca102522c0c43b8b0f125a311c1a68b8913f22e5462c8b0b0d7608846c580310a46252430d85ff050a14ac6cc84c715a61434047863f05d622d45a1868f0e0e1dbc0e18057027a1e3c15c83f30f1a1214515845f12d52bee40181d90abe1cc427384230282016c2c28aed055a2bec5578803155a311c1a68b89172a2ac45048a6912c60a1429186bb189e038c30d88bb137a03342a589690dca114c6d88cdd0a8e359c24283f300a2225c3dd4afb98b22cec35d83010062148c2ff8285098e1434047863f05d6349445a4c518bfe131c286808f0c7e0bac45a883b13f22ab45598a0912d61534604845f0bf20b145f2876f014e1c1c14f8cd70d1e13845a18927031e145c4ae86e1103e1f441fe806f18ef360c1618c278cf6046c13185fc9acf27e45568a09013e153266ec9bd13f22ab45588a090f1e0bc41f98245090a0ebc2a686f10f7531164b189bd171227e45ca8aaf155a2ac450488230a8e1e3c17883f3048a12141d7854d0de21eea58bcbe90ac936c621e83d31ad936865578aad15662ac45048aed149e20ec6d08db1029224ec58b8c449b43368466e82c719f20c046b183c31ace1a3c48b8707130e1dbc22c81c315fd2d163d283de988b2ac45388a6d14ce2c2c6c5861b04422abc5568a09172a200c62280e3069a22ec4fc8b89019a152c4b486e502062c0c43b8b0f125a25242958d990a8e027c2a64db194ce05246d8855f14ea0a145568ab314122bb435d852301561f4440f86e112ba1e2445a8803168a1cc427384230282016c6138a75050a1aec29180ab0fa2207c370895d1566249c2708b4118ee1dbc62881c3156629d414286bb0a4602ac3e8881f0dc2257449384e1168231dc3b78c511476344c1a5841d075a15f43aa8a09155a2abc49d8ab114e229b45338b0b180e2c5c6c5861b15f636c42af8a75050a1aec29180ab0fa2207c370895d10061cc427384230282016c2c28759130a2e545768405165e168419d80270602040c6a8888f069a2e2402b843d07a62c9a57dcdb10abe200c39884e70846050402d8b950cfe1fd40a48afb04422a945518dab182236545a08c770ede2e246ce4d95869a30ac44789690206152c58180cd10ee1fbc587892d129214ac2368d990766015c5f58b7517022e2c5c28c610e2a06b460182e10212119405682e3076a06746ae8c090a062fe404b805910820852613c301148e2ce459d82c716360adc0818385111e1c1c1a6876f13f22e244b5845f184d31465a08a4f183d2c5e6d8855f15da04a4401873109ce108c0a0805b0b0a1d6459783010252101419d81031b62157c53a8285155a200c58b87310d76139c2918423015605043e8805b103e223c1a68b8914122ab40a486e112ba249c2708ab3168231dc6ce876e9aa3293c49384e1168231dc3b781c3183d2bee41d8db10abe29d41428a6714da2c2c5388aaf155a2acc5588a0915da304c14f8cdd127619fc6d5861b1006362c398812909ce101458b842306761aec0a081030a46016c0558b950b0a223c3e88759069a) (ReplayFast.packedGroup 6 0x2b0455e8b0d0d6a2a0455481e49a7b33cc37a8a451a7a0fe435a8cf50b162a045fc81e51416337a679cc19184e162c1fc8a3b19e5337e25d8c190fea1bd416383850e0e337a6c7cac3157a05445d68bd7091d337e3b78a1319bd309e1f88ac3157a30643e2858b0cfe0fe45cb8c6117062e840a88bad091d34f60ec855f1a4a116441d8ad316861a3c5e48a8913ca30fc1108a7514e629bc52283f9058e200c2c583850e6212ec38384e711821dbc21185890282065402d8ca118d6161409485b7055a362c2e78b3119b2144401089490c3602842368a7d03762ea438a4cd98e7622440104b0d94ea35a435d80310bfe131c286808f0c7e2a3c6a4830105d620ec57c82b719c21f9c01784e1124e2574370881f0fa202ac0ec855f046a22d4692845915de155417183870a0a2f2454489e5187e2b0c55e8a7314de18243d6847307f205442c58c91175a12ec60c8c0111821bd44018195194231ac09485b71b16173c4bf873b037629f430d4cd795822af435a8a8115c207926a4ca8914ea291c1fc8d690d7600c42ff84c70a1a023c31f8a4910061bd46a48c19116a162c22c8d249a932a3c5468a8b0f120bac4ae83010dc227740ca881f0b6e1f440558c6a9a5f2ff45618abd02662f5c3cf4c9f8b960d426c8ca49148e307a60bcc130dad2c7e58f826c96232f8c1194c51945a2d9c5ba8c50985b2e540808a0f03fd2cae081833b080a04a454c8b2b14ce065454c8a97152a2a3c2298c2d182e2c42595cb3516552c561d3843e9b0f283c5ca87c7074e1cf40ff8d439a860f526bfca75050a35fc08f8a4714921be46c38c1f1681361e6c3865898df038c6374d8393ca07ba59cc6df176e23ba6b6cda1148e2c6c6b681951672360c5698b151b22138464f86f89b072ce44018a47163636840ca8d6d1676360c2c2805b0282108c27387310abe076405587d1103e1b844ae8789116a2c540ea84e110fa185407983ad071615f4567844b1946364259cc803148e2c6c6c481530b960d4438b8793076e36845048ab3155a2bec0a48b39056e0b1c1c28d6d1676360c69784b3069a161402d81410846139c398855f03b202ac3e8881f0dc225743c488b513f220ec6a488031b4235b459d8d83148e2c6c6c481530b960d4438b8793076e06545048ab3155a2bec0a48b39056e0b1c1c28d2f09660d344fc8ad31b221be432c844b0afa0eb430a84e119ae1c1c3b7845f12d535265a1868f0e0e1dbc22f896a9b070ab40ca4d6d948e2c6c2b984430696030c0fb816d054e007c59c82b7058e0e1441d880313ae27746b689e113be2bec6d08aad15da298c5328a6912c611fc49685d5032a0a1422986e512d2152c06688bb01c61aec2918d831a922ac44eb89dd155a362469782ad1ade14ac4a485690c3626f45b98d6d08a61b944b4854b019a22ec07186bb0a4602ac3e8881f0dc225743c488b516ce018c5598b0d16e62d9c3568063155a2acc5588a09137a0c9c0b7823716ae19c42608cd907ee2c541a684e11a7a223a66cc7f512ca317a586cb570ede19c4383868f1619352657f811f1a921be40378659089615f41d6861509c233642f98a69050a047c37c8659089615f41d6861509c2205c43e81d5031e25cc5c68c2695ff157c39884e71a2f2e246574d2f82a6172c1a887170f260edc2598b89069934f630a805b075a05042be8423089634f42734d8394d2258c142880313ae27746d08195148e2c6c4f08a6308fe17544ef8a65125a2ce415b82c7070a20ec57d8d831a5d31de5148a23147a138c2514d79929215a259fc175147a089a697cd6d08a61b944b4854b019a22ec07186bb0a4602ac3e8881f0dc225743c488b516ce24ec0a486ad155e2ab45598ab114122c3458a868f09c21c1c30a876f075a15f422586590df2047c2af873109ce2e54211814100b6161444782ad069a35bc29589490ad2186c4de896b0a9a027c37881ff06da05ba6c1c83b14d2258c142880313ae27746b68da1032a114c37289690a96033445d80e30d76148c05587d1103e1b844ae8789116a06f4042803d16ce2ce415b82c7070a2bec0a48aad156628246c18a6912c60a1440189d713ba35b46d0819508a61b944b4854b019a22ec07186bb0a46291c58d8d8902a6172c1a887170f260edc4f08a6308fe17544ef8a65125a15cc221834b018607dc0b682a7003e2ce457d8149155a2ac45048aed1a5e016c0a0842309ce1cc42af811f1a921be432c844b0afa0eb430a84e119b22cfc2f9818f12e635e44b18b670292117c4b54d79869a12cc1568d6f0a5625242b4861b1af220e408c8c769af32e544b18b6714122bec2448a39137a281c4b9818f145a067c0318d79172a24ec5578a0901f2043c0ff4d79984e01bc3388d789a5f275c4ee8d6d08a62d9c447834d08be25aa6c1c76f016e1c1c4c38cd70d1e17cc2708b430c2a063c4b983ad0afa112c32c86f9049e047c2af873109ce108c0a0805b111e0d344b585f9058a31da613c2c3014e0a7c28b8595184e360a63bc0a700de0a7c28b859518ed2bee6d08c07155e2ab45598ab115522a9c504880315f602ac3e8881f0dc225743c488b5037a0214163883b1a5e345c01e8b691b1206540a985cb06a21c5c3c983b702e223ec57f89d713ba277c4f08d8f165e35b422c812908a6349466c8987050a138405b86151aea)) (q (ReplayFast.packedGroup 6 0x326660680ee966730342814b2f98260e7a62acc070cb52cde603802099bf2f7c11b4cd997e61b72613cc0d0e792c3651687ea9b372f7c4454aff97be12ba598cbdf0afd362e5ef816e98d7293c3b34d8f97ee168a662cbf70e052ece5d980729683293c4bb4b13972a2c4a616cbed1859360e5108d829aef2ff46bb4da397ce368a6a5cbf31a952d365f68b4c99232ff46484d5d982235725d7cbe316712a0e5418bae96af2d9c5ab4c61972e318262fcc0d18bd317650f8c5c95f32be41d84d7397fa288c513834f16c613b2658c1511112207a59ac4710b0d2c4e5f680570472151a697cbab1a5d35be587852b14ea35bc156819499d72fa43ba4ce197d21192640cc810d76200c0ec85230abe33846758b130e62088409484e7166a108c65881949627200c58987311ae61d62689cd130696185420e84e10602321c5a04cf386f6093a66bc823141e356260cc73519e93616115829f1a7931b624a881f0d421b824d3cbf70209312e2ea82910876312c4d389a318d9312e6258d849a8f1c5c3c983b71a8d328600f8b3b854e2c060b68ce383ee32ae65580c30696338c15b8b0108862cec2b949af86961072640c80319022caa58ecb1d0c6620ea58ec8e3163931c631f8c73811e2d462868d89898e358e2ff8c5998b20f0c6b14b4982a62d246c48d9116a12cee6c883009693321c6c44b1d86de16cc58e81390c7e023c28684c70bfe2d245338c59078606cc45d80cd0a9625a4372810316752c7609c863f011e143426385ff18b20f0c0d988bb019a152c4b486e516560c0409c863f011e143426385ff00621aec58e8c73059a060c0e388f108f60c72639c94318e52d260ca8c59078606cc45d80cd0a9625a4372845316920884675880318e20e441e14c5980621aec1c88b1c964b2c9435d852314e60a12592cb2514ca3162592ca7103292c766b4828499d730fc1424a6f94de33ac58e4a6f94de0a1258ecb1d14c6316258eca6d03292bde58e8af69b1b2ca46c6852a96532ca459289af13462d0a594c9ab15f224b25a1c9631615338653a82849ad329d46b44af995f2338406a888506b1338667087f70f9a0352670c00111360d6257ccaf919c200042c9835899c31fdc19880d495f303540b483589a5328345f389f9114e2e1c2a64d2598120b843c187529a93304413a4b0f987e08845398a6f0c56252443b8b0f125934f65578d3d14ea35a435d80310bfe131c286808f0c7e2a3c6a4830105d622d469284591a5219fc1ab87f5127620ec57c82b719c21384493895d0dc2207c3e880ab03b2157c1fe833301fa08d42f98ad316861a3c577855505c60e1c3038887151229a46c28b29187e08845398a6f172a3284692845910762b4c5a1868f156630642c583f9058e0e143838b9515862af43b781c31476287466b8cf314ae331420781511b1e32440538c0107422e3425b890b00dd33163b78ac1157a1ad467a8bf90f7e331434d821499431bd41638803070a1cc438384e7084605040ca805b08a632846358585025216dc1568d8b089e2cc44a4846d15fe1f1c559876e95ff30b45c08aff17162e3438a80a71b362ea4170876f0bce28743d483b3087a186a55cca691b0a2ca453a84530329311e5ce829d096d366e55b8afe99af300c0748c611742054269eca751ad21aec01885ff098e1434047863f151e352418082eb116a349422c8d290cfe24ec41d8af9056e3384270892712ba1b8440f87d101561f9c5698b430d1e2a245398a6f005e34f46018cd71b362fb45ca8c4714ea20ec5698b430d1e29cc53782c710060e14383876f143a065463585b7089e3102623c6f51832162c1fc82c710060e14383876f147628740ca8c6118d62dd42db829300ad34a669483f09b372a3c41d8a751ad21aec01885ff098e1434047863f1a920c0417588b51a4a116457c82b719c21384493895d0dc2207c3e880ab03b21f9c0178cd70abe0fc461f822114e629bc6cd8a75015607642af8c3f044229cc53784bb1276200c39884e7084605040ca805b1942311c2c28129055a362c5988949157214aa6cdc58b07f2291437a88030f8a1cc449d84e7084605040ca805b1942311c2c28129055a362c59889490a562ae65048ab715762ae41a68d9b0c35335e28483f90b16306419686f49a7b34f453a8d690d7600c42ff84c70a1a023c31f8a8f1a920c04175883b15f20adc67087e7005e22d466b8d2508b230642c5850907f1335e19686f49a7b29d46b486bb006217fc263850d011e18fc5478d4906020bac41d8af9056e33843f3802f09c2249c4ae86e1103e1f440558333046a22d4692845915de1e7445781910aaa0b8c1c386070a0a34f466b8b0d184e29d40ec855f1a4a11645e48a8f1512279461f822114e629bc52283f91006162c39884bb09ce23042118141032a016c6508c6b0b0a04a42db82ad1b16173c5988cd91292186c2368a7d0376337c59b8c551535337e5d481510e2a03b407b837e984f1bd460c8c270b16290c1fc4d3d94ea35a435d80310bfe131c286808f0c7e2a3c6a4830105d620ec57c82b719c21f9c01784e1124e2574370881f0fa202ac1998235116a349422c8ad316861a3c577855505c60e1c303850515822af469e8a751ad21aec01885ff151e3524180883b15f20adc67084e1124e2574370881f06662bbc2aa82e30c0e) (ReplayFast.packedGroup 6 0x31de37489c518ed2ec65d88be7093a3532542ca8517c20b2a77fca8517c2047277ecc0f02ed3bee5f88abf04993be64fc8be70d513bde4fc8be712d5310650e8bed18813bd65f780de999328a46644ef39446300c3ed4ef19446300c26a4eef9446300c1a04eed97e20e324e5cbe113961ffa775cbe113961ca2774cb9517da015a773cb9517da0eca772c9f917ce25aa771c9f917ce1532770cb9517da07fa76fcb9517da151a76eca8517c2118a5fdcbfb159213c276dcbb117ce22fa76ccac518061b0a5facac117ea2b2c3884ed795822fd45658264939f2fec4e789389dab015423f885b0c5634c2541cb650aba2a0a5e7cbef157a2f3a5e6cbef157a2f325e8cbef157a2f42769ca0b0d96059c36d4ed19416220c36d4ecf941608c436d4bb3945a11c42ad8bb29d9b28b41aa821917653b2e51687630d722eca5a4c803035a2d242e5867698df200c63781ac993f200c5a48c9e991f0d3464783b7096530ae1a68c2b019a152a661c195198616da69fcd3f0329351e6a381949d930654156833a9d8f065422984ce9d8b09b438a85a108d92c8e13687150dfa2c8a58ec26d0b4204a2668c2c707f2029c37a8cd1163a042c2694b1d8efe2c72687c2c71a1e1dba699cd33058d3b0e163833f05b126be1c5802f0e861f9a653c38b0602329c4d74d3b871600bc653866c98f731ec1c54c8399060e2a639c301092a31cc493804e99530c040178ca9083934861808443135d32b6656830098e331c4175830096a32d4411a8150997f05446718cbe96032c042f482149b1308546908d8896770a1435a8b3b06f634ea650c28500de328444f811e99470a14651811e9d8316dc08186629d7f009c2db4ebd87f2029c2c5876099a7334c1fc4cfb814e1bd467d87609a9f353c0534cab9956150424a4ebb8d421252679c6b500de2cec6794eb98d6a01bc62c897d07f93ade35a897d0155358e6b183330d6933560378cd518b1348e41d8d2303a92bf641d876f15fa14b265bccb710753ad641d803d01093ace43e81d498f331e40ea4eb1805e110c3364eaf805e205c3f34a2b8d9624ac5154a078d96155c5034b578d9611145ab4ead8d960f02755c6cb07a93aa636587949d4f153c30c8a2a9d4b153c07a8b569d47153c1034ea18a9e01c274fc54f04953a762a7821095df04fc3ce8aee95af04fc27b8ad69a0304fc6804e9b827e182a74cc13f13393a5e09f89709d2b04fc2cd4e9388e217f408d4e9188e206c456b49ad88e2236c4d64ba588e21c3c5d24e8f88e215ea746c4710fc13a2e23883789d1311c40164e8788e2100a742c47108113a0e1aa82c902352eee1aa807917753a061aa80bd174939fe1aa872496ff03244058b7e93c703243db89e29b0703241728d829cfb032414d8b569cf703244974e798192187a73bc0c903f1292e47987fd149539d647980c7145539ce4798869140d3186479849118c139c647982249cdf23cc30e4e6d91e60bd2735c4f50d1a372254dc4f509be2a6a734c4f5079e26b2733c4f5031a2e92732c4f511452d061b980191681398e1b9855515dd39861b984610235397e1b983111b9139761b987371359396e1b980d89cb317dc3c68a2a9caf17dc11789e29cab17dc19e4e538bee2152728c5f70bf5393e2fb83bc9c9b17dc24d4e4b8ab20d745254e498ab20bbc5154e478ab200445bf4e458ab215e44f14e438ab2083c6304e418ab2214c6c14e3f8ab220645ab4e3d8ab2262271dc5590e4138e62ac82729c6f15643174e358ab2233a719c71504aa0b52718c715080a11b2717c71512262c8a6bcc92d0c360e5c0ad4c4b925a186c6bc8c4a9c5b1d8c4338aee9c571d8c46a8bba9c531d8c3078ba49c4f1d8c2164c6b849231aa712c99f18d5388e3d08c609c43053c6304e1f8cfe318270ec0db1495386e0d48a4a9c3313cc5254e17884228aa70ac2f916fd384e1068a069c2312245034e0f826e360a706c7851b05382e29b8d829c1315446c14e0782ca278a702c4a913c5380e3a28b569c03141c5ab4dff80c62d5a6fec1c1168137ee17d8aee9bf312345774df78152046a6fac3c7177537ce4a78dc89be300ec6e44def83222a6a6f6c8b3153537ae2d78ba49bd306f445a4de78fa202aa6f2c80709cd378e081833a9bc310140944c2b92d230aa57bc49f15ed34c643b8af787a22bda628cbdf0c22104c00784e49af731446bd4d55980e3552693cbe31a4d319e5f98a2d15ca319a6adcbe31ab5311e6088c469abf2f7c6af4c5b97be316a6b5cc0d1ad52fde60389669a6b2f8c69a4c7d97ee31f25fecbfd1a61377e5fe80049bbb30343454ddb980e01626eccc070641375e5fb82ae9bab2fdc3ad4dd397ee209a6e8cbe31211373e5ef84e49b9b30242f24dcb97f2017a6e4c9e70f5d371e5ef87ba9b8b2fa441f4dc397d2149a6e0cc11096d36fe5e481ba9b7b304438d4dbb97fa1e7a6dccbfd029936de5fe82fc9b6b301c3234db3980e1ef26d6cbe307bd364e5f1808c9b2f301c2584a03980e259a68acbff103536965f983a49b532fcc4ab4d9f97e607c26cecbf3008936565f185e69b572fcc29c49ad935a10e2593cc1112dd354660487ca9b3330442de4c319822034259ecbe3022936c65f182c0989b301c0e54c8d980e1442581cbfd03452cb660883249a5b2fcc1ee4c1b97e623b261ccbf70815)))) (q (q (q (ReplayFast.packedGroup 6 0x11c5cf8c1e9f9b374474f878e9f972a4c5488e289f932b3463d4fc79e8226144ef89dd13ae3c9475f8a9315222a245a18ec518ad3f1658d85729f8736442b94fc18d5a284470887651b153efe5468a8b17493c967188f2516453ef64eb89dd19862c7a7ddcb81177e2d245078f2b87063b82731ca951cc53ee66f18fb914d630bc7188ec111be3caa7dccec71a7e38bc54488df163d3ede7da8ab315f93ed63e381c31b013ece10f88751c62312a7d8ccd51b4e185465683ad1902326c64b4faf99862c7a5aac4fd10c20a0c6cf8c910ed63212660cec71a7e2a2458f4ce399c606bc3388cc098b32d5462c4fa994de33b46c68fa91f1a2c9462b8b4314d63ebc6218c7e9f5f3b1c4de8faf1ea626f45b38b9507a62d7c7d886a312be39bc7208ee70202043c7398a5914953ec65af83d3137a2d9c5ca8dc7112e1d94773813d05e22d5c5038a371cb13ebe58f8a891a7e10f441181211dce0bc46be8dc695eb0c7c6754f559d923d52555cb891dc53eb66778cb6939f2e844e74fa19962335279bcb8b16793ea66408b25185e3ea449d82f119f23aa46be8c4318fe3cdc7638f35196a33fc6568fa1137e34045568f809f4330bc6218c7f1e6a378c6248a891d823e8449d848105e23aa46be8e6f0bd63eb45c68c4318fe30bc6f18c4915123b044ec8b531d8e299c6c689bd1a623eac5568f809f430bc46be81211b8d3ea67d48c2f188631fc79a8ee916e22dcc7d08c7f1e6a3cdc6f18a89189226fc5ca810f0202225c6e386a312be39cc7208a591c953e864118ec09f533b9c79a8c4318fd38ae2928d309a03371c3788bbb97123b8a7d6cc4318fe30bc6f18c4915123b044ec8b531d8e299c79a8d8d1f5a30bc6218c7f1d8e3cdc6388f6919f233bc25d8d4f1bc631245448ec11792369c5528aa11e6a2dd45c08b8517122e2c6378f811c622ea45dd8c1d148a33f40848d011c8638ac6018ba9081e358c7d48fa09c572d445eb81331c562aac1ff8af51ef53eb60908dc7137a34c45568f811f5706247714fa995023c42680ca3b1566331a5ddcba91ed233e465a8cef0976353c5e48aa515422ba45268bd319fa2eec55b8cc717523da46778aa5154234047b5864b0b9e2cdc6018f011392337a6f2cc2f1bca32247d38a8919853e9e7648c489f4b28f47084fa385c22584084829f1ef634dc443819d168a2c1c6a44fa187fe190c7bd4aab9c5613a46a44d019792353c60e828f04562f4c6808bbb1e122aac7814f359bc630bc21e83d31e693e7e6e388971dcd3e7621e83d31f293e6e64d8de71d6e3e5c7bf8cb09f3324ec0a48b891dc2027c7714f979936379c75b800d19613e5675f8c489f233b247c84f939a7e3b1c4e88b1e9f232c8c7c48e2e9f1f37844c28ebf13a22c727c6c9a513523e2e4b18ed49f1327446614c71963231c46d38f879bce32027c2c8391e193e0e2d48c609f03310c6154f7f938a3df65b18dfe9a2718546898d9119fd2d065a083b51b653dee5528aa3021233827bcc3751c3d34ae25d8d2a9eef3acc6414f7595aa3dce63c8eb0939f377c5fe8425139d3dc665a8c4319f230ac0a48d289edf378c7b6cc4318fd29ae5338b2914d626944d48ed49ed73abc56a8eb29ed337a456a8d229ecf299c58c8c711b4e36bc7b2cde71ea13d8e49d84bb1cf630746a7801b1732388a799cba915122c447998f4e9ec32b546f48f5b1a453d7e65b8f5b9e5233ba7aecf41130a277c4ee89d71eba3d6c5354f5d9d9227744eb8f549eb738c47628a891d7d3d66582806d09fa36e27abca2914463cc475b4f559c5e2c8c5448cc29e7328a45118a3d09453d4e4ef89dd1e6e3d4c4eb8a89163e2a444ef8ec71e6e3ce27a9ca6b1a7d3d460ec8ced0abe322c7974f4f975236527a6ccc71a663d0e7a18c249e97275c58f8f4113be277475f8c49161e29ac6518cc30abe322a7a4cf4113ba3afc7178e3119862c3c79ecc8919463cf27a3ca49148e3d166a78d031e872ba46104a6b94e23ce2796cf2d1985312e6258a6b0c3618ac0ad4a6b94ca29ac5854f41993e1d646a38c891e7f35fc79ec55f1a093cee4ef89d71afe30a42af8d791a0a2c74644875913093ce662b8c289e6f30bc4ee89d71bc63cd67958ec09e67243477f4f3182be281443d4f2f93ba275c6b74f2d9d923cae5448c48982b27844ef8af90d4a07f460a4f299492291c25d8cca9e4f3c9c4ef89dd13ae3b246618a9315222a245a18c4918ad3c9e4ef89d7185e2c7c792ca8d1516315c5a14cbd8eb2277475f8de113be312c6bc8c2f1852330a61dc9e5179230ea57bc05508fe216c496861b04aa1dec3408af6982b258c02a8c149ab315ac5ef8a1b1ab235143dd4add945a2b7465e4d3180aa11fc42d892d072e34c2791c05508fe216c30d803715ed2d165f18bbf16893c865ca8bed0706151a586cb690d96002c5864f1f96d2153c4ca8b0c9e3b2dac2a786930c6932ce526813f120a32ca78dcb6b0192213431a4f1996d223cc1af8b0c9e2f2dac47985310c6936fe4f284f5052e36fa78acb6b0bee010431a4f13949a1d8c22d8cb29e2327943b188151b7d3c3e5b481ab16193c365b4819f16193c2e526810d19653c2652682bd19653c1e526809d19653c1652685f519653c0e4f287411b7d3c064f280f11b7d35364f284411b7d2ce65f186c5092e2ce2623cb93188d) (ReplayFast.packedGroup 6 0x426a82fd0791a16321c5a583ad193632d467c86ad141e426c7f7855f03b23adc53a8de11d92342c65a8cf9127634cc507904b192a41e45d38c9f205e26144e38b7b163630840808b131dce2e045b98b89171638246478e3318060b8482f8c2515be3fda5bdc9c7141e288449d85a9148638245bd8b731c22043c76f509ba04e3f9283ccab120f142666098d0b196a33e449d8d33141e412c7738c9502020a7c610504d97123a1e5dd809f1dbd307e51e8d0b196a33e43fa8ad3159e284c63c8c7b10722e6c7868b33184e1f8c1d38e1f183d421641c8fde9c4b23dc1e48e24a0d72e7451e840f2103194c70f4fe991722ff258acd0b15fa284c51e8cb519f21fd45698acf0dd2422463c8c7b0232065c58a8f0d14a2307a84bcfb5200d41e65d3902f130a41e484b902f130a3fa48408d0b196a33e43fa86ad20d627045598a1115fa05d451e90851b3541ae6858cb5151233e449d902f1fca37848038ebe9fd32c747f289c11a1632d467c86ad15662bf450f817519bd425e84b8fe91a1632d467c893b1a662acc8358afc9fd342445448d0b196a33e449d902f161e38c475f8fe91826401a7f4d02f130a42447198fe514222a245878e311d7e342c6438b4b075a326c682855f03b23adc39a8de7196a33e43568ab315fa3fa464b88611d0e30048265097963a3f945878a751f4e28446858ab315fa342c65a8cf91276327c6998fb51dd22e245568c8ea12b0b8464a50939472046463a4fe9864e3fa2848cd0b190e2d2c1d68c9b1a0a157c0ec8eb70e6a2a045608abd175235347428aa903c9423e5c98b3ca11b3b7c845c8971b8d3a1e74385491b2d41ae50e906a9b03163c3298d80a113342c65a8cf90fea2b4c5678b3302323f7a7e7ca3d1a1632d467c8c8716960eb45698acf1f9e3f7a843ccb91b3d42162608c98a10733e4601828f01d230946588a43204142066858cb51a662acc7da8afca0ff3b7c5b88e10a0fb117c7ef4fe795021cd47f38e851a9941e66858cb519f224ec5878c2f14ea32247d38a89198641e4803507b90fe239469e50799a1632d46998ab31f6a2bf281fd03f1b2d41de6948caea0eb2844839c1211b8d41c6682855f03b2379c6d38cad15d62bb4801506f817228ec70f506d89860dd46c0506b971640ca7c3cf651a0e3e1a802c9d71a0a157c0ec8de71b4e32b45759004a0d316a458d506789860dd48014f4d9faa3f44196874d0a123d32802caed2009419680c90469ecb18541d68d691b12341c7b2506382fe2f4c64a5061941e2e2c7744c7d8d5a28444df8dc7196a34cc49d8a111b4e358c45088971b123b9c63e905f9f6a2bf263ec9bf13aa274c5ee852518fa07f46018b5f1c1141767f281210d5a2cc282dcb610e1238226afc5251abd416674c8c30a0a72a3c8295057a06241146825055a05e261453a8de1163a3b245478a8919123afc829c9dd208d41465ad89c51fa53f6e7ed8d6ea09f2d7479b504d9b4e342c65a8cf9127608246438b4b075a34cc817898508ea129c1d08c951d7632c45c6904b14363f946f08e331d7e1fa45ae8db0a0972e345898ee91842006c58d5049952a411e6568d05208b369c2af8de703b12d4660184fd1c122d845a84fef94ea37846828feea0772ae455f8abd1b3e36ac4a38c092075406e49d8a1b137e406c7745043980613f47048b61196130fe65a8cf9127634cc4e98b0f14e630fc6f08e311af22d645c58a1b137e38247748b1314aa3602820c607186e375281fcc3d0d4d336e66d8c90a07b070c801503b995e2e2477250398d5a286c4e081211b8d40de73789d716b22e2c7208ee91626295452550359faa3f446778c89205624ec81a8a091dd140d65c48aad191d40ce7da8ee8a06336446438caca05f29d464f8d46a05b32b46d34aff8d363262598cb3113f62bfa815cfd51fa233e47ad8cb51a0a342c2af81d91bce369c656902995d62bb46955027937e337a812c1011dcd408e2d4901ea0432e8470f501f96b2271c704501d9486387a80dcb731c1140665768aeb202f34cc808d011184940565878c2f14ea404e66189d11f4d340e6818d4f20232914610500f930a3b14718900d93a23afa805c9c712323822804c0b91c12281470f5007941e208c77350058a120cb4801cc21183940060a48c451ff21e3c7744fff82422cc27fecd050abe07646f38da7195a28945118b369ff73f547e88f5b1fd53fe625d8509065a332a7fbcc25192a1b4c5e981c51feb3c4c7f9c4e918613fc66858509065a307a7f5ca8f19f232d46828d0b18d3157c6568c6903b13d067ea8fd114ea27747a08f491eb63afc5c586ad127637847f28a1b1dbe225c5984fed9fd63fb27f7cc891d913fb653a8a89161e30bc6618d0519113fae50d8fd51fa22c3c53a8d0519123b247188b8b1fb61ab432086a319f239bc5898ee91a3a070c5598cc69fd3276c4ec8a7314d2317469881db16613f9e5608abd15c21e5c3be4fe594e630fc5348fe39af226944d489ab1e453a1e4308e869fc33b246828c889fbf31e463d4ba795a63dca743ccb91d0e2afc55e8a691a9636ac1698ba69fbb2d2c1d68d6916a232c47b2cf6519593f6e508812116613f6650881211b353f5e7ea8ad31d663aba7eacd69163231c46d38f649fa7138c6ff4fd19bd22b4c6914fcf99361fd46f38c971a0e04640cb8c5f1e1a)) (q (ReplayFast.packedGroup 6 0x2a045448ff1161e30bc53a8c231a6641946448cc3212e401c7eb8c132129306665a8fd70e6a306412c8dbf16ca2ea48198c8920a63afc7189061182640fc6008f369fd712ec67c8f5b1fd6332c65a8c891fae3b2466187351832401c12c8c3d027a1e3c6df86a71d3e3a8c5b28bad17523f747188b8b20be36146a78a4b188d417e7f88d69207e3764600844720be36c284fcfd51fa233bc7f8903920f62a3c6b48a81141e2a245878c2f14ea427c609905d18263f547e88cef13ca2a3c49d902d1ade32d46c28fd6a0bb12ec67c8f5b1fd632d46448fd71d92330c6c28735200e353c178878f1d563a7c84982591b7e2d945d68ba91fba3354718509f9faa3f446778ff1207241ec5478d691502283c5448b0f185e29d484f8ff1207241ec5478d691502283c544902f161e08243fa902d196a3f5c39a905d20a63afc84982591b7e2d945d48f411c620bdc821903ea13f33e47ad8feb196a32247eb8ec919861cd4665900705e21e3c7558e9f212609646df8b6517523d0471882f7171640fc6008d5aa0bf1fa46394ccb8976070c3e38ccaa087300479b5093951e35a47ea8ad315822af45678c1910c21efc8478f650d36424c7bb505d9fe2279482a8a89161e30bc53a8c8919862ac482e502d95122794558902ca0f727947ea8fd120f6410c67c893b1fe2308c6b5905ea0872acc663507b941e41ec8218bf91fe22a3c6b48a81213e2acc57e90951fad35be5078ff1200e3ba46b78b8d19123d1c82350958e6a42527feca8914ea2c3c6178fd51fa22a3c4f28ffd1eb63fac6448cc3200e0bc46be8ff120aa3f6c7f24ffd9fe224ec46090071ade3ff4644505fa00e419482f50439fe2283c54489e5161e30bc55c8a75213e33e4611902d127641946448cc31046410c76f507ba0f63f5c65a8d3d19f234cc49d904aa13f3f547e88ab3198d40b63568ff120aa3f945078b0f185e29d4611906519123ffc6614d698c2a0eb464d8d691d6e358c7a8902c9a7b32d457e8d3d1929292e41c8e58a0f7304c7ea8fd11b0a41ec6638cf9192a24ec5c68ee8a073292c81c4fdf897628747748b130386332a820c1c30f8e34727a0cff113ca41547f28a89151e18541d68c9b1e813fb63c18d9e94973fc44f2905514962ac47f25045943a24ec3fa8ee702fa3262525ca1d147a2a247ea8fd1161e30bc53a89c102ea41fc7ad8feb1912330c7ec86a31cde401c0e187c7149541fe5ca86ad1276366c44b876520fd3d067a08cad208a3fb281ccfd51fa240e45598cc6a11f18541d68c9b1ad2325c7a88fb099ab0a7479b5033961e30bc53a8ec91986335c718504397122ad465750399fe2308c5448a75161e30bc8328c89198633e449d89e520aa2ae450788231dbe2e246579039156a3f926b5cd33065a14247a1503597520b8461d5095951229d45878c2f18463fc48328c8919863b2467c893b19ae283c4118e311dbe2ea45c69095187541b650a8b891625426639a8a81187534f636987491a79409e5878a751d923e9c6f090269fe32ac47f890991a1632d464f8d3314ea2acc57e906d0c963f946f090351d913fc66858ab315fa284c84c8d0b196a33e43fa8d331fe204040be8c211ad62c6a65dcb4f1e9d417e6448d6e9b032f4c7894ff79b7e117283ccd0b196a33e43fa8d3315a62b3c2c4906d142628f464c8b33074e31e46108c7b163628c484ec6091c3d3fc684c8d0b196a33e449d8ff11dcd42665d39099213940468088d32a1032e64840509d956242746008d0b15662bf483c8ba7196a33e410486ad14ea3fdc6c08d0b15662bf4509905f20f22e9c65a8cf91276327c6998cbb20862ab46478b8920653fde6f381d90abe3fbc6828fe51fee32241938ec919aa11d43c1908f1929410e4f28cb519f21ab46438b4b075a29d455f8ac1157a3b2480a8de11fca3fdc4df80972086341c67a81270b0641026c0cd0b15662bf483c8cb51a6641a467c4c1f9a1632d46998d81183d4276558909ca0d3271c509893b1f6a3ba47738b73020238248348c20a13b342c5598afd20be41e45d38cb519f21ab4699909d1fbe42746858ab315fa417c83c8ba7190e2d2c1d68cb51a6633e465d903f1806410c27e8437140a32c46128ba11f6a387a7efcde703b2157c7f78fe51fee26fc5fc903f180610dc7048c2516fa28ec7da8e1ea04f3f9450f8175204d40fe5608abd207e33d265dcd0b15662bf4509905f20f22e9c6438b4b075a326c65a8cf90fea1ab45698acf17f221843df8ff71a0e3fbc34d855f03b2325c8498c7918f542766858ab315fa284c82f9079174e321c5a583ad193632d467c87f50d5a2b4c567909d1fde157c0ec8de719762fe443087bf192e341c34d90931fbd30de7f282411fed423e5878e3116b2423a5bdca0f209532ee65a8cf920b6271c6438b4b075a2b0c55e9043197632c282fcba721322ac482f5011853e08ac8084cbb9b2e32ec6485077a0ee318a82fd07913ca2e9c6858c8716960eb464d8cb519f21ab453a8abf1582417c5bd8eb71ac607642af8fef1a0a3f947fb8c8914223b2480a8ab315fa025c68381270b06375461b83b51b6641e45d38d0b196a33e449d8d332096425461f509d9fca05d47fb4fb799ca36ca5bdcd0b196a33e483c893b1a66283c5bd8b1b184204047db8ee6a0bf2fe482f505b938e416a7fbcfe51422) (ReplayFast.packedGroup 6 0x3b9c44b8dc6a12f2ac48228ff120723cbc54a8c691662275c5078b951fca426c4df86410d46257c6788e6f1dd240fc773502199f24084612503f96e204040878d6714b23472822cff120723cbc54a8c691662275c7ea8fd119de41ec6b48c1315623f9482289bf17f240fc558904517f22cc47f890391e5e2a546348fe5137e275c656907b19f2425c6998cf918262cc44eb8ff120f635a45608abd16a233d43038701187a1a9c6ec846b1cc6308457390631965425e63e8fd6a07f32d47eb8ab3198e332c19380f903861f1c5a8908f1e8a11d481f50459fe240e47978a9518d22cc47ea8fd119de426c3568cf919962acc6634f2f966227444eb8fd51fa233bc7f88a0f20722e5481790151d7e32246f0902b12763cbc7f289bf208a3fc45988fd51fa233bc81c90151912275c83290971566331a822cee91dce406c5b88101021e384452c90709e5f3f547e88cef191240ac49d8c9f141e3cbc7f890651662275c7ea8fd119de425c5598cc69e5f3ba45c48ab5191d2cc67ea8fd119de3fc481c902f130a2c3c53a8fa7163a322482b906516623f5c5588fe51e5e192c5598cc69e5f322481587f512761ab45598a0f1faa3f446638f4d1dce05f444b8f2e986f2e247744f2f993228146cd4b31a07240bc4c28b1d1662327c587903914ea3e9c644902b1276283c7978c13186e2a548228bf9161e40e453a8fa719123fc47ea8fd1157e2b048248ab3198e0c9c04b80f9211e3d947a381270b06375423a8fb69e5f3ba45c48aad191d2cc65588fe4986f2c3c81c8a751f4e3224815893b18923f547e88c371566331a6b4c615075a326c75b8c811ad1411681c902f130a2c748228b0f207229d47d38c89205624ec3568a0f1662304c7f8907b161e40e453a8fa7189240bc4c28f2f152a35a4644902b0e3a08247ea8fd1157e2b048248a2514522acc66380f91e8e33147b281270b061efc6ea8b350a9237646d984fd18020b847ee904f1d892cc67738897166141165588fe4998b1dcc34d8cc49e5f3224815893b1faa3f4461b8ab3198d31562358e5ea0f740e47f88fd51fa22c3c53a8cef20f6315483d8f2f147a1d342c4904498ab12ec7ad902b1ff232247d3901512322a5462a8bf907da423c4e38a7519123b247ea8fd119de3fc45878ac3157a283c70582f1090239ec7548e4116fa2d945b08b59204e3f747188c1d17b6213c81d8c351b75315648c8a751faa3f44677902b19123b247fc8f5b0976382c54a8919138e3fc45878ac3157a12047378e7b1c8217ac5be8b6516c22d6459b8c551fba38c460282bb180231cc1819027168e30742ef8bdb186636ea60cd09b1fca286c6784e0b938e283c7748ee716ea2dcc0808d831c163474813ca431c4533c6351895f1cde33c47204f2f927641ec7ea8fd119de40e47f88ab918fe2c3c53a8a0f1e5e275c805905b16122d945b98b591dd22c4c79090050a123d146448ec9202a38c454a8bc7195a3f746d38d2f0266379c22e81d91926157c6d687a518c53cbe7f8907b1faa3f4481c902f130a2c3c53a8fa7163a32248328cc71e5e22445588fe49e5f40e48178985163a283c3568f2f15763f92797c9c119bd41ee7ea8fd119de29d483d8f2f19f240ac6448ec91bc22acc663817515623f92797cff120f63cbc0ba8a1d147a24ec7ea8fd119de409c6448c1913ae425c7748ee71f0604048384c19a07240bc4c28b1d15623f92813cff120f63cbc374908f105228743568bf920722c3c53a8ec91f4e40548138a9518323d9447c906920b63fc454a8fdd02922c3c55f8ac1024e0e846ea8d55047e300c666901f207638c2834cfd7196a41a46994cf196e63ba261bd0391fe218541d68c9b205e3d2c75f9097200d3cbe7ea8fd11fe23cbc64490651566331a797cff1141e24ec0a486ad20f62fe481c8b0f14ea3cbc7648fa7202a378482d8a9518323f746568ab11fca30dc083908f1eca33c47eb8cb5187e34cc62c8b7b207632541738c331a5d33c654a8ff120b63f740a48b0f0742049c6aa8c032036407c6098e311b6633c481d507b9faa3f446779039161e29d483d9095205632247d389c71faa3f446778ccb1eb6287451e8a4b1c1a04f417884811d56326459983a71cb2347451885a91c8538364e38ccb097628747ef8ee716e604047068cfd0b522ba460e4f838b52271c5ba8b731f063832525cccb143a2e547378e711fbe3b9c64c8b71106639ca819cb8b1dbd425683d8fd51fa233bc7f89095152a40e4634903315623f9282fc45f1eed40ce3568a1d1382337a60cca95183142563fa893b1fe2287451e9039172a18541d68c9b205e2c3c7a590151912425c8038ee71dd2326475f8b71106631244e38e10a12f070c3e39070a0f73f547e8907b19f22acc6634c199e5e411a83dcab11fe2283c81c907b152a31a43568fe51382337a7f5c7b9175d3ff6472887f20053fb655f8abd1fd941966119064a13f277c8234c69a05e261458e8fef13ae31a283dcfd51fa240e47f88615075a326c7a59015191241945598cc6a1373f9450d909a96a32b146568b50a0733fc481c907b13ca415484f8ffd0c962ac47f24ffda0f61d345588ffca13f3f547e88cef1fe240e483d8a8f1ad22a045448b0f185e29d45608abd213e2fe47f58bf920f63fc45478d6915022a248178b0f15822af4104893b1832))) (q (q (ReplayFast.packedGroup 6 0x15ac7f249b9a00a2c3c6178a75137241547f28d4b137241547f28c1f200a40bc5878c2f14ea29cc53489b920aa3f9421e900494d33afc6618e31191229a47ea8fd119de40ac06986ad20ca331c0ba8a1f20ae27045479047213e2a0439a8ba91e0233a45618fdd1b0a423c45c8f771b163dfc66c89b503f929a61e98c489a97352c6618c8920ae12847eb4ac1801a3dfa6a5c43d2009361639a8a8117523534430878313e636146a54a73a00a40bc5878a73087a4012539cebf1c623f9c1e98c48937340144dc8a731372342c60f9005205e2c3c6178a7515822bf451e817514d226e46858c1f15822bf40ba8a1f138232d467c86ad18b529a675f8cc31c6229a46858c891a0a157c0ec8a1f196a34cc540873517523c441738fb51a16321c5a583ad193632d467c87f5157e2af48448b33192e302443087831b5529a61e98c4894e712845d349f3980e1e0c5d48c3a958340148178b0f158210f48024ac19d7e38c41e98c491fcf2ea47f349b9a00a40bc4c28fe51bc238cc75f89b91a1629d47f28de11d923224682855f03b2379c60f902f130a3afc4e88b1d15022ea46438b4b075a32d467c8c071fce1cd457e8f011b7e33a412c8ac319622b046858a751fca37847648c891a0a157c0ec8de7190e2d2c1d6902f130a3afc4e88b1d1752307c54090050e6a3c046748ac319623f9c57e89f313ee276c4ec8bf910c21efc6858c8716960eb464d8a751fca37847648c891a0a157c0ec8c971172379c6838cb519f21c74069902f130a29cc5348f7f15ee21bc61c8cd911623f3a560cac1184a41ac64a9011206926e61498ba6983f307c802856b183e40148178fe51bc2204475f505394222fe43559082983f40bc5878a75183e414c60f90551fca27044dc902f1faa3f445878c2f14ea34bc8478ab31ce241946779057198e40ac51e81750d5a10a484d90711422316a838cebf198641c43c19005161e0f4c58a8c491786251c7a78d411fd939c68028b0f185e29d4644843d19852c567ea8fd119de40ac82b8c9f191e2e245ca8a1113823f545698acf16623acc5208c829a5f307c82a8fe5142227047ea8fd1161e30bc53a8241156634ba60fcc1f142227046858cb519f234cc5598afd147a05d43fa893b1f6a326415f817d15723b82841cd0720f31dcc6c54c1f9a16321c5a583ad196a34cc4dc902f130a29d47f28de11c663b2475f8c8913a2341458e855f175207646f38ab315fa307c83c8c95174e40441708fb521062a9c61d49b993722acc5fc8b151a1632d457e9079174e284c6438b4b075a326c67c86ad161e30bc53a8e711382316c6618c891a0a157c0ec8de7192e25b468387731b1539c65fc8b151a1632d457e9079174e284c51e8c8716960eb464d8cf90fea34cc53a8fe51bc23b246448d050abe07646f38c9712da341c7da8afe937341547f289c117f23f547e88b0f185e29d44dc908f1ce210f48024e71998632248328cef20ae40ac2148e7119123f547e88cef20561ab45088bf900ba3e1c3b98d8a9ce3331c51e909b20e232247ea8fd119de40ac3568a1117f225b47c387731b15414e8078e311d923afc8298c88a0e341c47eb49b9942227045fc8fd51fa22c3c6178a751a5e28444e08bf9200a40bc7ea8fd1161e30bc53a8ad3159e26e421e900493733afc6618c8920ae33bc81586ad1b16354c4dc87731f0e1aac7eb86c91892427c0fe8b6709c637fc5bb8fc114823acc6414d2f9a5e28444e090051faa3f444e889db0e76316c35686410d46257c67c8e531ce238dc71e8cb5198e3ddc51e901518ea40e47784d2f9986322482b906519de331c8158a3d1eee1ab43fa8c75161313046c5501b94823c32561cac3157a03a40f58c90a0f70b747044ff19866324282fcfd515a62b3c82f4b3193f2052470881cf1dc5411e54789e1208d3dde7ea8ad3159e04647bb5071947a1fd47ea8ad3159e284c6e690710c123de47598b9f190541265068d7b8bf235ea806cb971c212b065608abd079a2b9c3be505594ea378482a900d1d92275c8248c88a02b1a8c73886411666046472c4f878c2a0eb47c350398d3633226e6c4c3074e326284fca8f213d352e55f8ad3157a2b3c65c8e8f1b56352c1698dcc9e1710dc7854f4d83123be260cc65318493bc6113856f14aa0a1c778500da05e37848069054a137288c514822695732dc45b78e10a00b2ac48028c8914ea3b246f08ab91faa3f447f2909b0c96306484d8bf914ea40146448ec91bc23f947a69039202a2a5455c8b311faa3f446778ff120f635a45078b0f15822af449d901b20c23b9c5848c0301720b7471881011e8a33d47ee8d2f0169306667c8ab3198d34be6748d2ea1372cc453a900519123b246f08fe5137e3d3455c89d7141e426c60c86410d4602e473790251a393d3655c8ab31e99401655c8b3113ae3f547e88cef1fe2283c815900512763ba47738b7516e60404804907095732cc44eb8ff120f6283c81c8ab91e5e2a548248c69195a411463e8ff120723cbc54a8c691bb2425c5fc904516623fc47978a951faa3f44677907b1ad22afc5608abd137e2d4425d8cf91566331c04b8f65024e160c6ea86e7187a33d460184fd086e3f7460e8b61174228ec6c18e229bb32ac47f24c7d9fae32d467c86ad12763ba45c48caf156a3f9463e909a96a326fc50786ad1276) (ReplayFast.packedGroup 6 0x4f41788b57140e28dc72c5037941e19043518e4f1cde3c844e54fcd941e4236356893b21193a1e50788990b2239bc6be908c989b1f0466f8c4d1cee024a81cc34f1ae639f4033501597f21efc8414f2d9e5a30ba662c097198939264de8a0d029237fc7248ee514663bd473a86b69d4f075c2948e5e9c9326f4506814904ee37fc7718ee517de06bc0e78c091c9226bc753886116f235c46008b0299cb33946e95071983e32b46298b2a9e6f3a7c79b4c39942226f409084ff1b8d41ce50889bd20e536166c28c3920e2299c6768b5318863a844ea89d3164a405461c8d8519da310c81c89c3141e237c5c58b59189e3a1c7e690371f0e3cda81ccaad1855405669890151abe2ac47fd5015955a30aa81bc8df206e22627c3c8df1386268450789d11196272c81b886a9f9b283c5c58fcd1ba2027c44c8e6d1dc5357e58a8e6d0d4628346af507199da310c63f8ec7185e27545928f8d20e22ac46254d41821e359a743ca0d028612047434fe792e63f9a838cced14de2d0c6218fed155a30aa71accf919693fb650885d713862d9c5ac8a21171e3fb469481431cda38d47208e3f0d4622646e38f77167a1d943f890711acd3fb65c78a110bae270c4d08b5913a2411c6e386f11dc6217c7368e4f11323c8a838ca371de9411e5ac89d10c8201447278e9f1e4530e66768c39151235a48178c7e987330e48238d851f522ac46c68a67164a29ac6178e711a62310c63f8ec114de2c2c6bc9071155a30aa58aca0d171e3eaa838ca11171e3eac622878f19ad30e661c8a891ad240bc63f4c39a08e36147d48c3895eb2a945518af4987329ac4d28c2f14de299c5858b25188631fc7608c39137a356261ccab11af1411e8238a89163e3b1c8178c7ea08f36346c28b2514de2bdc7c68b431562411c6254b5587422d52791cb3d1ba2232c4e54ea7937a28445b3814312be3b8c77286f11466362c7538e591c2626447675047937a356469f8c4318fd356609088231ab12eb65408bad11b23c427e6cb8b1f9a3b7a6c2cdab1b0a2c945378fa919da36348238a6716162ac4791504799da363457b8ab11895313e5c48a0d1a52313c7904ea193a242246218a6b18fe3b046174fcf983a006c6a74e7193b239c2791cd79134a26a47914f6f909e0a0c6b84dab99da36ac5358f6f1c6136ae6d58e2e9b0b36147e7908919da27445358c2f1d82310c63f4fcf9b0a3f3a768ca3714b20b743258ef51d423b427cfc3d312761ab44df89d51422411c7cf4bcf94ee36b27bbc9bf1422371c66f87650f822d7c5b38a211c7a39047bb8d67209b2964777508993a233b48444ac397de33d2835cb631eed3ea66f08ced1edd3f3e7e78ced1422358c7d48c1f1f6231c46098d8d14222c94537906b12c626f45338aad157a340421e8d3f188631fa835cb0b1f1a2bdc69789f320d62b0c0a4893b155a41347c049f395021cd443089f29cbb045c11d8e5c9d133b9451789ae9edb3db46b44fcf9ac63f3c6768e8912c626f45338d01087a4222744caad15793f3e6768daf18e22c946c68a6f16163e345f98a1119023ea46098af715a23f3c6978ba915021cd46a68f031d0a3a247468aa91b422bbc6598bdb179e1a140f287bf17e93f3e6178ac30d5a41ac7e78ab3187139c66218c7f1d8134be6298d68a0d7314c79a4fcf94223ffc7608c4318fd30e63e0832715fa3daa57bcc2f1b573db4763508998a634fa55ecc4318552afe5b18b4b869e37fa7eecba31ce9361682b8d851fba2a246b4902f18fd26d64b18d309eff2eac0f58d949e0f174c7834f77869e38fa6a5c7731a953f764df89d307a628446768d8d164a3f746218aad18553f7668089631a6214940c48dc71fba2eea680ca111a02225c04f8dc715563f7662280509a330c7c68c4e2b82fe33f2823c9bf13a6284435690471c56371a561cf6919f232d47b58ff919dd427e5c28f20a08f2d7c5b389bf144228443568e091bfe371c66f8a55069e19c43b287c1064e3bbc7088ed306d129a61948cea9a332a945518d1894e73b941fb85f91cb23b3a6d4c1491bfe3b945f78c091b5134064de8b8914223b7c1788ea91afa3402849cdb305ae36d2847c2b1042e363a6c2d05715623fea4d7ceaf0ae63acc56689ae9fcf0b0c72e4fd59d8a29ac7aa4d69963e378c7638c4914d542463418ee09faf3b942fc8e58974f343c75a4f8d9f1a315a82bcced16a53fee5928a6f19da36346258ffb185e274c6218d7918fe2c2c5338ec69ff733b46c68c4b151231246f1902f18fd312e7c68c4a983f314c7a94d638c2a0eb464d8d631d6e369c6408cad1ea631fc6768c42a05f33b462149b9937240148178c1f1022401260fcebf1bc215ac7f249b9937240148178b0f183e40148178b0f1ff626e4802902f161e30bc53a9057200a2e9c4dc90051fae40bc4c28a751bc238cc764909119113f5e21e8fe4974f0a4c5d350579d7e330c6f08e3119123f9484884a1174d3fee7fd9005205e26144e88b1d087a3f927fdcebf1bc231241e98fe4983f41547f28c1f200a40bc5878c2f14ea3fec21e90049ff73afc6618e3119123fec82b90650fea3f5c5d48d69150228447ea8fd10e6a3f9c6a68d85198e3a14847832721253f5e2508fd6983f307c21e9004983f3afc1e98c489a970ac46c549b9937240148178d4b102240126a5cebf1bc2)) (q (ReplayFast.packedGroup 6 0x2c647b48cef15da34ac49d8149152a2a3c5358a11171230f45dd4b8795623f8a584c7c11a1a337c7ff89bf1f29317e5088b3318be28145844d0d8e761b247ca5067942234ac3fa864b20ce2ccc62f8a3b14720e9c6864f17970e3c5a61ec09f1f3a3b7a818cde71b4e40c46bf855f195a34146448c3d1eca379c6d38b191ec235fc2af8d051ea62b545688f3b155a32ba7b2cc15155a3d9261ecab119793d965088de71b4e2c647b081491afe157c6828f53195e2e247d54ffd9492291c7fe50999752426280aca111b4e2c645fc901519be12847b54f3b972a26f4508814917122cc47728eb3145e320a78bc8a71b453a1e5588e871b0a379c6d38a8f152a18541d68c9b1946157c8128d05191241144d18c4b177a268c62589bd1a0a2cac6808aad195d2ef621e83d31f5d352e5088d4aa10728445fc84b521052f765658ac717ba1dcc68381171cd205cc6ea49cb8e763aee3648fae9d0f36146f38da70c2a0eb464d8cad1d0e3cba5f0c0ed01023e526e8ca0f17162e545ad893b04123d4c63f89dd16ce26944d08b3d1ba242448199061213e30045f08ebb13962fac6098c6310d62ef46758f171a6e38540ce8b8307d63d1c1598d48997b29c465e8a891e75424659e88cb1ba1358e5c78ee51d6628cc6414e879b0a379c6d38615075a326c651855f204a3a1c6b18cad134642444d183ad1936328c2af8d05191235647ae8a23144a379c50889bd1eca30f41d68c9b1946157c6828c891eba3d4c6009039094239247eb83ad1a0a32247ae8c011c922e544de8a111ea631fc5248a4713ba26846d38b1910ea29dc6578e0119622eac5398f5f1d5e13f45d68dad17722efc63183831a52217c0a18e6d1cf231147268e4f0d461ed43c790151dc2304c6cb86a71c4e30cc7ac8db71b72320c6428bef209228e45ff8e3f182e3bac5b6875d162d40e61d68c9b1946157c4de8d051ea634045568cae987b30f481c84a1189940e664d8ca30abe34146448f5d137a40e465881eb1b22369c58c8eaf1ebe39445b98dff0ce226ba728cc9b1946157c6828f531ca226f45088c9b1946157c6828c891eba369c58c8e01196207ac7578f5f172a29ca728caad195d30f64de8a11144628941d68c9b1946157c61e8b95137a28446828c891ea631fc4d08da716320eb443a8a77195e2e246808e0114e612846588f5f17563abc5d684fd1b5a2ee45df8c63070634a442f8e6d188a394435180490f1e40547708c131b2e1a9c7138c331eb236dc6dc8c83190a2fbc2fc8bff183634b41588eec987b30f47a98d0517122ab46574c3d987a12846264c3d875a326c651855f1a0a32247eb8f529ecb268c1d68c9b1946157c6828c891ab23d746f38da71632325c7b28c3d1ea60eb464d8ca30abe34142508c7d1802056450883ad1936328c2af8d0519123d4c63f8a49148e369c58c8b5117862f1c5df8caf18c60e0c6948149188a3d7c3c78eaf1dc2218460989f31f7a125c5d787b902d6324c65c8e271866120c5aa8d971b6632c421b852908d6425c6684b51980232241d68b511b4e2c646f48eb5180205641d68f5f1d5e3b0c4308dd91f7a0f9424b8d270f7205ac4438cb91c4e30cc7f38b551d2232c42e38c671b3e33ec3b59096987b128461e8783109e18347578cb116c635dc7d64c3d82b2284464d8ca30abe34146448f5318fe29245238a23144e369c58c8e49187a2f0c5e38bbf195e318c1c18d290292050c6228f5f1c761e3c7578ee110c2304c4f98fbd092e2ebc3dc816b192632e47138c3309062d546cb8db3196210dc2358b63173a2c0a61ec1591912369c58c8de916a23d7c7578dd91f7a0f9424b8d27110e3f9c7ad8d229ecb326c651855f1a0a26f47a98d01155a32ba848cab118953c861c190911e4140e65b190389faf3f5c5ca89bd1422369c58c83ad193638045398cb11ebe2eac7578bad1b2a13f45d78bb91282125c7a58a811e0239fc674908e9faf2ab4657508f990a36da5d6c16b192630cc5d684831f7a28445148a251b4e2c641d68eaf09fa3d6464185f91dca217c7368c451caa1a8c3c790151b2e280c60981270a523b846838ebb112e423a539ca47029229cc5984e01869e41ac5b18e0102863f5a5cecb9d19a139267a98d0518fb2e245568cae96a32e540ac89bd142232247a98d91148e288c5138da7163205245a881591b4e2c645408f4f19761ee446c8cb919622d8c7248c7c96a33ef424b8aad175e32bc3dc816b166232e47138c331d122d547248b631961425e25f8eba9bb32a0439a8cba98fb2ab46574cbb975232ec78050458c2a0eb464d8f2f195a2a5c54c8b431f1a4094651855e98d3328c2af4f8d9f1a26ac62b4f2f9e4e32246828ca30abd3a1e5588e86a04b30bc7c389d713a234146568c89152a330a778ca0d1dc93af67708e7b1e1d33ee25d8a49148e33ec5748ebc9f0f3e1c65689dd1a0a32247964f87951e322c7d34d59a06e3ef45498a911ab140de5468a8b1ab33e345854e878c2a0eb464d8ca30abe3a1c6828d851bce369c4eb8cad1656268c4e88c89152a330c6178c4b1fda2ab46574e878c2a0eb464d8ca30abe2d6c5b389a3134236146f38da7172a2e2c5078e8713462a3c54a8b1f1a0a32247d38cc3189626f46ac4e87995a27746828c891e5a312c2b589bd1d0e2cf46e888cb206e371c44b87652066) (ReplayFast.packedGroup 6 0x2aae4e28a111b8e1d943788b671712384c5554be596422e245568c2a9f633b1c6b485d71c5d42268448bada08a369c6f38a6f164a2d0c5d68f8c9e5329047084e5d941e427a60bc93d1b45422655890889c0728345c48f6d90463b7a81ccb1f1916330a824cc931b25422630a83ad1936328c2af9089204a268c6258a1120e233b46c289c5209210a43568ccf2072361430a83ad1936328c2af9089204a268c6258f6d1c0641c46769049155a333c6f389c502921ab430a83ad1936305c4e281490d5a18541d68a8f175232b47a98d0518fe32bc694907918c639746834c179e9632b45958c7f1a0a32bc69490791f36318c6838bab1cb940e664b824109c640e47ab8dff195a2d7c5478b1f1a0a32246614e5d977e18941948e5ca117318c63f4f6da11241245588d0e95ff28f45098afe9a1f41c46768de70c2a0eb464d8ca30abe40944d186ad1896343c7b68615075a326c6c289c5151e32b47a48a1112761ab42b5908b20653db658f8d0519123e4461c8cc2a1132ac484449af938a37fc1b089aea113369c6f3908914e6268c6258ced1eda305c6d58c1f14de2c947c68b0b1b0a41243568a111e523ec481c8d3f188631fa794c1490d5a2ea47948a11138a2eec694907917ca31bc5d38d889e532ab455e4c179b4e379c67690491276305a5b6cf8d16853a766228e9f1d3a26845c78b6c9fbb00347ee4e73948639ca701c615075a326c81b8f4b195a2a5c54c8bdd9f1a2c2a627c609204d3dbe5c58a151dc5412655890489af73c7c0414c1799ae314c69f5049a092305c8248d7b13aa379c6d38615075a326c651855f204a312c6878a110c2a0eb464d8ca30abe34146448b5f1b0a271c4f28f6f0482138c71f895f177a337a7b7c9d71bce369c6568a99152e274430a83ad1936328c2af90251f1a2c2c6828c891a7e27945de8615075a326c651855f1a0a31fc6c28f6f142218541d68c9b192e05646f38da713ae32b42af89c71712313c631862506522c8466f8dc717f22f727b7caad195d35ee8449048982f42246f390451b4d2c865af89c713ae257c59085a91c81343e6c289d513a2369c30a83ad1936328c2af90251896341464489e51f2234fc6878aad195d411e0ac8783175d343e5088b5f16ce271c51085d7171e343c5c789a10d46411c7368d289a1f371c37887651dc6384e7098e3f028541268248de71b4e41148248de71b4e18541d68c9b1346328c2af90251896343c30a83ad1936379c651855f1a0a3d6c7a98f5f1b0a305c6bd8aad195d305e4ee8de71b4e18541d68c9b1946157c6828c8919863d2c60b8e2f1346409481b8f531b0a3dbc70183ad1936325c0ac8a111752379c6d38b191ea631fc7af8f291492291c5148a23144e157c4e290791a0e045c5578ff715ba2ea46f38da7163237a45f783611f2e320c4278b051d6a3b0c669807d15c636e441a811119722ecc74d8cb31b3e1f3c32b896d165d2b767ee8cb1109e2b741cd8e6d1a522aac6318be5174d380e5568cae9a1f41246f38da70c2a0eb464d8ca30abe32b45478b1f1a0a32246618de71b4e32b45758d2b1bce369c4d18615075a326c651855f204a312c83989a31bce369c30a83ad1936328c2af9025189628446568b191bd23ad46828c8916562a3c32086a31cde35146578bbd10463b9c8208ab71a1d35ee5088da7163237a46bd8c83159a348a5d3cbbf0c4a397256ecde90d9a21ec51e8a4117f2320c56e8ba69d4b27147528e03129a1b345208e749fef271483c8d07022e05645d48a23144e2a048418ff71fba32c4427828311b2367c6df84169fbb27145b18e0316ae17047ee8dde9fef369c58c800d06c232c46418b051fed3dbe4d18de71b4e18541d68c9b1946157c8129037192e34147a98d851c9e2ab46574e4f92be38dc3518e6d02b228445d4855f1ea631fc5148a23138a34a47278c6319622efc312884f1b261ee465c8b891dca39d46048a4106c21b342518bf91edd305e6f38f291b0a305c2b58d85138a284466f81751dd52db66948f229dd7369c58c8de91d6a2acc6874c1796b62714320895f1c7e0d8472c4bff865a142468e504994de2c945d68f8d168633b44d18c4b16222ab455e4f599af63962590c6410d4639bc5898d1c9af7138c4e28a411af53fde5408ba911b23fdc5904e4f938a00345b18e3e9623351469f8c4318fd39760ac8e5d110e2c4283cca11020e41e2726c7831bb141ce21e907297732844411843d1dbd35165c48a11104610f476f8d4520e52eb66768af69c27284466f8dc706921bc47098c451dc529ce6768af69c033a947094f659b22321c6568da71bce3d946768c4318fe3b1c6c88c87195a369c6f38a6f164a30bc7c68b43151233b46218c7f1ad2363471a8e011562312a7b2cab11ec938065af8d85138e28446ff83d31c931ab44e38e489faf1ab45af89c70bae28446ff8e499c121f8c66f4f659c6a36446438cad1b4e379c6768af71b1a3d9462550399382090462d4f659b22321c6568da71bce33b46218c7f1a7e29bc5928af71f1a2d0c356843d20e530f65218e109d0f2efc7434b879c6a24ec6108fb5185940c646c813319753a1e3128b109b0b36147438a6714da29c46bf8b0b0abe40c45478a951a0a32243ac8f8f170e2ab46bf855f206234145958caf1afe157c6f38da720623414644875915d6))))) (q (q (q (ReplayFast.packedGroup 6 0x3d4c6c889e113be2a945518a111ac637446574f879aea29b45338b0b14e236147c38ea1152a2a246568da71bce33b482b8d8d1fc634bc3528a1b138229ac2928e6d1b8e3cd46218c7ea07327044f48f671ec21ab47b48a671b5e3d446f38c2320723cec5338daf1ea2379c4e089e91ece3d8435690791a0e36445088de91ed6049c2148f6919de308c5148a2314da07ac59f81eb17562f0c4e090791a0e049c56a8a67202a13f4501854909061a9c7458b351926389c6198dad1efe0c0c54e8947190a3bec64885011ba92cfe2c18b3f198e1aac2d88ffd1b6615247468b35134d3cee6588ac1182a354c0ba8ab7198d40e64f48f671b223d846bf855f1a0a05247a989e113be2b545688caf20723cec35249a79dae269a59fc9c1167d3d2e1d68c9b1e9635fc2af8d05191232f44e089e91ece3d840a486ad1ed2308c7a983ad1c9a40a44f48f671b2227047b086ad142237a47b58a671b5e3d442148f6918463d4c64d909b13d23d9c6c88f6115aa2b4479d509b995e426c55b8cc6a05330546a9903902ea32bc55b8cc69c9b35fc2af8d05191232f450889c113d23d9c7b086ad1ed233bc5338daf1ea2379c6d38f531b2227844ef8aa515463d746b18dd1195d426e5e189c1147a05d463b909b192e251c7264dd18ad6371c6e885251829358e508814915aa2b4458a86a51ac62e9a736ca891a5e27046c689e718e23da435686410d4633e47368e57207233bc1e98f81156e331c51e817514953ea65c68b131dd2006c68e4d2f93a634ba750cea119121d647c38d7514da299c5858a6b14e236147d490291f1e1ab47f189c11ce2286c7ce85251b8d39c65358e711d7e31244e989d50d4939c64ec89db0d493ea67c38d7514d630bc5368a67161629c46c28a8f195a369c6f38ced1f5236347388fe30d4a270459086ad1556310c63f4aab943630bc7608f35155540e650d8b891f552c866c28d7514da299c5858a71151e32b46d38de71f523f8c4e08f8719da36345358c2f1ce21a946218c7f1d82076c50d8f351b8e19043518e6f14d6310c63f8f35185e3b046388f6919f2380c8038f8120822adc6634ea19aea35fc2af8d04a05335d46388f6919de40a46568da71bce33b47508d2e9557076c6e34f879aea31c47b48d7f0abe29b45338b0b14d629c46c28f871bce369c6568a8f152a2bac5768cef1a5634143568c890eb23e3c7f18e49189241cc75f4f879aea33b47c38a6d14ce2c2c53890571fc636145ca8a11151229ac6218c7f1ad23cd45af8aab1512310c63f8d6916422e245568f8095572aac5568f809c93286c4e28b5f07a639227c3cd7514da299c5858a711f0e35d46768a6b185e310c63f8ec11a8a2ab47c04e499c9237fa7c3cfa91fc5384e53f84871b9d35d66ba8e130c2a0eb464d8aed195a275c651855f1f0e278481c8ab1189540e681c8e1315da35d465689e10c2a0eb464d8f2f13ae328c2af8f871a0a32246ac907119da36147a98b191eca343c7a48a1113ba326c74e8f5d1eae125c6f38a23144e3f74658805307ca28444e28c9b02b23a9442789b3175e3a244438c551b113d265568cae9a1f333c6c24f21970a3c8281ccab11b0a384c6ba8615075a326c5768cad1e5e328c8388ced0abe27744eb90391f0e27846258d0f1e9234146448d591ea62c647b28e4f155a32ba727cccf1422379c64d8f571446289c7ee8cb1142227145148a251c9e363c42790791bd2341c6c4884112da1f9411d80e919ca280a687c615075a326c7098aed1aea32b47978be313ae328c2af8f8713c2312c6828d8516323d4c6878f5f1fee2ab46574ff7942227747fb8d6d1d5d35d67098d751b4e379c5378b25175a279c8178b431f1a33b44b18d8d1bca274c5a98d30a05f369c6f38a73134640bc5588c4aa05f28446d38de719da36145ca902f16be0f4c6218be515562ab455e502f9b4e379c5d68a891ad240bc63f4b11969e37ca55ecc431855314e6298e2e975b369c6f38bad14e6268c55e8ab11895273e20789ce957b369c6f38ced157a2eb46d38de719da2c4255ecaad1579384e70990891bce41146d35089a1122a445498e1316863e346768af69b1f2fc408b8d8f1a0d384e30a83ad1936328c2af8e131bce369c81289a31caa2ac46254e55942242247098de71b4e18541d68c9b1946157c7b28c9f1a8e26148128e549bd322442508cde9cab2a4c5488f8d161618541d68c9b1946157c54a8de71b4e32b46828c891ea6361472a8ccf13ae279c5448c9b1d3a3f547ab84971bce289c5118fdd19622e245ca8ccf07ca369c58c89c51936056475289b31d12362482387b9110e3f9c6f4814916623cec7728a0b160a23345d94de99bd23d6c6914e55955a32ba6c7c1070ee641e46c78e550c813d5e64b824109c63d5c7ac830e976730245d94e89912212847ab8cdf1cee1a226c4cb89172a36247ad81491d122cc2752ca2714463f74658884f02b22e546678a291b4e2c644e28ea517de0d8456e90791556341c2508117175e26bc3dc896d210d2b7672c8640935f36244d78f5a9d3b2e545ad856b15563a740284ff796b6271443c88911d3a014466f4e139562384a557c6571861362665b8eae98a7314c7634ba796b637fa709d08920ae3fec5088ced1b0a384c5108b5f18860f4c5f28aab155a30aa709d08919da2a246b48c4318fd) (q (ReplayFast.packedGroup 6 0x347a638cf3f1c4e2ac46438d751a363b540a48cff15322a5c54a8a8f12c62d0c6388e291f1a285c27489ab1912403c54b8a9916863e344d58c891a0a157c6438ab118e2285c6ba8ed502923e2c54b8a9916863e344d58c8912c62f1c6ba8ab118e22e247ca8deb16923b540a48d289f1732847c58b891dc9403e8078b8f1f2a3b947598c091aba1d7c6948b489d17340c5068e8b1ae92cfe6488cbea02b28cc51b9014a0cf321c6ba8d1f1daa05248338b19190e35d480c8b3f1566331a833d06716ea27ec0a48dff16fa2dcc78689fd1dc927ee4fd8ee49e2f283478b50679632406476a8f0d156628e4663503d95922b145b28b631b6e32fa7ceced5190e15cc5eb8bd5197e31ec5b181af1bfd3e5658c8f3f142e321c80c8ed5127615cc54a8a8f18263e5458c8f3f19de2a545478f9d20793e5666387b11d623e5477449e9963233bc4f48aed15d6419a6f5ca99152e321c67f8e2909d237ac6558ad717aa2aba655c75f0b2a3572713cb1919de2bb45758e271a0632ac52d8f3f16e62ac46ba8ed50d5a321c2b98a95151e2e3c6408c891a0a157c4e5900f05c218347588ca117c231c450b8b089397321c6518ab11aea3b5454c8a971352315c6258b43137a37fc4e58cbf0a6632843388d1e99032ac46ba8ed5190e33fc6408a99152e2a5454789ab1ac63e444d48c57189604cc5a189bd1bfe338c68f4a5b9632327c6558b7315da2bac6778e271a062cac6578c8f1a0a157c54c89ab13522a5c62b8b431562312c4de8c87194635d476a85731bfe296c54c89ab13522a5c62b8b431aea321c2b9834f1d76328423a8eb094b732fc34a8ebb1d612f8676a8c871ba2347a4e5cc87035e347a655ccab13963b540a48a0d1dc9272e64f8b2b15322a5c6578c8f1a0a26ac2af89a918ae272c5a14cab993e2ac46558b1915da2bac6438d7519de389c681857317c23ac423a8ab11f1632842af8d05191226ac52d8c4a9957323c4d58a5b18952f8658c8c9f1e7e2bb45758c871aea33bc7138d0315623b541048a95151e2f8452d8b19193e2bb45758c871aea33bc7138d031daa2a6454b8c89191e34142af8ca31936347c51985f9194214cc3068637197e32ac7be8f3f1daa082454a8a8f1a1a403c5ae90909efb26a462b8b43137a3df25f0cc4b135632246478d050abe328c64d8c711f163284299860d0c6e32fc8078cab16c62f848484c7198e22a6454b896316ef3f8c5a14a5b953226ac4d48a9718ae2d0c6ba8b2b14b62a644d589a9152e315c5a189bd1daa321c50b8d1f146628bc6ff8b771661296e6578d051396157a713cc9f156235d46388a99152e389c64f8c01156235d46438cff0ae62a545478a5b1a0a157c54e8b911726323c7c889ab18962afc75d8eb0953b327c6008a5b1a0a157c54e8b19190e30046ba8cef165a347a54ecc8f1395389e4b18b431f1a3f8c4d58c8f142e3a2e5c88ed50292321c77282c51a3d272e55889ab189630046ba8ed50412321c67f8573152a2a3c75d8eb1157e3e445ad89cb16792afe4de8ca31daa1e0c0f58ca1157e32fa4e5ced50d5a321c67f8a95151e175c61c8fae9d77321c4d58ab11896406467f8a95151e3aec4e58a11137a3b543568cde9d772c643258ab3198d41ee364907a9acb28444de8ed50d5a321c67f8a95151e1f046b28ebb19bd296e58c8c871aea33bc5958caf1a3e2cb65c88ed506ae2bb45758b9b058a37045968a5b184230745299015941a2dba6b1ca99135626a454b8c571686300476a8209190e33fc2b98a95151e11d43068eb11f222d6c5c78b3d1ab6358a5e1cb5b1bfd2dbe5b381491dca3be45ba8b6f039e3c344d88e10967f117c68f4f6b9072347a6f4cba314721fb483cc1191e193f3e3388f84987b2bb45758d03171a30f40bf8c211f9d30f65078b951daa24ec5768aeb185a3b84610810f187a307279dc56718cd2ec65e28bb09cdb163c1d38c269a5f163c6104d8d956a32ba56dcd4915b630c282bca1908be3b92750ca191dc937463388149141a17e47728b7516e63c345028dfe9ac702047d749df82ba418281eced512762bb45758b89207926ae6178c8719fe2a5454790129dab2c645768aeb1a5633ba7c2ca3917363e127a8cb1920322bb45758c090b2a1bdc6818cc7173628e47864aff90522bfa65bcd7f0abe29ac5c28b8b18c638c463f8de298972ca46254fef9fde3f927e8cd21196a15ca58ccb191fa235d465b8d1a98e32a5479f8a8f1f1d351e4c28f3f8eb2322479f8c9f1a8d2c6658c8da71bce31c460fcf51183d415682a8d74935326a44d2896313563b526d7ccb519ff29d467f8d749ed329bc5928b6c9ec3395c3204ecd9d9a02d27ffcfff0f82325a7c5c5f91a3d276e4ea89db1e7b3cf47964c6998d23e2a7b3cda510da36727c5ccc31a0a32226afceb11a7615cc22f8afc9fdb3fb46af8f8a9a7734ec7589039959a31e27a5c9c716be3f4a7d1cbbf1f453e5614982231f2932f670881cf1b4535d65588d749c5712ec7e78d4f15d238aa84fca0f213e31ba6f9c46b1be53e1e51e8a1d0dd23f7c66582f11d562cca81eca1d162640f47744d8594d636146174f2b970a3caa6c2cec113a235a26bacd751afe157c6c28615075a3e1c6828c89197a3d2c81c8d7f0abe34146448f5d197a27044f48f671ec21ab47b48cef14ce36bc7a88de71b4e) (ReplayFast.packedGroup 6 0x406675890192001301e1158bd3178e0b8456d4cdd99f22b3465a4b43829233e46d78c450f1e3b247d38f2d1c062a340a48cf920822a2c5a189d91bc22e2450a8cef188a1e3c4fa843d1dc235e46658abb1631423e5878cf91eb63cfc1d68c9b1b5e276c5944b6d95262a445b64bed9e5a26a2820c14919f241045598b189f9336147e48cb4a08305248208fad097633bc60e8e791996385c51f89a513462e244fc81491eb62fb27d6cae919fa33ba820c149188a1e3c67c885f1eb62e24616904115662c62801ca231452128a523ca95148e29248014c8d944a288c646502ba0563eb464a8f471e7d2d863848b611a21329e6ba8acd18f6329c6118d84976f35746188457176e423a569c9d713ba2b4a694cd2918c52fb65078bed19b940d660390349b0f2fb46068d86939f291c4e75099980e4262768c7c10fc63b42680c9bd1a0141ee4df907a9e43283c7904af995f226d24f0c9e114d635624e6c9cd1e393c564e68f14950f2a1c5878bfa94f729ec5fa4afda0562bf47594cb5a05632d47594c6595fa15ca6c2ccb50ae54236507908c966328345984c3b980e30ea83fca1b20fd3cee2438f3a9b9b284c6e6507b96c241ea7f6c9d51fd93a861fb8ea09657287c5954e8b8ad63a2a68ccbbf1a313e0e5218f82a0df0dd48374f7994763de27ccca151f313dee5e08f7a9e57283c7954ba7937a2e9a792cfef1e492eee50a8bba9f2736147c94fef9fde26a281bcb29206d37763a489230a2e37746328d5c9d7f378475f8b1c99ff33fc7b88c6e9db32c3c14f82e1178e11ac5448a9115262ba43dc827f106a18a42a4867b212636cc6da8ed917563dfc5eb8dad14ee30c41818319190a36ec56c8bd103a636847334e359aea33fc71a835715aa2b448428dc0a027404c6175039959640e46534d91959615cc6128cb4a0cb417c6b48d05195d417e4e88d05195e34fa815cd1b1aeb35d4587caad161d41565c6817f1859342e149822302ba3f967f28e309fdf38c44e989d91fcb3b1475fca891d7d3fa62078fe8a00b14a41898db293730aa46464a75971a3b82794cb691e512c3e5878a75156226e454490051fca2ac47f74fe5993e3b247d38de107a63f927f7c9b91fde342c67790551fca40ac82f8a89200a2c3c53a83d31f4e32248328ab3163140ae5449005161e29d41e98fa7191240ac0a489aa9fdf3fbc6c8855f03b2379c6d38cad15663ed457e4fef93722a248028b0f14ea3fbc6828c8907a63e9a569cebf18913ed66858cb51a663ed450e8e350fea24ec0a48b891dc22b4c6d18b87163628ec4838c2695a72b4c567907c937726ec4db8e1099bb31143c78143172a33746a08ee0952b2a5480b8fd09a432a546908fd11f8a403467c4f3f952a3f427c7cf3f1f1d3f566a38fd499532a5430a8ca91f863ac2653ca95194d2c666638b189eb73d6c58c4e339a8e38ca54dca95153537b654a8dec9d7f3cfc75f4c9f993e323a577ca9515dd37e654a8df89bf72a546fd4e2d952a38b26f7ca951bdd2c766a38b1c95972a546904ec59a8e3b12677ccef163132b654a8cac9fa727147e949ab97122854772501984460a4c7964a95952a406455889b89d1726f45c58fcca0332ab480c4ecb8b8e3b2a595c9bd064e337a80ccc9f16322ac46ba901916563a2c6578c8f1a0a26ac2af8c4b19462acc6638a1f1596316c58c8c9f15962fe45588e8b191e26ac6258c871aea40645598cc7143e2a644d48a9718ae2d0c4de8b2b195e34142af8ca31daa1ab467f8573152a2a3c62e8cdf19862c7c7a586c916763ac46a587bf1601316e6508bf9153226ac4d48a9718ae2d0c4de8ed50d5a321c67f8573152a2a3c6c58cdf18b6330c58f86c91d6225b4576c77316012b2e64f8b19190e40645598cc715323a2c64789ab13522a5c62b8b431562312c4de8b2b195e34142af8ed50d5a33fc54a8a8f1596327c58c8aed15d635d46778ac71a062cac7458caf1a0a157c6518c8f13562ac46258e271f392b2e6508acb18ba37fc6618b5f163d3e7658c8a99135626a454b8c57168626f47ce8b0b190e33bc68d8ac9158a347c75985951ea22fbc0d78d71197e3fc41734f51953226ac4d48a9718ae2d0c4de8ed51bfe3d4461a903c958f321c6ba8ac71a3d420651d90809597327c54c8e8b191e26ac4d48a9718ae2d0c5958caf1a0a157c6518e2715962b245628bef09c60d3c59d8cbf19b633d2563cc9f16322a647458c8f135626a454b8c5716862ac462589bd1616321c5958caf1a0a157c6518e271aea406468d8ed50d5a15cc5658ac7158a3acc7e78b19193e304454c8e8b191e26ac4d48a9718ae2d0c5b38ab1189626f45958caf1a0a157c6778c3d193e2c645588e8b191e26ac6258c871aea40642b98c71028a21846638eb11ed627a2638cb19193e321c6ba8d1b1d662a647458c8f135626a454b8c5716862cac6578d050abe328c5588c4b1c4e33bc5648ac518e202d46668ce91ea22fbc0d78b3e98e3327c58c8a991d16323c4d589a9152e315c5a190191daa31c47c28ab3198d30f661e8b3a9f9f32847e78cc70832352c6b28b011d621aac0518dd7166a15245fb4f51953226ac4d48a9718ae2c2c1618b43137a3b546438cff152a2a3c7a88ba71b3a05647c84c7195962b145f7836119e93a2e58c8cef15da2bac7458c871aea3b546389067202a))) (q (q (ReplayFast.packedGroup 6 0x37848478f771b8e149457c4e0799f233bc6658ab316312f765878cf91b5e2db41d68c9b1946157c6828c891d92378462590131ff63f8e5498fe316152c96149900694df2c3c67c8daf14de2c945398bdc9a832ccc51c8e169e1f046470b4b71961e2a4c5488e66988327fc4d54fa98eca3b44708500b96be088c80550399e7a40e27e4cfc91ae93cf66ba8c231f91385e6ba8cf919ba361463d4b6d99f23d6c79f4e0f995e3b1c6178e0f206e35a27c4c1271b653c967648e311c5e3c945b68f889b9f2c8c6b0ce31206d32964e989d9163d3ef67de90651e7e32942af4aa78a921a9c6b08aa6987729f41478c3b1b2e2c1c3538aa91e252a9e5878fcb0ace11445538dce9a5f2ba465a8d331a5e32527b9cf731ae9404e62590131f1e30a65338a711fc630a26c6cc7918462b2a635cb1918ca308c5654ffb95222a2c645cc8b202527de5878ced15ee3da273cca4f1a5633ba707ccaf20be3b1c5498a91185e2f7258fcf2d206e2c7c6618ff595262a445ee4a459aea29146d78f75184a325421b901105c22b9c5e98ff494932c3c5248c6515960eb464d8ca29f5f258c7968b6d206e3eba820cad515f927fe0a48cf919de27fc6658ab3163131166448ec91c622aec62549ff9aea2c3c0a484bb19f233bc4ff8c450f1e41546a78101141e3d6c79f83ad1936328c2af8d05208236146d78083185a3b9c5c08b8b1c1e2c3c6ba8a0f13fe0404622878f1dce30b45c58b81029233e46778a4f1a5612ec82a8d4f17a63d6c79f83ad1936328c2af8d05208236146d780831cf227444f3829313ee10f4758822b1ff60e9c6358c0f1b1a30246138a391c2d3fee5598b189c1f383c1e98ffb1812280458c83a7184e28e463d897b195e3b1c6178ab118953fee5878d75029233e467789ff149e34ac6c28e0f04463ac411583d313da2f4c6d78f5b1e7e0eb464d8ca30abe34146448ec92082295c7fd8e311f72312c55a8cae9ff72c3c5488a93029233e46d78f5b1e7e0eb464d8ca30abe34146448ec91bc2050c1708c310cf6001c5d28c9312c6125c59c90471b5a3fec64b8bab1bce41ac6584a5793ca417c8098ab5189536366448ec91b3219ec0038c931b1a0b847118c4920ca3f7e55a8c4a9c472c3c5d48fbf179e3d3a6c6cc891d9238c47178c4b1b1a3b1a4ffc14919f227fc0a48f5b10be34747118a5914aa283c6778c450f1e050c5ca8fdf161e35d4622878f029233e47ad885f1a3a388c52a8f2b14b2295c6d790411e7a3cfc1d68c9b1946157c6828fa91d52283c6778cfd19123b246c280831cf227444f38823200e310421e8eb116e22c3c14f8c031946157c6d782e117fe30245998bf9196a385c44e8f0f20ca2af43f190991d6e33b25b8ce311562312a7efce0f13de27c47738fdf16e235024ffcab316312ffe5ff8c4b16b235a481b8a7d0d8a32ea5accd05156a32ba5ffcb0f1a0a32246178fa71d8e31fc6578c630212357433d80071f7e324c43a8f4e9c4735d47118e0f029233e46778cfd1b0a2ffc1498afb1d612ffe7118e0f1aea052467c8d8510be3d6c622878f200e2ffc7588cef15f633f278acec7185e312a711c14919f23d6c42f8d1d1c4635d40a48cf91b0a088c78a8eb09c47388c0a48cef188a1e3c73c8ccb14762d647ef4e2395662c62500ccf907f632d2723ce311895422e8458ec69e2b05246778afb19f929465ba8a511dc13ea650781491eb6217c68e8cef188a1e3c25d8e7902862e547158d4f1e562e345cc8fa91e2a3b844fa8e0f13d627bc7238a011c45383e587814919f23d6c79f83ad1936328c2af8d051912423c42f8bed1cad2d665ba8e229d532f1c5e28e2f195e3b1a79ecd75029233e47ad885f1a3a361479e8ea9173e337463d4ea982923d6c42f8d1d1d522d645c58c450f1e050c42f8b951cba418478a8a551c8e27fc7074ea9961e05248478cf91eb63cfc1d68c9b1b5e31143c78ea919ae381a5f6ccf91b5e2fb279ecb0f0292423c67c8f5b1e7e0eb464d8daf1d52204446f8e079c0e3cf44d44bed93b22fb2820c14919f233bc622878f20822e247ef8ab316314106587814919f2410480c8b6d12c640dc7ad8f3f075a326c651855f1a0a32246778daf177a312c6fe8b0f2082258c80c9037029233e47ad8f3f075a326c651855f1a0a32246d78b6d168627bc5de8c4b1cf2385c67784bb1d522ba460e8a3f173e38846658abb163137f667e8dfd029239e470b8b89142a33bc62280830f1e332c51c845f1dc229846134dfd95762c625a1cb0f203205248478cf91b5e41045b68f5b1e7e0eb464d8ca30abe34146448963206e2ef462589a9171228546778c450f1e217c72b89f51dc2332c55d8b18a0332c3c6ba814919f23d6c79f83ad1936328c2af8d0519122e2450a8d8519de36bc80c8b0f185e052467c8e791c2e32d46d78f5b1e7e0eb464d8ca30abe34146448ec92082258c5c48a1519de3aa44318c450f1e12ec5a189d119863f2c2748dfd149e2c4c69588df1c62301c7158d4f1dc22e6c1628a5f164d37f6587814919f236bc8208963185e3d6c79f83ad1936328c2af8d0519122d0c4e88cc31f962a4c5488ba51cf2385c7648cef1d52217c67e8d1d08d628fc5cf8dfd13de237c7108e311db238aa6fec14919f232d45c48a1519de31143c78fdf1dd23b7c58c8c131c562fac49185171bf9) (ReplayFast.packedGroup 6 0x3efe5878fbe9d032c3c7404b3b961e2cea758ceb11ae93dd67ba8d7499472c3c6514e91961e3a4256bcb0f15ad31ee63d8d74974b2c3c5d24ca1961e3282676cb0f19d940666b0901899bb2b9c7894a61988631fc6604eef961e3bbc4b18cf91b5e29845448cdd19da310c63f8d3f1cde35145568abc9cdf2c3c66e8cf91b5e29cc5588c4a964f2c9c4d54cdd9aea29845b683ad193633e46c28de71d6e33745878a0f16da0eb464d8a8919f233bc6d78ff91cde3b1c6348293200e0bc47558ab316323d8458789ff16da0eb464d8ca30abe34141238bbb155a32ba7b0cf61196933767588cdd1aea33e46c28eb115e6350c6ba8cf91b0a3ac45798bd91632302450789e519de12ec6a78e2b171a3a0c5668c7b14723af47d68e57097633bc6a78b9b1c560bc42408ea31ec62c3471e87f11de5395e77088231cad3a0e67c8cb499bb325c66e8d75141e27947778963134a33e46c28cef211e3d6c25d8c7b0ce23a0c6a78e2b145a2e345cd8ab3163228e468e8f191dc2208c7024e839aea33e46c28c7b0e6a2a047418eef12c619c45078cef1e1e332c51c8f1f074e3af46138b751af53c7e5878a0f1dde258c3388f0f19f233bc6658d1d147227944d28daf16da0eb464d8ca30abe34146448ec9211e3d6c25d8fad19fa307414f8b9f1e323c7c3518e050106317466b8d4117f22ac481a8e469d072acc58c4d1d94723d6c09e82f11d562c346138b9f074e34726a1c59519692f6667c86f719692bce67c8af310c21cd45078a8115123bbc4b18cf919de36bc25d8ccb17b2350c7638d3f185e208c7418cef074e2bec67e4e839d9a353c23a8e8305e235f46ec8e2f18722ac46254af395662c626ecc47502b22f1c6ec4e839046283c66b8ee11c5e2e040ac8dd89a872c3c4308bd919f233bc6658eef16da0eb464d8ca30abe12ec63f8d43161e33bc6658b6d075a326c651855f1a0a208c72b8bbd155a32ba6a1cd4318160e9c34d8cfd1a0e32d411d8117108225cc6e9823f166a3a0c2a488ff15e6145c6ed8c631a9e30047958dfd1d45350e5878cef1996283c5b683ad1936328c2af8d05155a32bc5c48bbd1a852f666ba8cf91b0a33bc25d8a0b147628e460e8bd918f53b366778ccb171a37f46a1cee11a86309a5ecc5c717b23b343424f61961e35d467c8b6d075a326c651855f1a0a36145668c7b1472309c5de8aad195d39be6178e6f161e27947b08a891dde258c67c8b6d075a326c651855f1a0a36bc4de84a11a022ab45598caf1632370469f4e6f9562312a6e0c64b1fb13a8e3c78ea3171a37045cd8e1693432c3c5b683ad1936328c2af8d05195e26844d54f6199de3fe47778963134a423c7ad86a31ec239bc5924a6194c22ab47004ebd82023af2845d08b1c5d395e5078b951dde258c087817d184e2d9c4d2908f1eb617644708e571386359a516c76d1c2d380658789e719f236bc7008a2d134233047718cf916da0eb464d8c971e1e2acc58c4ee399da3b8c55e4a2d961e283c67c8b6d075a326c651855f1a0a36bc5168c2f1d8e26ac6574a2d961e38045078eef13ce258c4d28cf916da0eb464d8ca30abe34146d78a2d19da325c4d58caf1982270c5588c4b07a626a4835895f1b8e225c7038ee6945b283c4ff8abd17123b924d0cb0f16da0eb464d8ca30abe341463f8caf18862c9c64b8cec935727fc5c48ee49c0338044d55047892e411a4d5cb0f13fe279c67c8b6d075a326c651855f1a0a36bc4d58caf1d8e330461789a11c0e33e45168c2f1c7e33c477789631386283c5ca8b671b8e1d9444b8ee705e2281c51c8e169c7f2ac46254a2d95662c624d0c3d31562312a678ceef12c6270c6784e01961e279c777896319f22db41d68c9b1946157c6828cef1b5e380467c8bbd15662c62700ccaf18563b1c6608c43185e270c6768de71d6e38040a284871632312c66583d319e2420a700c9e71dde33e47008d751dde258c5af89c31812268467c8d851716237c5168c7b146638fc24086f30d6239747914e019c5e05647008cb499e31a8c7378cf0945b2fcc7778a2d0b8e3ab457282e71c0e41846b8878f18023cda756ceef12c633bc25d8d4f1c564184178878f1d5a2d5c74f8cd51de9380677782c318120f9467c8cef0976125c7f387871566367458c860d1bfa353a771ceef12c62d7c4e18b89141e27fc5ca8b671dc6385c0e78a2f14663802530cb0f19f22db41d68c9b1946157c6d78a0f155a41945308bbd15662c62593c5f91c2d29864ff8b891dc93b2e7fa8f9295cb2b945ea8eca968733e444e8cb49ddf2c3c67c8b6d075a326c651855f1a0a36bc7778aad1c1d26fe5878e41141e33e45b683ad1936328c2af8d05191236bc73b8e7b1b36401c4df8b1e9bfb20e470b4bbd88be385a80ccb0f19f236bc5b683ad1936328c2af8d0519123b247c88e311fe93af651c8d86947f28fc5cf8b8919de332c22f8ebc9ddf27fc67c89ab1c2e117c5598b189c832c3c67c8b6d075a326c651855f1a0a32246d7843d07a62c7a733cb0f19f236bc5b88b6d075a326c651855f1a0a322462590131ff62a347334f77941e27fc7d5506b96be0f4c4df8cef1c7a41ac7bb8e4119e229547fc8eeea07f145c6954cf192be19045078b951eb63ba4773903f19e126a658782f11afa12044df8cf91b5e2db41d68c9b1946157c6828c891d92)) (q (ReplayFast.packedGroup 6 0x39de73d8e77141e39e46cd49e39a8215b473d8eef147a29d45078b9513c62d9c4e28d6714de05d47208e79137d29be77789c514de379c5a18b6d075a326c4f58c9709c62bec80c8b5b1cf9278e5378de7168635847778a3d14ea33e45b683ad1936328c2af8d05191233bc6d784bb13c627ac64b8f0f1b0e29bc5b683ad193629d47778a3d1bce2d0c4f189eb192e3c3c5e28be71a8215b473d8f2b1c7238ec5078cf91946157c6828c8919de36bc5268d2b16fa33e46778a4d1a5629bc6f38daf16da0eb464d8ca30abe34146448ca516862f145f38d611e5629d47648eef211e3d6c60185a9081e39146588cd70d2a2ffc6e74b7d9c862dd45be8a511f0e2fac4118faf13ca237c5888d751f25361e60e8d871716399c7924e798a3a3b9a80cccf91b5e2db41d68c9b1946157c6828c891d92406257dcb431ac2399e81f8007156a399a6a0cd411dde2bfc51e8a0f19f22db41d68c9b1946157c6828cef1b5e12ec57d8e7902020e9c7668c271932353c6048bbd17f205d46b08bd31ce632bc6158ec7188630bc6768c4b1bce325c683847518763e4c7c48b0f193e2a9c7de4afb99de2bec67e49eb93d6339a525cb89177a3bda4f1d08f19f236bc5b683ad1936328c2af8d0519123b246f08963194a2be45078cef1dde27040ba8e410a4a278c51e8a4a93c71a8c6cd49eb96da0eb46778eef09762e0c5eb8bd3196230742078e429ce72db41d68c9b19f236bc6738c9714e62ad46254ce7978a358423a8c31000e339c55a8e6694eb283c4ff8b6d075a326c67c8d8519de36bc77784bb11c229d45598b19147a332c6a08e731dde238467c8cef15662c646658aff147a2db41d68c9b1946157c6828c8913d62fb42408a0f1b5e423c7ad8b250b1237347d789e31666387470b89c50d12184c51986091992128a739ceb11ac239cc6048d431686309c64b83a719da27dc70b8fad157a0d8460e8b891b46241c51f4e73890233e46778ab31632332c7958a75141e36bc5b683ad1936328c2af8d0519123b246c28e7313ce335c4118b25200e10f48458ee11d622e2468b8cf91b5e0b8481f867b000e324c7118cf916da0eb464d8ca30abe34146448daf20ca2ad48094d179c5e38c47638c4b156a32ba739ccf915662c645b683ad193627ac6d78cc11946157c6828c891dde33bc66584811f5e27145b3908f17da3d6c70289e3141e39cc5568d171dc13586677829f045634aa81fccf9207e32d253accf916da0eb464d8ca30abe341464489eb17da12045078daf1dde423c7ad8e2b10463ebc4f18e0516ce2714739508b96da0eb464d8ca30abe33e46d78bc71782422a739ca0f172a3bbc7ad8101021e39cc70e4e2b99de12ec6a78e2b14e927ae4f58cf919de332c5598b18a07f0b846778c07207e35724f5c9e513a623842408a0f172a33e45b683ad1936328c2af8d05191236146778daf1dde12ec7958e0b1d623e0c1e989ef13d635847708c2d17d63eb467e8c1d20be35844f589ef13a6283c5ca8cef1dde12ec5888d4f1732409c78d8b7f16d2385a82fcf932026417c5b683ad1936328c2af8be716b1417e82f89f91b922e7c70b4dc9a04e3c6c5bf4b1188d627ac4f783d311be27445b683ad1936328c2af8b1118fe310c6318ced1b922f045a18de702120a7c7778a4319f22db41d68c9b1946157c6828c891b5e2ec46cc8d5d17062f5c170847518c232c47928c97033623144e74b1199f236bc7638fb9185e0b846258ff5092e2c426e4c29f08d60f4c46f89e513a233e46d78b6d075a326c651855f1a0a322476481091b9231fc6578c4319da26845b683ad193633e46d782e10f4a3f2c5ee8b27192e350c8238c451ab926864d08e31192e312c23a80cf154e36ca6e4ccf91b5e3b1c7dc8c2f05c21e946258b111fe93f2e5888b711f96120c0b58dc91b660bcc5d74dc98c623722588c45116222ce26b0c9eb13de0f4c46f89e519f233bc6d78eef09762dd45c08b8d1712353c6b084bb19f233bc5c68d4f17122e041e988df13a2283c5b683ad1936328c2af8d05191236bc7778fad17a608ac5008b19147a2bfc6a083a7184e32646048bf914ae3c5463f8c4319da379c64b8d071372049c6188f131b6535866958c1d148631840cd88c51aea3b1c6178ab1189535d614f8cf916da0eb464d8ca30abe34146448daf18fe32bc6218c63168633b40848d7517622ad48094d759bce33e45b683ad1936328c2af8d05191236bc7778d991aba2f5c170847519623c944e78c96976325845488a930cf6001c5d28e6502f22ec24e7c34f139d2ec61c78dc29e273a6442e4f15897633e46778b8d1a9e2e046d78ec71f7230bc1708c4b1fea30c459c8c459926001a500c22b17a633e45b683ad1936328c2af8d05191236bc5008a5715262a4462282e1186219ec0038ba519262ab459c8caf1e293e0e5078cef1dde12ec7748ee71f0604047d68c1c9c173bbc7ad89190446382a6a0ca0f19de3bbc3748f0f19963502736ca131cd926865f98cf91b5e38bc4d08ec697b72f6c4068f1299cf19ec6738cf9176232d24dcceef147a2db41d68cf91b0a300423a85330c6e3ac46588c6d098616246e6847301ca3aac4dc4d4399f2350a6c3cfad1dde28f40808d8693b72c3c4ed4d3b9a7635d26afcd5f1ae929ce5878a729e5f2c3c7974dab961e36aa7e5cb0f1f95) (ReplayFast.packedGroup 6 0x427a849c5491c9636bc8088c4f1bf211ac8498db31c163b644f38a8904a233e449d8d13075a326c6bf855f213e33b475b8d2f18fe318c72e8f2b1e86410438c8935192e414c46f856b20a22c745bb50539c66414a697ce4b1db2279c5448d2e9f3f3e7c6144ba18ad6397284fcdaf188631fc67c893b1f72306484f4d2f9f7234ba7f4cdaf19f209dc68983ad193629ac6f38c97196222e47f48ba116c22d747624ceb97a62b9c21b8f049c2f36bc67c893b143a3d0c4fa4c4f94e229b46d78ded1c96404467c893b189e2f0470b8ceb0c8637e471a904114262fac6d58e4b189e2f045388a6d1b5e37b470b8ceb17d634cc3218c21202237e471a9041074e284c5518251154a2a146e282b3181e279467c893b1a2629ac6368f431dc238945c58fe49b57379c6d58f4317163b8270bce4b17822f245528aa11752382c6fa8bd31bf1313e6278e171c9635fc2af8a6b185e2f1c5e28f6d20ee3b0270bca7114da36bc6f687b91c9633e449d8d7f0abe283c70b843d1e9e385c21e8daf19f224ec66b8a7114da37b472590111c6a37e477f8ab118513d3e8208f431e5627d46318cb7171231fc1708c2b1bc63d3c6f087a9185138d65e9828f1c693bfe5388a6d1b5e37b472590110cf61ee42cb8d7f0abe299c6f08e331bc60b845d48dad1dfe41dc41581c51ab9385e6d78cf9127629ac6178d7f0abe3b0463f8c631e5641dc7a18ab720813d0e6d78d3303861f1c7a14f6d9b5e35fc2af8cf9127629ac66b8e3120ee378a627ce4b189e2e045e08bc51ed9313e5388a6d1b5e37b45e48e4b202215243dc85971a260eb464d8aa51542299c62782e117523d3c6fa8dad17a637e47058eff1c2e35fc2af8da11b5e33e43568a6b185e31fc6f18ec11bc2423c3d490751851385e0f090931d6e385a627ca6b185e313c63f8de31d822db47184f6d9b5e33e449d8a6b185e35fc2af90771d82283c7b64e0b84a23062847cdaf19f224ec7018c2a950b392c6d78ceb0c8637e45e990110cf6165c5338033150a1ecc6a44ceb84a2165c7258aa51546299c6754c4f84a2165c7258d7f0abe2a945518a671cba283c6318ceb14e229b46d78ded1c96404467c893b1a662fac7738643184237e43e38bd3051e38d48204ceb99c233ac1598a849c6b2b7c7824e6d9c9636bc67c893b1a6635fc2af8e5d141e35ac6318ee717d604047bd8c20a06f40dc7ba4da19cba318a70bcced1cba31ba697cde31b5e2ba46128e4b19f229ac5388a6d1bda35a476c90231c61306672586431ef540765c68a1b1dd13f667ec8cc8a06f28446d78cf90d5a1b2481b4b998b522e6480e4e4b9566392a829cde71b5e33e43568d13075a1c6461489c120a5354e6d78cf90d5a354c7a586a4a0eb270483a4e4b9b5e325456a90411c9634bc60c4e4b9b5e32548208e4b19f21fd46998e17171a36847258daf19f21fd456a8ad11cda28e463c8c7a9b4330845748da1184a3dd45cc8a3b210238d40578b329c2f284c8204e4b95aa2b4463c883918f53aae5e08bc519fd372e6d78cf9127635ac5c48c2c9ca731e463d4cc99d822a246b44c399dde1ab44b18a671d8e34fc6178c391c5d268e7778429138a2d9c4d18e1107ae1b340e7853b1b4633241b68e53028e372a81bc9c11122337a7d5ca111f553f6639d8fd893eb27d47744d79978e04cc61849f593ea3b82585cd79161530e661c8c4a9d973b1c61790371d95354e4e082411aa539ee28b829f1ab92db6777893b19ad3fe663c8acaa0ef31fc77781491a0a41da6a0cbc1021236625d2ca9315222e926c6cd8d19692dde4b18a9315222dda53acacb19ee3f146104f5b8b2a363465a4f179a0a3bbc0a48c7f195e3c5c6314e5d9dde24ec72e4fa188ea1a547d04eef99f233bc7778f5b141e29d46a08ff916da0bc473d8ab31d562c6451e85891b9a2ccc7258e171462313a5b6ccef1a823fe453a8b6d211e3d6c5928e0b1c8935066a08cf919de332c5598b1896db2db41d68c9b1946157c6828c8913a62fb26a0ccf91b0a3ac467c8d4115662c626a0ca75141e2db41d68c9b1946157c6828c8919de3bbc8478f5b097628f46a0856d1d5639ec6a78a0f13fe33e46d78b6d075a326c651855f1a0a278c52589e31a8215b473d8eef147a29d45078b9519f22db41d68c9b1946157c6828daf16ce271473b8d671c1e283c4ff8b89177a305c7704e0f995e3b1c6178ab11895292e4b18a4b1c1d353e6a78e2b20aa208c7258b991c4216a45f68e4493c735042b68e7b14ea423c7ad89e312c626947c18d410ada278c4b18e77134a2d0c5f38e7b1e563bbc51e8a7519de423c7ad84bb19fa29945318b43178a358467c8daf13ce335c7d982e1207e19ec0038c931c462a6a7d9ccf91b5e2db41d68c9b1946157c6828c891d9238c45588c4a99fb39144f78cfd16ea3ecc72186e9183a2f4c7394fb399f236bc5b683ad1936328c2af8d0519123b244b189a5211e3d6c72288df1f6627bc77789c516862f145f38d611c6e33bc25d8b751c8630745e98ce714ae3c5463f8c4318c633b40bc8c971db6138c66e867c99fb33e42b68e7b1e5629d45078b6d075a326c651855f1a0a32246778daf1eb63b846168beb19fa392c5888a569f07401c7c18e4499bb0f5c21b8cdc9cef283c53a8b671dde28f45ca89c51ace26948478f5b02ea39dc1e9843d1c89)))) (q (q (q (ReplayFast.packedGroup 6 0x37e46038c529e873bbc6f38f4319c63e046518c970abe37447368eef1bd22acc58c4e6d99620eb45658d05195e3d4a7a1ceef1bce305479f83ad193632c464b8de915662c6260ace5314d63c9c7e38c15162a327a7c0ccbf16c63cd464d8cbf075a2e8c5658a231a21344e3fa8eeea0ff23047774f3584ee3bba614c71d1ddd378e2148eee941324ec7774a6b82923bba67cc2091ddd3b463568eee9d97394c7654a5994b23b4a826ca2114221ab466f8dc71c121d947088ed120992d2e5b189bd169539765408f009927394c0038c930cf62e9424b8bae98c7318c1e98e5c9f63394c5b38eef0d5a35a47638a21138630bc6258fb1142238443b28dc69b5f328c2af9076a0ab3bbc49d8d33192a41546104d7f9946157a820cae91849394e7298ab32081394e7298d7f0abe36bc6828cf914d6282451e8aad195e378c6f08ab118523cd44e0817520fd28265048e531a260eb464d8eb719da2ab47c04a0994123d0c55990409413283c5048c091ca635fc2af8daf1a0a33e43fa893b1a6639b45c58be31dc230b4657817d18422adc5749041184a28ec6134e6d955a394c6bf855f1b5e341467c893b14d632bc6f18de11c6239b44e89007052642647ba8c2905ee3122736cdaf19f224ec7958d7f0abe394c6158c631a0a32bc5048e6d1d1e392c5358c2f15aa2b446648ec11a3234dc732888720123dd48088d251f462d146fd8b0715ce3c2a804ca0f1b5e33e449d8d3304463ba47738b7516e604046108ae9201230925f1cdaf19f224ec5f18cd71f724182504ca0915664102504ca09155a36bc6998b851c2e3d7c61050999b5e33e449d843d200d31267258daf202229ac7188c4905c242625c2cb8116ea394c6bf855f1b5e341467c893b1a6629ac6178aad195e30ac6f18b8b170a38c46318ab320823d0c5228c2115d230646128e951476387c8018c031bc637845358f3513de30a46b48a7f17523c0a801d0071dce332408789f1157129167258c111b5e33e449d8a6b185e04045228ee7164a088c6644e179b5e394c6bf855f1a0a32bc67c893b14d630bc7a18e171dd23cac664900304463dd27afcab11ca635fc2af8daf1a0a33e449d8a6b195e378c6f08b131e6a30a2801ce531c9635fc2af8d0514d630bc6578c2b1d823ee47d18c62948f3c4c6ae4e539ca62acc8204e539ca628346d78cf90fea05246998a4718422ba46128a3b1e86309c1238ef8948f36bc67c893b17123d0c6164cef948e33ba68dcd1b1b2210a48014d1b8c2a346c25d8f5f19ed307660e8cee9e8b3d146774f479e8e33ba729cad515a2117c7294e6d9cda277c6158a0d18fe313c7ba908f1ad236bc67c893b1ad6088c61b508f93be39b463f8c4f1eea29ac61789e519920a4c84749df9cda31fc6f18de11c96277c5e38c4f1eea1ee42cb8daf19f21ab468983ad193629ac6178a67154a31bc7368c7f1bc637847ec8ab5185131be6378de71d6e2ad46148a1114e227947998cc9128e1cec7ff4a719c96277c5e38c4f1eea20d413f87b91b5e33e468983ad14e229b46f68d6920f632c45eb81331b5931be6278f751b5e33e449d8ced1e4231ba7eccc4f1eea36bc67c86ad14d630bc44889c11fb2313c81b4aa59c96277c5e38251154a29c45508a6d1a3230646f68df917922ea45e98df49cdb313c7ba82511afe157c6d78d0519f224ec5358c2f1e4235ac7368c63164a088c2508ebf199230a46858c4f1eea36bc6b58a0f04a2392c67c893b1a662e246e58ee118422fac7bd4d0b956a32ba4efcc4f1eea094453589df1a1639b24efca6b18fe378c7188c4f1eea36bc67c893b1ad6277a6d6cbab1b5a0c0c6428dbb092636da627ce4b1b5e404433d864d0a92021c13f82510f7233e40698d13075a326c5528aa115aa313c8498bcb15d22f4c6758a9f178e34641708df5186235245d58c091a122a1c80283030a5234545fc8baf17e20a8c5a98ced1bce3adc64b8cb1117233625a9cc091c9636bc67c87f50d5a2d4c67f87a9038a30a48208f4318bd2a7e7258daf2022424c5e98ae91796313c544867b0c9a15241288aa515422b5454f8daf1a66424c5748c211c962f4c5e58c4f13ce2a248088cf9127635fc2af8aa51542283c0808fef171640cc6168fb91e86410456f8f05101a2a0c6fa8bc1178a41da7f7ce4b21262f4c5e58c4f151235fc2af8a6b154a2a847188de31fde1a545418df517822f1483b4fef9c6619ec725909317a636bc6998ae9184233b46bf901119d6344c1d68c9b1d6e3fbc62789e714d63f947188de31b6a27540808a0f1c9636bc8088d7f0abe341467c893b1a260eb464d83d31aa6416c76f906d192e3e845c08caf103a30c26dacc2917962a24326854919f224ec2af8aa515422b546da880d150637d45c08bc1178a30b478b8f43181241046ae87191a1214a46d94db59c9636bc808909319d6344c1d68c9b19da3adc6f38bd30a9233e43fa8f051b6a365c56f88fd2082341c7a18afe953f2a7c7558e4a953f37d45418695101a35246da8529153e2bd46845093989e279c5448e4b1b5e09442cb8d13075a326c67c8a6b14e2299c6128df908d63b648498c010d2a11d43d9909f1bce3fa464b8cb11832014c76e8df10bde32dc7cf8daf19f208246bf855f16ba2e8446f8d56974335a458e8c7f18522e846314f9f9fca38cc7cf509f99da) (ReplayFast.packedGroup 6 0x2ee46e3908d07a615ac6624dc7972a26f46208b31145e40e2777c6d30e9233ba592c9dd1e7e35ac5924b4b96962acc6354b4b9952303465e8b4a9853028c6144b4ba072258c4de8ca90c96284451c8c990982362a80dc361203528865af8dff144228445b38c970ce22d2c1e98eef1c12371c59583690eca29647084ceb98962db4796501da03a33ac33d85491b1a40e47a98c23183e3d6c44e83fb18d628647c08c9f195e34142af8ca3194219c483c8de9170632fc27e86951a922f1c7ae82f71b2d307e33d8c1f08ea357280ecd8d19d6145c67750619eba2b2c830904d83861f1c7a15061941e41846258ba7209a2dcc5af89f51ea941867648e3116da418446f8f2ca09b26f46ff4f5d9eba42745d38c4a9e573cac5a44eefa09a3bba5a5cb4b1ddd2826504901c93eb28244fa4fab94d63eaa711ce531c45268e53589a2974b394c5d24ee594d63b92778ca6b1de13cae5048f2a9ff7394c7fd4aa79ca62a9a694ca6b1a512dc67298b709e6b3cd45b04ca59ca63292528ca0914a142068408eee963f394c58f4cc19ca633027d7ce531f5d415e5359056991b41fc6464b2594122c92805d00b1ddd3ca67948eee937726ec7774bc397863bba6e8cdd11ddd406e80d8eee9bd337a47774f4b9e963bba80ad0151ddd3f867298fe09d4329ac7504e499c923bba595ced116553a2e7458eee95ff344c57f4f2194123c827b7ca6b1edd3f4e7e98eee9e5f394c7974bb994122ee2839ced120e5379e6f38ed121053e467298f90974f2e9c7774fd79fae3bba796ce531e59380e5048e02a11b42347774fcd9f9a3bba58aca6b162936a66d48eee96632cc47775051a0a23bba6e6cd131b993eee5048fbaa0db28248364fc19f823bba837d06f1ddd416e82d8eee9f7f394c7df506194124182811d0231ddd2eee5358bba9d03394c7404dff9bfe3bba560cac11ddd3de67bc8eee9c1338247774ced99c633b2658ccb11bcd3e667cc8eee985b28246164b1394122c4a793ce531e4d3ade75b8cec99e733cc6764d3f9ca634fa748ce531d212b5e7298ad6992f325c6764cc39ca6330a763ce531d8d3b267298ec89f4f394c7d34f559ca63d5279ccde31e71385670a8eee9c3f387c7774e119c223bba7cdcced1f363bba6d1ca6b1b4531de6f18c769df329ac77c4ef794d63bda5a6ca0916993ba65048ee89dcf28247734dc79da2371a5feca6b1dc93b865048ee09dbf282476f4f319bc63cc2688cf351a2132666898c989667344c5994b37a0fe2cda613cd13184d362e7688d8a9ae73cd46518ca1197e35cc5b1834f1b2229545fe4b6f96de40e27c0ce5314d6284c7c08a3920713e067c081c31b223c9c64f904117123bda7c0cf81143240e27c0ce531dde282479589631d96284c64f8f81195e3c9c2af8b491e7e2a546c88ca3167640845048e530c86284c60189f11f5e27d466b8b8d1e4a40ac170829f0212291c605869b16021efc4208b40a043420470f90212056294465f829f021205f434a84fd148f344c64c8c2717f230245238d9693e3282477789f113de3b9c774810f15712e667778ca31cf611d434a8b989e1b344c5048eef141e2e545b48c2702fa0afc7708e1116ea26c478649e1a13a278275ccde31452288c75c4a5d9a26284c1d387c7184d3f563dc867b1b2a2c1c56d4a1994d6286422f8b891ded3d365358f4c973332846f48cbea083117c81c4c119dde304482a904100362e625adceef13ce2a244b181591bfe2d6c5af8fd496df3bbc51c8a1308be2dba5bccb7516f228d263acd131666297463a4f699c923bba4e6ce530b2a195c56b4de79bce33b265ecd6b0e9a2c627d2ceef172a28747d24f439e8636126a8ce590caa354251aceef14d628d45188cbc9c3729ac7778b671c32386c4e68e151ed2368c51581cf146a38427b4ca31145533b65588ced1ed22ab455e4f699ca63b445358f6914e6312c5088c43137a371c3788bba9887394c5398ced1ca6312c1e9843d1982310c63f4f699ed2394c6768af699bf3b447778b5f138637fc5b38a210d9238245088cdf1f52371a7c2c0cf0ace3672662ce53178e2f1464f8f54985330a464d8b01075a2b2c5128a291989329e64a8d84a13b394c4eb89dd1e59346e7778a41182633bc14f8c6b1952162468d8b9f21393fe67778ff91f0a329a5c7c8392071314e7a58eee9e8734cc67cd0411841322e7298c8a983f3f246c2867b183e33e47298eef1f923614600869505c22ab47a18ced15ee314c7b48b5b157a40545c78bc31ab62cf44f68a60983f39ec60f8bc51bba37e260fc67b1cf6307c1158df8983f307c33d8e7b15c219ec6518df91936301c75483ac95c3157c7c08ae108be2acc58c4ce18ebe338283cceef147219c483c4ddd97a608ac6184ea9982a2b2a570ca6b1f0219ec6fc8bd318622e045068ef69f03258c7658d05195d307e33d8e7b183e08ac6fc4c1f983e19ec73d8f8115c20eb464d8c971ca63bbc651855f0cf637e45e98ceb18623adc8288d051d512b866f18acb19de288c5148f53045632bc6758d050abe2cec5208eb9938a0d843664f819dde19ec73d8dd11942325c2af8c9b075a2b2c6778f5317a608ac6188bc120ed307e60f8ced1e7e2af41d68c9b1ca619ec73d8f811dde29ac6e89015171e2f0c82b89c516323ae43d8879715c233ac6ee8df89f03)) (q (ReplayFast.packedGroup 6 0x27947c789d718723ba464d83ad1e7e304481589c7174a2e2c5269023152a3b647194b8b93ca3e3c4e38ba50cf63ba464d83ad1872275c79f8c112056283c5658f531b223d0c5c58e33180e31e24e3cee919360eb44eb8c391bc23b2456589c712c62d7c589896316be3d4c7748c9b075a275c79f8c39182240ac8088de11d923224682855f13ca3e3c46f8e33178e0b847e98ca11eb6411c0ac831b19262bbc6188bd515ad2c4e70485a91e8641b45568c9ea047237c8114b8b9716237c5894ee9940a378261ccde118723ba446f8e3313de3d4c4f28f8f1bc2275c79f8acb1d923224682855f16763eec5278a9520aa2aa421b822b1b0213a46038c789f7734cc7a18c2108d6014c7dd81c3156631aa7ddcfbb1e561e948408b7107ca39aa840c007156631ac51d90811c3e40ac5c1901105c2352261cc3ad19363b246448d051946157a502cca30abe34146448ec89a9304246a44ee99bc2275c7748a0519360eb45658ec9191234142af8c390f8e2acc5244c399e86070c5598c6a940b37847648c891a0a328c2af4ee9941e37847748b891d922ab464f4f5393ae3d4c1d68f3f159632a41118d6b141e28127a9cde11d923224682855f1936328a502cee91dce2dd45b981011e8602e47048a051c3d35fe6bf8c8898ff31fc7244d7f9afe3412724ce4919360eb47a98ab1187240e27a9cf531c92326c1d68acb1d8e2acc6324ec79c92326c1d68ec7185e2ac46258acd02ea287c7a98acb209a326c1d68a3d1d96258c4e28f531e7e34cc5b38c99074e308415f8d20959b2b347638c2f1d96258c6c58cf31562312c4de8cc10ce237fc5b98a931f9933067248c9b20720eb26c5ce491ea6326c1d68acb1d8e30bc7658d8b13ca2ea45408cc114121cd472e8d4d169e2ac46258a11194e0b845c08e229413392464d83ad1d8e30bc7658b4b1562312a508ca111ea6392464d83ad15962e345044d8b9c92326c1d68ec7185e3b2c6c58ec7185e3a3476589631ad22d7c4e18acd1c92326c1d68dff1f2607ac67690389f2739246b48f931d960f9424b8c9b075a258c7a98a031f263b2c4b18d6916be270c24b8acd1c92326c1d68f53169e39fc6748baf1bfe2fbc5fc846b0a522a54642843719222bb25fcce491d96258c4e18bf916be37fc5f78a7907ca2b3464d83ad1d0a40e427e8cec940702d426d8201140610dc54a80531be5280e4e18bf914062b0c0938a7a95872d7c4e18dff17f22b0a746cab11895362e5a58ab118952bb6676903897f328445fc87bf15da362a742ca030a92120c7428e8d166a39ac67a87471ba52b367638c2f1562312c7248c9b075a2b3481c8f53159630e46d28ca71d9636341618973169605643c18feb1a7e28445c68a089fd7125c1f289ad1fd530e67638c2f18963b2c4b18e2f18722e9c5448a371f6136967658c9b075a2d2c7a98f3f20222e0423a8d8d0b2a0b0c0ac8da50c1a2f1c2ca8ecb02b20b0c7b38cb91fa93696577831b071203046d28d3517992bbe74c8e7b180e2bba6cec5950c1a36725cfca41173e182470f4acd9ea6392464d83ad15962b3463c4f699696312a724caad1c912a4e1e9843d198139265588ec7185e312c7248a93151235a476383d31ed23b2c4b18cdf1d623fe47178c63138628843068fcd171a329a631cf691d96258c5498a891ad22d7c4e18ec7185e318c64b8ab1189637fc66f86711a75318e5588ec7185e3b2c6258ff91c5e05646318f6915262a246b48ecb12c63b1c6178c4b19be32a41d68b0b1386379c765896315262a246b48ec7185e312c7eb8f6916be270c6ff8cdf17de3dcc16180611b3e105c1f28e6898c73b1c6178c4b1ed23b2c4b18a93151235a45af89c31946157c6318c2b1bfe337c80a8d3a9ed32c2c7658a9307ca3da424b8a9110c205643c190470636221c74a8e971fce286c5df831f0652397c6e18ea708d63bf46338ad694373b1c6178a931ed23b2c5858a910f062ac46258a1b208e1ee465c815910c2258c5448d6916be270c651855f18c630ac5c48da895232a4c5448ecb12c635a44e18a911d8e30bc5588a2118953da67638c2f1c5e3fe45588c4a9ff33b2c745896295232a4c5448d6916162a4476589631d8e30bc7fc8a891ad22a447638c2f1d96258c7b48a891ad23b2c7a589629ed3325c7b484751d96258c5448d6916be270c4f38f5308a2159c53f8e1318a22a9c33a8997001e396c6198b4f16aa2ce47dc8e0920b6300c6588d97075a404479f4f699ed2312a7fcce4918963fe47a58c969ff329fc765845112c62a246b48b5f1386279c7a985671c26314433a8997001e396c6198b4f16aa411c7dc8e0920b61cfc65883ad159640ac7fc8abb18c93926765896315262a247248d6895233b2c4b1886118a6325a585cec7185e2c2c75b8a93151235a47658e4912c52c2e5588c4a952734fc5588ecb1d8e30bc625907312c5282621e8a091626006c7a14dd39ba629ea595cacb18d62cac6544c7b98f62b3457e4fed997a3ac48268c649faf3b1c6178c4b1d96258c651855f1512125c1c78d691c5e3f5c7f68c631855296652c8a9315222c2a52cd013151a2a2c5854ef79e4e3bdc64f4fbf9f7e2e945694adb97ae1a5456d4b2b998a12e46e68a39207137365098dcd16660dd47a14cc5823240e26e3c55f1a0a32227bbcb891eed2e065c08963137a) (ReplayFast.packedGroup 6 0x386e5af89c3142a2e2461681c31c3526f65c48c4b137a31045988a53145e19ac72c8ecea11b2e245918e311386312c1e9908c9edf28545c48f6f1d16027c6258edf11be3e9a7fdcaad1ce93f8e58e8ca30abe312c6458ffb1fc52eae6bc8133175641240035051a0a2314c5914b15962a27145e14fd3a0a22c5658a8b2897870d845e14a0d941a3f4c77c8b289aff326c6bf4a05993628124d2c9a514b139267248c9b1b5d41de83b8e489a5334a463f4cc5998a32c275bcc9b1d6d328e64d8ca2995f32bc7244c979936325a594cb29134a2be27cdccc51f3539d664d8e491946157c6828cae9b0b36147584dcf9936328c2af8dcf1a0a322279accc5180218342998f3516453d2e59489a51e9639d47024d7997ae35e2618cc311aba2f4c5ea8e2d0a2e3a427e9cfd316e63b9279acf3519612d9e50689c516ce2de480d4c6b992a3f22606cf4b1645269664d89a496532ca464dcc9b198b0eb46628c0d156631aa606caad181a2dbc8208c9f207232a45928cbd13c240e45b78aad2082327c5a58ab1181a32a465e8b2518963da45658f2c93c3278458f8acb941e2b2a81cce4916de40e45198d8d1e0e2ab48208caf1a0a157c6508c9f1812333c5cf847519de28e48268acb13c23c9c80e82c319723d9a51cce4919de3c1c5568b6f208232bc682855f194211d481c8a33147236346518c9f181228745cf8f2b0ebe193c655867b033a32e45c78b010d36326404b8ec912c60b0c7b34ec99d9237844ec8ab114b13d9e7c28f6702b241825b7d0391c922ab46678b6f193e309c5658f2713c23c1c6578d050abe32847ad8c0d173e28e46c68f0d0586304c65e8ca9203a218423a8cb91ece35c4558815917de4182613cccf155a413461383a720723d0c51c8f0d149a284c7c08ca8984f28748268c27147240e25a6c43d16992dbe5568a1d1712368c5b78c2d048e3bdc51d8a74999f333c5cf4b4d87a62c7a507ca0f169a088c5ba8ee720de2e8a7b4c9e1213a3da25cfcab318d62e7c51c9038973f39245cf8b3b171a40ac81c8b9f156631ac512904d15963ae45568c9e944b3c1c512855f19423d6c6c68ca3147a2acc6358aff16022ccc26e88371e561d7c3278bc11cc237dc749819d1b3239945e98ce11bf12cee59d855f1a0a2ab46574a13a09a284c52e8c271b9a3d0c0be8a511ef216747734b8f89ba20dc7304b8d956631ac5c78b8c944b34147248b9f155a32ba599ce49173e2ab46574b9f956631ac8208c409d733ae47934a3da07233bc6548ab318d6304c51e8589173e284c5994cef998a08ac14f8cee973f2acc6358a1318262acc6358589147a3264519845f18122e7c5128d1b15960e9c7a14a2598262acc6358589147a32645128acb074e3d0a512c963156631ac2c48d8d198a304c7838a25144628a47978f27191a3ce459b8f311912327c60080a1139227046828bc51f8e157c65089471b7a3c1c6448d050abe32844a38cc5178a36345598c6b18262bc465d8fbf128e20dc25a8d9d082e2ad45b88ad29f7f2bfc5804dbd99de145c6de8fbf1fbd36f63dc867b1b2a2c1c6de49a5934a328c2af49a593b2341464449d993b226944e98fae963b3d4c58e4b299652394c4ed4d1b938a33145598c6b06c23ce468d8589045632a2662cab318d640ac5c78b8d147240e2783cf07156631aa783caad1e0e331451e86e9143a31d459981c31e862b2c63b8ef71e4e2e2464f4ad395a6312a6e7cec91b9e38c471789d11fea330a783cf0719122acc6359039198a28e46888f271e7e34cc6528ae914ba3082652ce491e0e322481c8d111e4e2acc4b18ca51d9237846358a13198a28e45b48d91172e26ec57c8f4d155a32ba783cab318d6331481c8a391b1a2da45ca8a5d171a40ac783889d15b6070c7a18acb13ae277450c8ab318d640e451c8cc5171a40ac67b8d050abe2b6c65e8ca914ba070c7a18acb1bd2328c65f8d8d1e0e22745548bdb09d2301c60a8b6f0ce2327c5588f5c943328647848c9f1e5a2ac462589bd064e3f0256dcab3207236346358a39198a2e348158f07113a2aa467b8de91a0a157c6518cbf14263cac5998f0d178212e47848ca917b613a456d4b8d94262e3407c8ee102fa309a783d039156631ac6f48d050abe328c65f8b3b17ae3c1c5598c6b198a40e451c8aad1b02304c7778f0d1e11360681c8d8d155a2acc6358de91a0a157c6518cbf1676331451c8d8119de286428b818f193e2fcc0ce8f091e1a070c7e28d9113c242744b98ab11cc230a46254bf3a0722acc6358cc51a0a157c59d8de9194632fc6c68aad1b0233bc7328bd717e62e646bc8d73182a2caa783c00719ee3c1c682855f1b1a2e646a08f2119513c1e6778aa91e0d3c867908b4899ef2acc6358a13198a40e451c8c131dde2ccc67784b9053e32a2784d039156631ac50c8c9f1e4e3e045954d8197ae31ac51c8a5d1b1a2ba45268aa90ba630846c08f0919ee13a473f8ce91af22edc60a86951e1a32f46544d739a0a157c6c68cef0a2e33846ae8b491e5630047908d730d2a32a2670c64f1a822f043218bb519c13be60c48ef8985b1f1c6164a3b838628ec6134ba382023d0a688ce49207237445568cae9ddf40e46098eef045631ac6548a1d1472331425c8b3296c72d8c0d78ba31a21298e5318a651bdd39ee23a8e7a9aff35fc7644f539ea6))) (q (q (ReplayFast.packedGroup 5 0x371a74ccb89142a39d43dc816b06363a646188c091dc93e667cc8e749c9334cc5f38ba91d0e39227e4cb95171239d45988a411f91371e6998be717523a1c7244a15942a39d25c4cb891ce92f9e5f38e7493cb27946e34e75955a39d26e3cca31b8e2c7a4f9c9f31b093f864f28ca30abe3f847458e311eaa41cc6254e8b93ca3a2c67549e593ca34ca545ca8b1a652a365468d33956634cc8098caf17223bc2699ccaf202602941628c7b98ca31ea657caad1946157c6828cae99f3006c0bf8cf91a65404e8098c131ff62e2450a8ee1013e2eea506ca0d163a2c546e783091af12c767bb8b28941b325c2fc8a0ca027404c58e8ffb1946157c6828c891f562ac47f14fab97123eac5a68d011651404e8098ffb12c63dbc63589ab20263fec4b18c6b1ba2325c2b38f6f1e522f1c3068b671812351459c8d9514c62c1c82c4b6796ce258a794cffb12c631ac6e88c97163a3dbc58a89c5142a328c5ca8f29148240548098bdf0abe34146448d7f17123e445918451201627e45188f351dbe117c60489631ba2325c2b38a7f090e2aec6af8c511f0a0b0c57e4edf821e3b8476f89ef134526ae64a8b6708be2aec58c49f996ce258a635cc6b202627e43628f6f1ff628544b18be7178e26ac7248c09158218945d58cc493f3258c6bf8ffb1ede27e458e8fd3181927e67fd8f6f13f22e246a88ef093f3258c4e28a15171227e47d28c2d1456070c0878ee09af32f1c6208ac1181233146bc8c451a69404e4b18f6f138a404c4b18ffb1ede27148288bc713ce374480a8c970c1a05646a28d291b262d946ff49e79946157c6828c891ff6258c4f38f6f1e9642347fd905717123544778501398d629047fd8b89172a2cc2694cca30abe18946944d459ba2325c3068bc70f7205ac18d8e9916ce302461849e793ce35148095051a11a2c744b18d7f1ff628547b789c51712414482b8bfd202a2c546ff8b5f1645415e5c48c2d0386415c515ca2b1e7a3862846cf991ff52ff66a88bfc9e973cf47a54f6f9562328c2af8d051912258c6bf8ffb17ce2e547b7908d14a63fec4b18d7f1946157c6828c891ede42345f38b951e8e26f484e8c8b1f4e39244b18b5f1386285424b8bc71946157c6828c89171227e45f4831f1c3639646e89015146a325c5ad8e150c1a2dac5d78d3914d13d1e7fd8a1517123b8404f8bba94a7294c4de8c8b1f4e39244b18b5f13863d1c64a8ca717d20ca470d906d0d063ac46358dd1202a32d464b8b5b1fd5294e7fd8a1517123b8404f8bba9fd70b0c3c18fea9cb32e2472c8b3114a63b3a836ca15171227e48368edf1c12027c0878a551b46384470c8a2f1da5) (ReplayFast.packedGroup 4 0x373c5d48ca30abe34146448d7f1bc22ee44d28a7d1e022e243418c131d6e271467c8c951cea3e6c69d80e91a65271675b89c51f91279658c89e49b9f2c646e74e759632283473a49a5963226925c4cb89142a27d27bbcf771ce92ee65c48bb89c07380c73a4f019a662a2c7804a7d94fa34ca740c7351a652ea65d48d3295172c645458a8d1d012c665c48a1516322eec7704b199a662c645598f9912c633e47f68c950e6a32f417b8be71cea3fb46098ca30abe415c83b8c7b15fa374464b84751b2e3c4c6554cbd963233e464a8ab3197a371a58ccb89142a2c645dd8ee0963339d45c48d3315662c647508c971fc23e642438c13197a1f1c07c81c31b0a3d1439a84751e7630ec6cb8c1d0a92080442e8c211d2232744e68e7a9fc32e2473a896315662c647508c971f32328c2af8d0519123f845e78d33182632f44f94dc79cea304c4b18ca30abe34146448fe11b8e2f1c0ac8b95192d2f1e6998dc7178e2ea47cc8a8112c63924818816b1d3233147888c0118062d8c69d4bcf971228547708bbb9cea027c5dd4b959ba234ea7cccf9917ce2e545c48e751d6e258c4e28bcf1946157c6098d6b19f2325462090771f362cc46048bc117ae282c5218a41184a34ec5ed86951fe52f3e4b18eb7138a3f226e3cd3317522f1c1708e99179e)) (q (ReplayFast.packedGroup 1 0x28146f08f771651328e651855f1a0a32244f28b6d1b9e2ea46bf8de11712380c5dc8683134a29f47808c131d023ac48268abb18c9304e4f28e0316da) (ReplayFast.packedGroup 0 0x1946))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4040000000000040280010000000000040440000000060400800400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4040000000000040280010000000000040440000000060400800400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have b32 : plus l z d 32 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 32 = true ↔ _s 31 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 31 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j14.mpr trivial)
  have b33 : plus l z d 33 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 33 = true ↔ _s 32 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 32 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j7.mp) (eq.mp a))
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
    exact Bool.eq_false_iff.mpr (fun a => (j12.mp) (eq.mp a))
  have b80 : plus l z d 80 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ _s 15 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j10.mp) (eq.mp a))
  have b87 : plus l z d 87 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 87 = true ↔ _s 22 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j2.mpr trivial)
  have b88 : plus l z d 88 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 88 = true ↔ _s 23 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 23 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j13.mpr trivial)
  have b93 : plus l z d 93 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 93 = true ↔ _s 28 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j6.mp) (eq.mp a))
  have b117 : plus l z d 117 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 117 = true ↔ _s 52 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 52 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j11.mp) (eq.mp a))
  have b121 : plus l z d 121 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 121 = true ↔ _s 56 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j9.mp) (eq.mp a))
  exact peel_all [8,34,47,58,65,66,102,106,114,160,175,177,186,234,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b23,b29,b32,b33,b51,b53,b57,b80,b87,b88,b93,b117,b121]) rfl
