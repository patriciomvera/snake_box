import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 53385567)) (leaf 4407759)) (.fork (.fork (leaf 17043571204103) (leaf 4456849)) (leaf 4538755))) (.fork (.fork (.fork (leaf 4506095) (leaf 53332287348821)) (leaf 58383297)) (.fork (leaf 129207986053219) (leaf 4342033)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 136904835670185)) (leaf 53331750412361)) (.fork (leaf 99515801968661) (leaf 130305886822477))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 53332555702301)) (leaf 455590388467)) (.fork (leaf 138003407855771) (leaf 140204578791547))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 88521223397525)) (leaf 4210987)) (.fork (leaf 4571573) (leaf 681))) (.fork (.fork (.fork (leaf 4243787) (leaf 97318389293101)) (leaf 95115071070253)) (.fork (leaf 16079734143533146123) (leaf 125906229502117)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 87421577420827)) (leaf 4260161)) (.fork (leaf 57729796874249) (leaf 442032743119))) (.fork (.fork (.fork (leaf 4292987) (leaf 1129071441495734758279226654792)) (leaf 24740957888517)) (.fork (leaf 69826572574767) (leaf 4465183))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 52, 4] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 70927023743041)) (leaf 57645927)) (.fork (leaf 876496006111077417330701516834) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 112706183602251)) (leaf 99513654485013)) (.fork (leaf 18143888236565) (leaf 767577834835439091427274178582)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 127007486189767)) (leaf 439079592649)) (.fork (leaf 95115071037453) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 48453926946) (leaf 137997098901595)) (leaf 463241732871)) (.fork (leaf 131407143526567) (leaf 467671458581))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 50064736314)) (leaf 965653078595662189055595044870)) (.fork (leaf 44535388905489) (leaf 4473289))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 106115557138605)) (leaf 132506789159081)) (.fork (leaf 935920755438411884356153589818) (leaf 51132995575837)))) (.fork (.fork (.fork (.fork (leaf 4440491) (leaf 130306155323469)) (leaf 436126442177)) (.fork (leaf 25840603750407) (leaf 95110776053773))) (.fork (.fork (.fork (leaf 70926889525313) (leaf 871577492225609516479219892256)) (leaf 62128917192781)) (.fork (leaf 24740152582149) (leaf 56695539))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 1188499817268455151218130681952)) (leaf 457066963705)) (.fork (leaf 4325683) (leaf 4276563))) (.fork (.fork (.fork (leaf 54139323) (leaf 85221748859011)) (leaf 653)) (.fork (leaf 52212482138) (leaf 4243757)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 140204444672215)) (leaf 69827243532351)) (.fork (leaf 4243795) (leaf 138004481728683))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 4571583)) (leaf 40133315338247)) (.fork (leaf 665) (leaf 69825498701903))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 4473337)) (leaf 4440531)) (.fork (leaf 851768033450251791294590943256) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 4260209)) (leaf 123709890928845)) (.fork (leaf 1223161534422098876556561989742) (leaf 440556167885)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 4440571)) (leaf 4522491)) (.fork (leaf 58022805) (leaf 121506840682651))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 4407695)) (leaf 4260225)) (.fork (leaf 4424161) (leaf 66524816023605))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 95118293082253)) (leaf 52229017165851)) (.fork (leaf 4292909) (leaf 8246941245443))) (.fork (.fork (.fork (leaf 53598585) (leaf 4358443)) (leaf 55056939)) (.fork (leaf 62127843385361) (leaf 950815326183454880137596502112)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 438945358537)) (leaf 4325661)) (.fork (leaf 53008689) (leaf 4227433))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 437468783299)) (leaf 58384669)) (.fork (leaf 68727329169461) (leaf 460154348287))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 52642485)) (leaf 70926620958785)) (.fork (leaf 55528894341157) (leaf 132505178579089))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 66528037642313)) (leaf 4456865)) (.fork (leaf 4555201) (leaf 133606166782051)))) (.fork (.fork (.fork (.fork (leaf 4309257) (leaf 461630923525)) (leaf 461765157637)) (.fork (leaf 132503030833297) (leaf 470624609051))) (.fork (.fork (.fork (leaf 4424097) (leaf 109410601984131)) (leaf 85221614641283)) (.fork (leaf 4309361) (leaf 72019286777859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 3 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 4374811)) (leaf 4301323)) (.fork (.fork (leaf 4424177) (leaf 841863304062557166928214392852)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 136904835915945)) (leaf 85214231765019)) (.fork (leaf 130303739076653) (leaf 54548973)))) (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 35738356146207)) (leaf 4555181)) (.fork (leaf 990414902064898750246514917392) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 43756789853) (leaf 140203907735783)) (leaf 53582199)) (.fork (leaf 70926889525345) (leaf 50467438656))))) (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 55531042054213)) (leaf 58384717)) (.fork (leaf 53330676293661) (leaf 4235779))) (.fork (.fork (.fork (leaf 54696447) (leaf 23641312026627)) (leaf 4571537)) (.fork (leaf 112711552868493) (leaf 132506789404873)))) (.fork (.fork (.fork (.fork (leaf 4260207) (leaf 4227369)) (leaf 114912724066449)) (.fork (leaf 113809185431687) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 4260113)) (leaf 121510062301261)) (.fork (leaf 4309265) (leaf 53689057392))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(monoC true 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 132506789388489)) (leaf 569)) (.fork (leaf 54663675) (leaf 53002939))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 46734412161093)) (leaf 56892171)) (.fork (leaf 1188499817268455153417153937504) (leaf 87421577519247)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 55630449)) (leaf 106114751766673)) (.fork (leaf 51132995575877) (leaf 37933755179011))) (.fork (.fork (.fork (leaf 450892194535) (leaf 1158785629363652716749034913876)) (leaf 792339655980340863884071403552)) (.fork (leaf 35737953558581) (leaf 85218258280459))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 53332690001999)) (leaf 911196408632676376074215096368)) (.fork (leaf 132506789404841) (leaf 4358465))) (.fork (.fork (.fork (leaf 57285435) (leaf 58039191)) (leaf 671)) (.fork (leaf 130) (leaf 1134023806189564056888371396682)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 136903762043093)) (leaf 752720740753933180650568089616)) (.fork (leaf 123709890896077) (leaf 58384765))) (.fork (.fork (.fork (leaf 871577491081897872010833952800) (leaf 1030033818471898054197563752480)) (leaf 15976151900248694787)) (.fork (leaf 139103053652125) (leaf 54712833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 11 3 (by decide)),(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(monoC true 16 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(monoC true 29 11 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 24 [23, 20, 32, 8, 56, 88] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 478275953455)) (leaf 29140078370853)) (.fork (leaf 130307497500845) (leaf 4325717))) (.fork (.fork (.fork (leaf 4506029) (leaf 577)) (leaf 134705544077493)) (.fork (leaf 68727597867061) (leaf 4440469)))) (.fork (.fork (.fork (.fork (leaf 44532435656713) (leaf 1257824460501553204927940493436)) (leaf 55646835)) (.fork (leaf 44) (leaf 70922862583841))) (.fork (.fork (.fork (leaf 4571523) (leaf 125909316690019)) (leaf 4227357)) (.fork (leaf 4424149) (leaf 53328528793617))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 4407723)) (leaf 55253571)) (.fork (leaf 70927023349823) (leaf 40133315338245))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 86322064891931)) (leaf 53332287332425)) (.fork (leaf 4227429) (leaf 827006209981051255601953849358)))) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 454113813233)) (leaf 131407277777123)) (.fork (leaf 127007083520135) (leaf 55530236715013))) (.fork (.fork (.fork (leaf 112706183635021) (leaf 7129)) (leaf 56351433)) (.fork (leaf 138004481663099) (leaf 132504104607917))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 40] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(monoC true 16 8 (by decide))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(limitC h true)⟩,(monoC true 20 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 762606125262424593148619816980)) (leaf 46732801122309)) (.fork (leaf 4473317) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 58384737)) (leaf 250)) (.fork (leaf 140204578824383) (leaf 113810124955783)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 4374835)) (leaf 120407194820635)) (.fork (leaf 57105189) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 1228113899115955198962762645616)) (leaf 4309293)) (.fork (leaf 123709622493385) (leaf 136905775440055))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 57072417)) (leaf 69823350956063)) (.fork (leaf 575) (leaf 128108608643239))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 4440525)) (leaf 34637770743823)) (.fork (leaf 57729259741193) (leaf 4211027)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 985462537371051437238592258062)) (leaf 114912858317001)) (.fork (leaf 120406926319643) (leaf 62129856700463))) (.fork (.fork (.fork (leaf 53017886822) (leaf 4276581)) (leaf 40134926016521)) (.fork (leaf 68726792233005) (leaf 135805324288227))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 70926620958809)) (leaf 99517413531813)) (.fork (.fork (leaf 140202833862871) (leaf 95115071037483)) (leaf 1109271653573446052925511303232))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 70927023808609)) (leaf 140204578889919)) (.fork (leaf 123709085556881) (leaf 4456929)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 44531361898505)) (leaf 4538785)) (.fork (leaf 48051224604) (leaf 4243789))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 4465183)) (leaf 1084509830362490931463398277174)) (.fork (leaf 70926084153425) (leaf 70926889607277))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 1109252612881106658073752371264)) (leaf 48934106603603)) (.fork (leaf 92918464454791) (leaf 475322802985))) (.fork (.fork (.fork (leaf 4227393) (leaf 117110136348821)) (leaf 4596271)) (.fork (leaf 136901614297269) (leaf 122609976631495)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 4538849)) (leaf 448073278175)) (.fork (leaf 4325729) (leaf 1030033819615609698666218192928))) (.fork (.fork (.fork (leaf 4391269) (leaf 87421711769627)) (leaf 110510650499207)) (.fork (leaf 86322065793051) (leaf 118210990497927))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(incC true 11 22 5 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 891386950410734484999266664520)) (leaf 4407731)) (.fork (leaf 792339658304644129070137147440) (leaf 5021748))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 56875785)) (leaf 52231030431771)) (.fork (leaf 138004481728715) (leaf 53328528777233)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 53286355050)) (leaf 123705863954577)) (.fork (leaf 117111747322053) (leaf 4522487))) (.fork (.fork (.fork (leaf 129207851573347) (leaf 58384705)) (leaf 125909315919971)) (.fork (leaf 455456154355) (leaf 136905775325399))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 85222151577731)) (leaf 35736342749201)) (.fork (leaf 4334095) (leaf 4276579))) (.fork (.fork (.fork (leaf 435992208065) (leaf 69823216607263)) (leaf 26939175854089)) (.fork (leaf 4424105) (leaf 99513654517813)))) (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 469148033815)) (leaf 822024830477183337389646970892)) (.fork (leaf 128106594902153) (leaf 4522489))) (.fork (.fork (.fork (leaf 18143082831881) (leaf 33538661785629)) (leaf 61027123585039)) (.fork (leaf 615) (leaf 4292929))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 24] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 931005867666333557035696324664)) (leaf 645)) (.fork (leaf 703197093815532109814848192524) (leaf 172))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 827006209981051255601953849414)) (leaf 53942691)) (.fork (leaf 437334549187) (leaf 1119166712108022117865006071876)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 76424849481731)) (leaf 62129454227497)) (.fork (leaf 1049843277800734667185862017064) (leaf 4227345))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 47380054034)) (leaf 67626341195803)) (.fork (leaf 473846227747) (leaf 4407687))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 58384753)) (leaf 124808194449539)) (.fork (leaf 4210971) (leaf 69827109511255))) (.fork (.fork (.fork (leaf 4374829) (leaf 88521357615247)) (leaf 112707257376845)) (.fork (leaf 56908557) (leaf 4538829)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 4292989)) (leaf 4358525)) (.fork (leaf 4489725) (leaf 4456897))) (.fork (.fork (.fork (leaf 4325685) (leaf 123709085573321)) (leaf 812149115899509319876720771140)) (.fork (leaf 1044890913106887354177939357734) (leaf 4555249))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1030024147065341137164166103072) (leaf 1030033819615609698665949691936)) (leaf 1015176725534081272640691126410)) (.fork (leaf 51407077454) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 1247920940039705221737177874552)) (leaf 4456953)) (.fork (leaf 11545476112387) (leaf 56335047)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 97318390276241)) (leaf 906244044492244896076461097006)) (.fork (leaf 911196409186092210184164016208) (leaf 55990941))) (.fork (.fork (.fork (leaf 122) (leaf 66528305913909)) (leaf 97318390243373)) (.fork (leaf 1228113899115955198964373258352) (leaf 54155709))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 112705378295821)) (leaf 4260193)) (.fork (leaf 136905641205941) (leaf 70927023825007))) (.fork (.fork (.fork (leaf 54352341) (leaf 643)) (leaf 74225826193411)) (.fork (leaf 4473315) (leaf 4243755)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 140200686117047)) (leaf 1188499817268446144018875940960)) (.fork (leaf 4374813) (leaf 136904298930389))) (.fork (.fork (.fork (leaf 4440533) (leaf 56924943)) (leaf 136905641074869)) (.fork (leaf 39033266823171) (leaf 1158785629216065251710269030484))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 55 [53, 51, 63, 39, 23, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 140200686117023)) (leaf 54494462076)) (.fork (.fork (leaf 22541129293831) (leaf 4473257)) (leaf 55024167))) (.fork (.fork (.fork (leaf 673) (leaf 4571575)) (leaf 55958169)) (.fork (leaf 1158785629363652716749034520660) (leaf 4260217)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 1143928535577249675704961974350)) (leaf 61026049810447)) (.fork (leaf 4292907) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 464584073995)) (leaf 4456945)) (.fork (leaf 136905372803273) (leaf 452637237995))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 990405230067978467210733617168)) (leaf 4489643)) (.fork (leaf 105014032031895) (leaf 55777923))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 5021876)) (leaf 103915996749877)) (.fork (leaf 473577759523) (leaf 43354087511)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 72019286745091)) (leaf 58384685)) (.fork (leaf 1143928535577249675705230868558) (leaf 4587993))) (.fork (.fork (.fork (leaf 4538769) (leaf 1105924)) (leaf 57269049)) (.fork (leaf 80814775779332) (leaf 43433863553039))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 4260111)) (leaf 1168690358493065901385463300184)) (.fork (leaf 4276601) (leaf 88521357615255))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 990414902064898750246649167888)) (leaf 42336097181701)) (.fork (leaf 132505178595533) (leaf 26941055115281)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 66524279136309)) (leaf 136904298930377)) (.fork (leaf 1079557465668652625655670014100) (leaf 140204578693311))) (.fork (.fork (.fork (leaf 4342099) (leaf 135805726941411)) (leaf 54680061)) (.fork (leaf 437603017411) (leaf 48933703852041))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4374837)) (leaf 57088803)) (.fork (leaf 647) (leaf 54729219))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 4555261)) (leaf 53331750412365)) (.fork (leaf 140204713140347) (leaf 4407707)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 16084304263614980227)) (leaf 4342043)) (.fork (leaf 57613155) (leaf 64328208916533))) (.fork (.fork (.fork (leaf 35738356211743) (leaf 103916265447477)) (leaf 55827081)) (.fork (leaf 35736342732817) (leaf 132506252353741))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100, 124, 76, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 4] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(monoC true 11 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 140204578824415)) (leaf 138005018599603)) (.fork (leaf 56548065) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 4538837) (leaf 4563499)) (leaf 653673446877058986333161201670)) (.fork (leaf 4227417) (leaf 24740957921293)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 4522453)) (leaf 639)) (.fork (leaf 4276565) (leaf 54483429))) (.fork (.fork (.fork (leaf 4538779) (leaf 737863646672391243276268879882)) (leaf 139104127393965)) (.fork (leaf 52883652708) (leaf 112706183602245))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 139105067032699)) (leaf 53332690001951)) (.fork (leaf 4489679) (leaf 4440451))) (.fork (.fork (.fork (leaf 4588005) (leaf 1208304440598833875863278780520)) (leaf 70926889394241)) (.fork (leaf 46734143692805) (leaf 123708011454621)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 625)) (leaf 629)) (.fork (leaf 53823291506) (leaf 4424081))) (.fork (.fork (.fork (leaf 57056031) (leaf 85218258296859)) (leaf 54335955)) (.fork (leaf 940910596906454227163330347068) (leaf 4342045))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12, 20, 36, 68] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 78624276406403)) (leaf 129208120270947)) (.fork (leaf 453979579121) (leaf 460288582399))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 4342101)) (leaf 841863303177095435342177665044)) (.fork (leaf 70927023611969) (leaf 62127843418185)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 4243741)) (leaf 4407743)) (.fork (leaf 4407767) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 99517815234611)) (leaf 4506085)) (.fork (leaf 51129237069845) (leaf 475188568873))))) (.fork (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 1163730740281207899548793618518)) (leaf 443509318355)) (.fork (leaf 4440475) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 476933612333) (leaf 138005287166179)) (leaf 69827243728959)) (.fork (leaf 593) (leaf 4506027)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 53331750395921)) (leaf 62128917192777)) (.fork (leaf 4522431) (leaf 139104127590573))) (.fork (.fork (.fork (leaf 135805190037703) (leaf 55531042086981)) (leaf 38655893521)) (.fork (leaf 5014110) (leaf 42280214599))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 53332555735117)) (leaf 53331750395977)) (.fork (.fork (leaf 31339772813353) (leaf 55089711)) (leaf 4489627))) (.fork (.fork (.fork (leaf 467537224469) (leaf 140204578889967)) (leaf 66526426882133)) (.fork (leaf 448207512287) (leaf 792339658304644129070137147424)))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 56154801)) (leaf 136905775440087)) (.fork (leaf 64328477483107) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 99509896421429)) (leaf 25839664226311)) (.fork (leaf 91818818592899) (leaf 4473299))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 466060649233)) (leaf 132505178546321)) (.fork (leaf 623) (leaf 123709890961617))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 125908377215173)) (leaf 4325755)) (.fork (leaf 132506789388457) (leaf 476665144109)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 46574649350)) (leaf 4588001)) (.fork (leaf 56187573) (leaf 4260175))) (.fork (.fork (.fork (leaf 4571585) (leaf 132507057823917)) (leaf 41877512257)) (.fork (leaf 132507057627309) (leaf 945862961526514563876414799934))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(monoC true 13 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(incC true 11 22 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 85214097530899)) (leaf 40134925950981)) (.fork (leaf 7194383321030331514884) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 4522395)) (leaf 4596271)) (.fork (leaf 4260169) (leaf 53188935)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 66528037642341)) (leaf 4530727)) (.fork (leaf 70926889607261) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 836910939368709853920291733522)) (leaf 14844816416771)) (.fork (leaf 100615985488007) (leaf 26941189365801))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 4588003)) (leaf 52822711)) (.fork (leaf 58203051) (leaf 56711925))) (.fork (.fork (.fork (leaf 42145980485) (leaf 4366867)) (leaf 56138415)) (.fork (leaf 4497955) (leaf 38521659407)))) (.fork (.fork (.fork (.fork (leaf 53332555800661) (leaf 105014032031887)) (leaf 53330676293649)) (.fork (leaf 641) (leaf 139105066262651))) (.fork (.fork (.fork (leaf 136905372803241) (leaf 657)) (leaf 476799378221)) (.fork (leaf 4522421) (leaf 4211043))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 123709085573325)) (leaf 668530540958600925356459376646)) (.fork (leaf 107211712913411) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 30239724216359)) (leaf 111610833232003)) (.fork (leaf 631) (leaf 4227453)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 57990033)) (leaf 127008023060679)) (.fork (leaf 1247920940039705221736103870584) (leaf 56498907))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 4309347)) (leaf 106114751766697)) (.fork (leaf 35738356211759) (leaf 123709890863261))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 1049828770395719859609753681960)) (leaf 70926889607285)) (.fork (leaf 62125695672361) (leaf 53746059))) (.fork (.fork (.fork (leaf 4489723) (leaf 112707257475149)) (leaf 911196409186092209084383756336)) (.fork (leaf 88521223397517) (leaf 29140078338053)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 4358445)) (leaf 1158785629363639204299945443412)) (.fork (leaf 4235779) (leaf 466194883345))) (.fork (.fork (.fork (leaf 40132468775) (leaf 54499815)) (leaf 4243739)) (.fork (leaf 54532587) (leaf 1138976170883411369896697168012))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 441898509007)) (leaf 4587977)) (.fork (leaf 4243837) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 4506097) (leaf 4325715)) (leaf 4391251)) (.fork (leaf 58399683) (leaf 120406925860891)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 4489713)) (leaf 136904835801289)) (.fork (leaf 53330676293663) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 58384741) (leaf 112713163448397)) (leaf 72018749874179)) (.fork (leaf 4342093) (leaf 679))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 911196409186092210183895384112)) (leaf 56171187)) (.fork (leaf 4587981) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 56367819) (leaf 4260167)) (leaf 473980461859)) (.fork (leaf 55530505150469) (leaf 54893079)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 673482905652448238364382052364)) (leaf 2431034422976244434814670925645829369170640906)) (.fork (leaf 4432411) (leaf 4276531))) (.fork (.fork (.fork (leaf 139105067245789) (leaf 112705378295877)) (leaf 440690401997)) (.fork (leaf 122606352326811) (leaf 4555259))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (leavePort h 12 (sub (by decide)) [14, 15, 9, 5, 29, 45, 78, 79, 73, 69, 93, 109] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 138004750229731)) (leaf 62129453998121)) (.fork (.fork (leaf 57465681) (leaf 4555257)) (leaf 990414902064898750246649135120))) (.fork (.fork (.fork (leaf 460020114175) (leaf 457335431929)) (leaf 136905372803301)) (.fork (leaf 4588027) (leaf 132506252353743)))) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 443375084243)) (leaf 4440573)) (.fork (leaf 54909465) (leaf 136903762043081))) (.fork (.fork (.fork (leaf 4407775) (leaf 120406926254107)) (leaf 4260129)) (.fork (leaf 85214231748619) (leaf 116008879808643))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 133605898084451)) (leaf 98)) (.fork (leaf 4358513) (leaf 57731139051561))) (.fork (.fork (.fork (leaf 4260137) (leaf 4440501)) (leaf 452368769771)) (.fork (leaf 53959077) (leaf 55810695)))) (.fork (.fork (.fork (.fork (leaf 132507192058063) (leaf 123709085556937)) (leaf 4407719)) (.fork (leaf 443643552467) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 4506083) (leaf 140200551833759)) (leaf 4391281)) (.fork (leaf 1104319288879598739917588643902) (leaf 455858856691))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(monoC true 17 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 55974555)) (leaf 99509627953173)) (.fork (leaf 732911281978543932467369525284) (leaf 4227441))) (.fork (.fork (.fork (leaf 42817151055) (leaf 133606435217507)) (leaf 1109271653573455062324326301760)) (.fork (leaf 445388595929) (leaf 57252663)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 1084509830141125496230477217846)) (leaf 53332555767885)) (.fork (leaf 14844279480323) (leaf 66526963769431))) (.fork (.fork (.fork (leaf 4374827) (leaf 70927023824991)) (leaf 4522465)) (.fork (leaf 123710025162959) (leaf 62129722662957))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 40266702889)) (leaf 4522397)) (.fork (leaf 457201197817) (leaf 133606032564323))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 4268551)) (leaf 1143928535577245169356555534414)) (.fork (leaf 4555177) (leaf 140203907735759)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 4292891)) (leaf 123709622509769)) (.fork (leaf 4588017) (leaf 70925010083873))) (.fork (.fork (.fork (leaf 44964896879) (leaf 473711993635)) (leaf 136904835915977)) (.fork (leaf 434515632827) (leaf 4309289))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 7 (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 7147429601283)) (leaf 4506061)) (.fork (leaf 120407060602907) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 4424189) (leaf 99509359386645)) (leaf 1030033819615609697566438064160)) (.fork (leaf 1228113899115946189564484649072) (leaf 55417431)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 61027123585067)) (leaf 43432789811215)) (.fork (leaf 4555179) (leaf 1188499817268455153417690808416))) (.fork (.fork (.fork (leaf 62129856913489) (leaf 54843921)) (leaf 1129071441495734758279361364040)) (.fork (leaf 69827243729007) (leaf 911196409186092210184164016176))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 841863304062557166928214507588)) (leaf 134702322458677)) (.fork (leaf 444985893593) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 51809779796) (leaf 68726792429613)) (leaf 4210991)) (.fork (leaf 48856629288) (leaf 139104933028021)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 42334217674757)) (leaf 454248047345)) (.fork (leaf 66527500738601) (leaf 1193447346517305449837751713954))) (.fork (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 70926889590881)) (leaf 106115691372703)) (.fork (leaf 4227373) (leaf 4407683))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 40] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70927023824959) (leaf 4473305)) (leaf 4391267)) (.fork (leaf 4473237) (leaf 1208304440598833875863278518376))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 72018481422339)) (leaf 1054795642494563965795006758954)) (.fork (leaf 747768376060085868192602570766) (leaf 54319569)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 107212249784323)) (leaf 45631544647683)) (.fork (leaf 35737416622125) (leaf 44025258081))) (.fork (.fork (.fork (leaf 139105067229307) (leaf 4276569)) (leaf 4268551)) (.fork (leaf 80823433846787) (leaf 4571553))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 66526963769429)) (leaf 87420906365063)) (.fork (leaf 4530727) (leaf 42414448713))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 69827109511223)) (leaf 4473301)) (.fork (leaf 101716973494325) (leaf 226)))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 445120127705)) (leaf 931005867666333555936184696888)) (.fork (leaf 464449839883) (leaf 817101480593356630685620125706))) (.fork (.fork (.fork (leaf 807196751205662003570263212038) (leaf 49259331630)) (leaf 68725718491165)) (.fork (leaf 139100905971885) (leaf 55466589))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(carry (missingC h 22 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(monoC true 15 8 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 4260145)) (leaf 58186665)) (.fork (.fork (leaf 53565813) (leaf 140204577906811)) (leaf 57731139264581))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 15971647750865510403)) (leaf 70927023743073)) (.fork (leaf 58384693) (leaf 4505999)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 45099130993)) (leaf 58006419)) (.fork (leaf 127008828317795) (leaf 1228113899115955196763739390064))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 4506057)) (leaf 123710025162911)) (.fork (leaf 4432411) (leaf 124808731320451))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 881482221023039860632889884708)) (leaf 1247920940039705215139034103928)) (.fork (leaf 53205321) (leaf 4522493))) (.fork (.fork (.fork (leaf 4563499) (leaf 452905706219)) (leaf 4555235)) (.fork (leaf 655) (leaf 54628696190)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 447939044063)) (leaf 4276521)) (.fork (leaf 45636067449) (leaf 57826173))) (.fork (.fork (.fork (leaf 49796268086) (leaf 56515293)) (leaf 435857973953)) (.fork (leaf 56531679) (leaf 66527500738633))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 23 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(incC true 14 28 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(incC true 11 22 4 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 16084238292916330507)) (leaf 68725718556749)) (.fork (leaf 4489697) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 455724622579) (leaf 1109271653573455062323789299776)) (leaf 4571547)) (.fork (leaf 35738356228129) (leaf 4334095)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 127008828350631)) (leaf 40134925950983)) (.fork (leaf 50601672770) (leaf 478410187567))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 34637770743847)) (leaf 46440415236)) (.fork (leaf 635) (leaf 70926084087873))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4276489)) (leaf 121509793849421)) (.fork (leaf 4391295) (leaf 47245819920))) (.fork (.fork (.fork (leaf 114912723574861) (leaf 443777786579)) (leaf 871577492225609516479488393296)) (.fork (leaf 58384761) (leaf 4505987)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 62126769446957)) (leaf 469282267927)) (.fork (leaf 439213826761) (leaf 4456873))) (.fork (.fork (.fork (leaf 136901614280873) (leaf 53975463)) (leaf 70927023808625)) (.fork (leaf 767577834835439090877182820374) (leaf 127008962797667))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292957) (leaf 127004935774343)) (leaf 53778831)) (.fork (leaf 1129066605497276867736515969096) (leaf 4571563))) (.fork (.fork (.fork (leaf 4522401) (leaf 139104664461493)) (leaf 53332689952847)) (.fork (leaf 121509793800269) (leaf 4440549)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 4489645)) (leaf 4407783)) (.fork (leaf 58384725) (leaf 133))) (.fork (.fork (.fork (leaf 99513654485029) (leaf 4374849)) (leaf 136903762026697)) (.fork (leaf 1059748007188411278803332268172) (leaf 432904823479))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 26)) (leaf 98416693764227)) (.fork (leaf 4473321) (leaf 138005152948451))) (.fork (.fork (.fork (leaf 4325757) (leaf 62125695688749)) (leaf 4456943)) (.fork (leaf 4424129) (leaf 66528440148023)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 114912724066501)) (leaf 51944013910)) (.fork (leaf 4211071) (leaf 4243813))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 931005867666333557036501762104)) (leaf 4506089)) (.fork (leaf 72019286728707) (leaf 123708011454623))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 57809787)) (leaf 464718308107)) (.fork (leaf 47834058006599) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 470893077275) (leaf 1049843277800703140339202981928)) (leaf 1049843277800734667185996464168)) (.fork (leaf 53332287348809) (leaf 5014111)))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 67626072694811)) (leaf 4292939)) (.fork (leaf 4571549) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 4571561) (leaf 4292941)) (leaf 4407803)) (.fork (leaf 57449295) (leaf 1143923699357457876775989264462))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 4440477)) (leaf 45501833335)) (.fork (leaf 57662313) (leaf 4440517))) (.fork (.fork (.fork (leaf 4587983) (leaf 53762445)) (leaf 4440493)) (.fork (leaf 4506001) (leaf 132506252353681)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 2163392811492445440261135065858036871672676356)) (leaf 445254361817)) (.fork (leaf 4456905) (leaf 1129071441200555326253214793800))) (.fork (.fork (.fork (leaf 69827243728991) (leaf 4489665)) (leaf 472369652513)) (.fork (leaf 35737416605737) (leaf 4391293))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(monoC true 28 8 (by decide))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 2698708711537573147103288501221146424141955106)) (leaf 136905372803303)) (.fork (leaf 67626206978075) (leaf 4309291))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 649)) (leaf 101717107974313)) (.fork (leaf 70927023825015) (leaf 58384657)))) (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 62127843434573)) (leaf 4587989)) (.fork (leaf 137997233119323) (leaf 4276553))) (.fork (.fork (.fork (leaf 53926305) (leaf 29139004465157)) (leaf 470758843163)) (.fork (leaf 871577492225609516479488393248) (leaf 134702322327605))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 451026428647)) (leaf 140204578857083)) (.fork (leaf 469013799703) (leaf 43085619283))) (.fork (.fork (.fork (leaf 58384681) (leaf 53025075)) (leaf 599)) (.fork (leaf 101716972740661) (leaf 1183547452611514839356069363806)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 103915728511021)) (leaf 130304007577645)) (.fork (leaf 136905775308983) (leaf 91818415939715))) (.fork (.fork (.fork (leaf 55220799) (leaf 1188490447982663666200514658400)) (leaf 35737416605713)) (.fork (leaf 792339658304644129070137081888) (leaf 42951385169))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (leavePort h 48 (sub (by decide)) [50, 51, 53, 57, 33, 17, 114, 115, 117, 121, 97, 81] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨(incC true 25 50 7 (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(monoC true 2 2 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 14 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 43891023967)) (leaf 4497955)) (.fork (leaf 1252872095844639916863203786938) (leaf 467805692693))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 55040553)) (leaf 990414901474535384244131266576)) (.fork (leaf 931005867408065628105368862776) (leaf 4587991)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 140202833862863)) (leaf 955748349207967563039883952259)) (.fork (leaf 139103322218653) (leaf 70926889590897))) (.fork (.fork (.fork (leaf 4424185) (leaf 633)) (leaf 4301323)) (.fork (leaf 121509793341517) (leaf 1208304440340565946931072008296))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 139103322218709)) (leaf 66526426865737)) (.fork (leaf 53795217) (leaf 4374825))) (.fork (.fork (.fork (leaf 4325659) (leaf 61027123585063)) (leaf 140204444672231)) (.fork (leaf 4243835) (leaf 47782756376)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 53332287299657)) (leaf 138004616012003)) (.fork (leaf 22541129293829) (leaf 1228113899115955198964373520496))) (.fork (.fork (.fork (leaf 44535523156041) (leaf 138003542139035)) (leaf 43488321625)) (.fork (leaf 114912724033613) (leaf 137997233135739))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 135804653068487)) (leaf 123705863938193)) (.fork (leaf 4374801) (leaf 452771472107))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 4407755)) (leaf 861672762837928402911926845468)) (.fork (leaf 76425118900227) (leaf 41743278143)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 69827243663455)) (leaf 140202833862815)) (.fork (leaf 140204578660475) (leaf 114912858316945))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 132506252353737)) (leaf 87421577486363)) (.fork (leaf 807196751205662006868798095366) (leaf 4538781))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 124807791796355)) (leaf 139103322218701)) (.fork (leaf 70926621024345) (leaf 18144022454295))) (.fork (.fork (.fork (leaf 55450203) (leaf 26940249612297)) (leaf 85218258313243)) (.fork (leaf 55073325) (leaf 472235418401)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 53221707)) (leaf 110512261111943)) (.fork (leaf 4473319) (leaf 451160662759))) (.fork (.fork (.fork (leaf 747749031476021552104815771662) (leaf 136904835899561)) (leaf 4506063)) (.fork (leaf 55401045) (leaf 4424137))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [64, 52, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 24] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(incC true 27 55 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 2 (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 51132727140421)) (leaf 54876693)) (.fork (leaf 42334217707533) (leaf 4342113))) (.fork (.fork (.fork (leaf 4292893) (leaf 138005018534011)) (leaf 139105067163771)) (.fork (leaf 85214097530891) (leaf 1242968575345848894931856703606)))) (.fork (.fork (.fork (.fork (leaf 38118957065) (leaf 4211019)) (leaf 46843117578)) (.fork (leaf 68727060930605) (leaf 112711552966797))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 51129505521691)) (leaf 55433817)) (.fork (leaf 1129071441495703231432567619656) (leaf 4571565))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 70926621089889)) (leaf 1143928535060736335292688089166)) (.fork (leaf 464852542219) (leaf 53401953))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 57629541)) (leaf 118209782210711)) (.fork (leaf 4276533) (leaf 4243797)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 58219437)) (leaf 127005875314855)) (.fork (leaf 4325697) (leaf 463107498759))) (.fork (.fork (.fork (leaf 55614063) (leaf 4407779)) (leaf 99513654550581)) (.fork (leaf 54303183) (leaf 4260151))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 91, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 16 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c441238bf897fb17342c78421006e0e5413b82dd026e2d9427381f897f724642fe828897f3253c5fc8a0f1422230c25f808508c52fe65df887101fa1e5c04288c3142a12fa5fbcbc113b2098c0be86a717992fce5f78be917e614544bb8589106602c45e789b1048e02145fb84bf148a2c2c1424bf78ca614544bb8589016220cc5ea4bf5872200bc3e388a300ee1f240a68b8d06352fce5f48bef106614540588a49149e2fc61428b070c112fbe3298be9840e2fb64008247129e2fac5f68a11142a2fa25f6cbed05621c8c4008315048e26540428ae1097d2fb607e846310e22efc50788c315b62b7425f89950c520c543914beb9426285c5f4c9cd177e230c5f3c79710e12f96537899c97c70b441ca842097c32f044ec8bc517c210dc168835504c605f45ec86a7026e2f3413b857305b92f7e20b8b13161a2f7a5f0c6630a522f5c01b8277026e163c5ec842106aa0e5421b82dd17560c425ebc8790b9a23943d08bd697bf279c01985f317bb1824522828497b70fac25f4bd982d211b431784e717af0e745ad81f897ab18245e78b11136212fc123808497a325345e84bd38c4a2f4639b83fc979f2f3c5228a4d050a2c244ca4bcf8c122c1c5878285148e26525e6cb9f174a2f2e2068ab50e8d2f262068b9d0e8d2f1e16e8b6911492f164b48bc391fe2f064ec8332977f1a5c2d34bbd8d5a14e25ddc3390a712ee640e8538976f141429c4bb582fe14e25d9c9030a712ec60f98538975f08bc29c4bad8a720f640da4bab8a7224fc0da4ba98a720a7c0da4ba78a721e040da4ba58a72113c0da4ba38a7221740da4ba18a7214fc0da4b9f8a7206ec0da4b9d8a720db40da4b9b8a7210743bd4b998a7202d43bd4b978a7225f43bd4b958a72195c3bd4b938b3a18525c8c2190c292e3e37e8614971b0f0c30a4b8b80ba18525c4c9c30c292e1e3bd86910a712e163bd83250a712e0e3bd880b0a712e063bd84ef0a712dfe453877a96fb07f43bd4b7b87421dea5bcc0410ef52dde4d6877a96eb19e43bd4b738ff21dea5b8c4d90ef52dbe36d877a96db1dec425844a96d71dec0d2844a96d31dec495844a96cf1dec143844a96cb1dec3b8844a96c71dec21e844a96c31dec4cc844a96bf1dec335844a96bb1dec180844a96b71dec3f3844a96b314e40eb80de96af14e41c080de96ab14e400e80de96a714e44f780de96a31dec3c38368969f1dec22a8368969b1dec075836896971dec42f83689693258430a4b4785e218525a2c7d90c292d0e2548614968304e430a4b3f916a185259ec5930c292cee1cb86149673185401c8298966f18541848298966b18542678298966718540a88298966318544678298965f18542da8298965b238c06f4b2b849a037a594c72901bd2c9e1f980de964b022c06f4b2392aa037a590c62d01bd2c7e36880de963b0d4c06f4b1b9082037a58cc43501bd2c5e06f898b10ad2c5606f82f910ad2c4e06f84b910ad2c4606f88c110ad2c3e06f859f10ad2c3606f821b10ad2c2e06f83c510ad2c2606f805f10ad2c1e06f89c510ad2c1606f878b06d12c0e06f845706d12c0606f80ed06d12bfe06f886506d12bf635f861495f70d2430a4af99062185257bc3690a26037a57ac369031a037a579c3691222037a578c3690be2037a577c0fb06d12bb61c1836895d727c41b44ae98d9e0da2573c83d06d12b961b488bb00012b8e1b4821300012b861b483bb00012b7e1b4805700012b761b4868d00012b6e1b4831f00012b6624881b495af047c0da4ad5913e06d2569c57d03692b460fb81b4959f0e6c0da4acd807606d2565c9ab03692b2633a81b4958f0c3c0da4ac5854606d2561c78503692b0622981b4957f06d45038538957b06d4371853895770d840da4ab9836a0a3c29c4ab7836a268429c4ab5836a1fbc29c4ab387f20a62558c09505312abe4ad8298955b18e414c4aab857e0a62554c7ab05312a9e303844a954b0a0c2254aa3889616943bd4aa18442112a54fc1b50276215a54ec1b5116e215a54dc1b50b2a215a54cc1b5041e215a54bc9e505312a560b682989527239c14c4a918b9e0a62547c25305312a36396829895170fdc14c4a8992ae0a62543c63505312a1615d829895071e8c14c4a81853201cc30a4a7f8532250430a4a7d8c360a6253dc2990542185253cc29901ca185253bc2990a82185253ac299037a1852539c299140a1852538c2990dc21852537c29901aa1852536c419053129ae292885694d310c442b4a67818a215a532c65f10ad298e1de885694c326fc42b4a5f8642215a52ec8570e66037a52dc8570126037a52cc85712b2037a52bc63710ad295642b87a901bd294e42b810901bd294642b855f01bd293e42b838b01bd293642b802501bd292e42b89dd01bd292642b833f01bd291e42b882301bd291642b850901bd290e42b84bb0001290642b8143000128fe42b85a3000128f60b082989477236c14c4a398b820a6251bc23f053128d638e829894670f8414c4a31800201f442b4a2f8002252442b4a2d8002188442b4a2b80020aac42b4a2987ea0002513c08f00012896318800094471aa40004a21866a000250fc81b00012876000889506d1286e000857506d1286600087f106d1285e00088cd06d1285600085b306d1284e00083d706d12846000807106d1283e000893b06d1) (ReplayFast.packedGroup 6 0x2c4c3048861199e03bc23e8d71925e35be39d80d30b5a274a6b6c7a10a512f1e1058137178e10826b5c0791382351c38b4d69876e163c5e3875e9acf1cec23e4d65998e11a26b1ca9714b222f43888d61842a254c53e4d5f8c1a35764cd82291ab71a741ff8bee9ab327344614d5785ba35565b488a49aa7333c23e873b13a616b4069892f01de1c6c0ff85810b7e11643c6835f0a621dcc21f87e902920f4c03481750bba259c16580330d82105c4bb81310b12343446f8beb132a26c41238d09054d35460ad807711e210446a7c883105535365a08aad0f91352e29181b69a9333d44e04d478f820bda68cc3cf0f1135063e48b4505de19641ad80771a82053468c8d151a5935161b188b29a87128c0994d0b95f6342a6a0ccc31846060c134890900ee1f2405386d9155234fe62888469a7b31840d84d3b83620d6a69ccb6703f134de43081c70f1a213a693cd27141e230c2318bf308fa1cec4e985ad01a624bc07788609a6b2af41ee4d318cc614a443c872b0de225fc4f584871a621d1c6688cd70bc61734206846d17460d5421b83109a6721cc53b82b49a632e745d4840d06222f0421b82d106aa0e5423684210b1e1732697cc6316c20d5c36a82f3130a1f6c2bb8c5b15e22bd459d4d2d80a21f22695c53715d20a52694ca971836260410a4d27977e21c407e8bf308fa1cec4e985ad01a624bc07788609a4b33644ca4d2392ee145423e8d218e7621844e980ef0b5a24bc0694d1f95b612fa68ec5890ea20a1268dc0ef10c133b66768a0c9a330d6c6308c7f03060a5268bc36b1a0e069a68acd031165344e48e87549a23318c64b82ef0cb20d6c03b8b3d18fe009c30e829500f21b9c3e0871697b70dc40a388c497d728645ed8bea9a1f312c15987a7079d34361a5867f075a16244bb87510d822f3a685c671034d342656f8ae317f1341e48e81cc9a0b2bec5c9845f060a1f4a681c363141934063e0897899ff076c43b89850e0a13d267ec387080133ee48e837099f3148c2a44cf78ce21f4a67ac2f719e71f040fa4cf18e0a23144c2891d10ee0dc40ed8c6b0c0933be3308ced86c6004a675c3770946002a674c29519cf1814506836313ed2ffe5728ae3132a28645268beb097e2ffc1f58bcf11be1b04672867e981329145238609132a1b046044ce592ee1622670cbe90a2a11f40d04cd99362091a5f7c1a11116063c5f74ce399c62f1c210820b19b2338466888a516c62dac5d68311156e335c60785290cc60f1c2ec84730d6a1d2c09382a699c722945b482dc99c322945d38bad0e8e2ae41884bc7914a2da45d08ba7178e33443a38ab519bd2f1e13182d1072a2f1a66fc40d05ba2f0466ec2d10729336e668874699b32294609cb6316d60a9c093874b0d6a11cc2ec83c7086e0d54609846c99af098c168839508420edc2c7897f114a27ac5d08cd5890e178c2064cd383fe02a441588830e6a271c4c685290b9a30342368355086e0f1c2ec84730d6a1d2c09382a699a327643534bc1978205f25e1cbc3013d333e4198bee97d302c45f44bed91622fb2666c69711ed332e32082c699931ecc23b4cc7821a221a662c56903d5330e1c8802e9983278c35d4cbf868e20ba65ec511031132ee48785ee997309b43a64cb7882a02ba65ac9750c9d32ce17187ce996312740954caf874e0112656c9af0cf532ae18987fc995313740b14ca791ba170a652c2430e3d328e1f28080994303dc4354c9f8a9e074a64ec37d0031326e48c85fc993309e43b14c97885202fa64ac51917a1324e0c98bd09923245c5e84c8f8bea2f42646c27517a1322e3ad8bd099131a5c38a4c8797a20fec30a4c8597a2026c30a4b4996922f42641c1e717a132060158bd098ff1adc5e84c7d868a2f4263dc50f17a131e60c28bd098ef0ab45e84c7597a21e3c5e94c7397a2116c5e94c7197a203cc5e94c6f97a215345e94c6d97a207445e94c6b97a20dec5e94c6997a200545e94c6797a227b45e94c6597a21b245e94c6397a21d0430a4c6197a2101430a4c5f8d2e01ea62ec94517a1316e34b84af06d131663768bd298af0ec45e94c55809a2f4a629c9b517a531463418bd2989f0c645e94c4d97a600c414c4a97952e2f4a625cbd30d7a0a62624c65117a5311e3e88bd2988b04b45e94c43915a2f4a620c20317a530fe1d48bd2987b2f443658bd298772f441a78bd2987320e45e94c3797a614845e84c3597a6065c5e84c3397a6246c5e84c3197a617fc5e84c2f97a61d945e84c2d97a210ac5e94c2b97a603045e84c2997a6260c5e84c2797a626f45e84c2597a609c414c4c2397a61d4c14c4a6d94da2f4a610cbd305022f4260fc43917a530760678bd29837263c5e94c1992ea193c06c4c038f960a9a5e2cbc50ae60b725ffc34b15ca2b8c56f8bff0ea226542c48a1917d619fc60184be982f2fbc5f48515106625dc058858913622f3a60acb6b114a198c2948c0d16da163c2108c15178a2db45b38c0b062210dc16e83550ae611b413b813718253056168839505b9304e27381f8981b21e45b38c0c982309b43a68b4d16a221f2607c879181b23940fc4c0b9782276455c8ab704c605f43538bc8981325dc603c589136130165df8871139a29545298063079a230c25f89950f2e0eb4601c8df07d53006513822a97ff2fa41a580b10ea21b042c486091362)) (q (ReplayFast.packedGroup 6 0x19942a182151a52104c65e85fb1242292c5098c191576366c6b48d7b062236d45258d7b06222a840d08dbd04fe08740b982c3005217b43e58d69141e370c70f8dbb003e10dc1e385d908e61ad43a581270b7e385a70fcb8d007e36f45e38dd5154609fc10e8173058600a470f846d09ce07e45b188a517fa0b445e0840d190e218469d89d3098a10fc298878d0b7e049c3a5890b0d6a01dc239874909e2056c64982a51c41387e1aa8e1f086e36c270fcbef06aa10dc1e385d908e61ad413580771196386c2068bc105a2387c5f780a91056220c478815b0bb211cc35a826b00ee0a945cc8d9310c207d43c689850a620bdc21f89c1098a15844e9825b06b5387e16e83950842163c4528b631c3d370e5e28a0f1b8536d61538b4d16a230541e38db49b37366c0d085cd08da0d54066821d02e60b0c0148a4b1c2a0c4466985bf1c2d380e7018d610a02378451081e514b2287c54b8c230aca29f42dc82650962085465e8d290cb2325c6cd8a2103ca287c61185651496380c054882b11061cd44e38d610a0238a4713831119a616fc70b81a09c531cac43c81a10a52377a713cba317562eb420682dd114a178c3788e25890e388e4f5897e9c4322644e08d47091534ee5f78cc70e76096c23e835b17e631845a0826908c60c6c46188b3102e10bc5068d3a9b5f0f1c6d74e1b815220ac4418355086e0f1c478815b0bb211cc35a826b00ee0a944658c871c12324c44c811b09160bcc4c280e705ee1c1470d8d769c3f2dac430878d0a6210fc26289d304b60d6c70ecb410ac2374270dcdc90e8a019a6cdc2a7181a366a6e1cdc30f91386637888a49bbf292c5228663131a0f1c18885d9162611cc30488610d6a333c3a5847d024e1cec2df89d30f1a36066c084c49b87016c6b28dc3198632ac6ef81fa9c2f21843c68531087e13144e9873b08fa14544bb8bed0edd38562f687cb02be2914589860910c2187c1af8773060601a42ee82cb0d8225dc5f6876e9b0713146c188609c2720ac2084d61952e29646b04dc3998e370a708c4f10f6136866d080a89ac316c42668d609c1f1d1c40c87429c1b031c705c14706d5382664388f102b63644649857b085e0b5444c4e07996a35da702c3630cc1355e2c78d569c072a5c52c8ab30bf6380653e82150b721c9c2584dff890e2f2620385e310322f226feccfd073137ee13d86469ad7318c6b54df9995e1bea6fbcdbb1b7202a441588830e6a271c4c6801f0da610dc31783c7073a1764478847302b61ad4135807700d637a64a18de89beb2a5c52c859907b635826f0ccd705ba2e7c6f08d549be7335c16e8d57173e37862c78de1081937c63af87c89bdf13c40ad4bd18d8201a45e84ded82e60b0c014890b024e16fc3c68531087e1dbc0a48bed00d225dc2ee8deb85961b026bdcbab1af60b726d9c4f108e536d62ec84730d6a1d2c4548a73141e36d43e4805b1b8607ec5508cb91b6537a66318c95105235aa6f3c7c10e09379635a8d989b0b16fc2ee8d8500d1378e13d89869bc3178c21084870d8d36ce5e28a731aca330c6d981a09bbf32e46d94dc9815220ac4418735138e26341aa86d3086e00fc1e385d911e211cc0ad86b504d601dc1528dc89bbb1bc43954ddb8842163a6ecccc3081e375e4238c51014d346e68d892e9bab36ec3f6814d007e01dc00f826b086e36926e9cc871131370e658805b1b8603fa6b4cbc50bee35a26e8cb8d198e02a4415888311e2056c2ec84730d6a09ac03b82a513821f7c17b866105e6261421789ff03ea22cc6c9805117322e0c5b74dcf870e0af26e6c2cb0292372e03485dc9b93232c10b4dc78292371603488fa97a7328c5e94dc3959624526e0c98d138d366e2948663078e176423986b516a22d345a580a91b2609ac41581f500ee220c4c2873505ee271c10b87e11196366a5e8c5dd05952f4e1f3872117a604f45e84dbf981a0f1c29486629b7b27d46ddc2b91b7305a45e3cbc704ee2f1601b8bc517ee0b426d9c277178e29cc6d9846d0b9a139c0fc8b63114a2ff42c782d1178617dc5e087c9081a359407f8c87172636de4518821014e322c44c848b130a14d406d8c8119061e241ad876f09b636245f64db58bb211cc35a80a91b2609ac41581f500ee220c4c2814d11e20bdc0ad82a5042d36ce054882b11061cd44e3898d06aa1b4c21b803f078e176423986b504d601dc46580590fbe0bdc179898501ce07d46bb8d93815220ac6c988829b630f1c2df8daf8bb236b609384731b571ad43a54da9882e0d2c1658d879b0e17726d3cbfd08d9367e054882b11061cd44e3898d06aa1b4c21b803f078e1764478847302b61ad46cf4da58d6a0f1c6d1c5d908e5368641585291106198c39a83c7138e176447887e108e6056c42186b5007e367e13583b900ed36766078d9b908600fa6ccc26b00ed365e1ca8bc3014d365648e87d49b271764478847302b61ad46c8826b054a01da6c8c9a918ea19ca6c7cb1318122184165861f09ee0d7c1e98d8d8ee61fa26c5c35b1b1325dc28a847d11f6361e03488611b0b05246c1c78d1b0314c421f4d7f948a2c4c3048861199e1e3423e853111f635f621f814900d135ee5d18bad081a2f8e4528bc117c6163a6bccb6517562fdc18882d1131a00dc29485f71ad2303a6bbcb0516a22d5c5cc81be9aeb040c4924d73948a) (ReplayFast.packedGroup 6 0x36e46dd86591496370c1888d9f08da17346f9850110aa26946688d690c5e09fc10e80a91056220c54b839d16ba2d7c5b08b91114a0b7415381a10b1e10841ca82d117862f042068b9d19221d1c7168c9103422d841538b91152e0bbc32c8def024e16fc6db8c91190e2e4463180750ede36c45f687c91b120d6c44c83430c8e366c03c4db782b613c423986b504d601dc2568db69c5b00fc00f8437078e1764478847302b61ad43a5826b024e01dc2df85971b6d350635a84ad1b312b2e66086b9159607a266bc76f014e2fb46288d231b12211c46c88a319ae1f240658d409b6f1dbc0538bed1a46362446c8d1119ad35de5378a45193228445078413133a20b42dd87749b8736845228b131af6182443085cd181a11b40d082a706aa033410e8de9007e1b4c33183c70bb211cc35a874b024e16fc6e14cd78f1206041e74de99bde049c2df8dc38f1a1dbc2988bed087e25dc5e8c14917a134ee6f781270b7e1e34298843f098a274c39d847d0a2a25dc5f6876e9bdf05cc16180290e96242c35a807708e60ee46f74e0383ca380c3b08e171562288452c8a1f152e08542cc82d30fc62a8270bca2103ca296450f8a97042a12c4132804f0b72166416988bf0882292c44285651446308c5088a7d09ca29bc4ce8caf0f9a1bea701ce030f9a07944428e1703ca15945108a1f184634ec5398ab11bea0b4c3f18aa09a7736ec5e38e030f9a02a441588830e6a271c54b8a591496079444285650cb2288450f8c97184634ec6e18d7b062226346f985010b62358410a848d197a37a466b8dbd149635ec1888df30a0221540d98cd104fe08740b982c3005217b46b482ef0cb2288c64b8c231aee2d8c5b28b67114a0b740d0858f180610841ca82d117862f042068b9d190e2e4c3a38db71b7a2e4c643827f043a331c6ea8e2d1726321c0b980a9105618f43d886b509e209ac0ad807719260a943a48e209c5b08d40658e2d15463762716c6ef0b1a22cc4c2842f0916198444c8c9302b613c423986b504d6352403b4db78f92359407f8cc31b6d35de5e380a91056292c6bd83111be6140442a8d690cb2325c0fc84e708da0d5421b83c70bb21ec411a8d77171a2f1c054882b1106292c6bd831103f2139c2368355086e0f1c478815b0cb2176423986b504d601dc15287b1046a204c5518df30a0206cc1778a23192e308c716858f08422e645e0840d1c3632d47044b998d8e02a4415888311e2056c2ec84730d6a09ac03b82a515460b441ca864505ba2e646c981f5130a0bdc4e08cc3071a375a66bc03f003e1b4c21b846d078e139c2ec88f103f211cc3d8815b16c61ad411a88a504d62ff403b82d1054a13e44508bc1042e103417b8c871726324c4c2848b113137a65e38a4b1af60c44509848d1bd236ec6dc80a91056220c39a89c7131a35a400f86d3086e18bc1e3839d0bb223c45af8b9108e61ec40ad82dd0d6a08d403a8c9519ae09ac6fb850100ee1f2442a84f91aca330c6b54de9807e37a45b18b6515422f6445282dd1326163c132842112660e5460c82d1178210345c98e1a9bd32f1c054882b11061cd44e38a4b1af60c444c685291ad22a845ec81f90fc60d5427382d3086e1e8431583c7073a23c46f48c9502b5370e70187cd0cb2325c52580a91056220c2e6846d1b860d5439a89c71932372452580a91056220c2e6846d1b86387c6da4dc98622263421b85290da60f1c6068c0f007e17645b284730f621ad411a826b102601dc4508dc90fbe0bdc33082f3130a10bc07381f5044e364c5828cb5037e0eac0334e17952e29645258a211446287c5088ab30bf6385c10a4d49914201626bbc0a91056220c478815b0bb211cc35a826b00ee0a9440987c91aee359465a8cc31a92364a716c5d9015220ac3d882351026229467185bf034238b45b585d908e61ad41358e1d00ed38b61ad8d8917da1dba6bbc0a91056220c478815b0bb211cc35a826b00ee0a9440987c91aca330c4e087df05ee19841798985085e039c0fa82271b26019c1d58d769c570b74714c8a51c2b0e546ed4db19922321c6318d65198601e444c823906c60b526f4cb91015220ac44185d911e211cc3d8815b0d6a08d403a826b102601dc6f48d6b0f92330c6b24d3b94b2292c5118a1f142234a44c08e178b3212c41698265117e013c6fc84e49bfb0f0407f4e1f96ae292c054882b110617342368dc306aa033410e8c0d181e06841538e1f007e1b4c33183c70bb223c46c984730f62056c0fa86b5046a261413582f700ee0a9427c88a1042d387e4308a451626182470f86b50e96049c2df878d0a6210fc0a480690bba0b2c360897717da1dba70fcb5916ae2d540b982c3005211cc31e84f1046a056c4098e1f0b7e049c4858077054a22846c88dfd0f6d387e4308a45162618243c68531087e052403485dd05961b044bb8bed0edd370e1aa8735138e2d4c188898d086e1b4c1e3803f11e215440ad4db596ae2d54054882b11061cd44e387e10a52210c331803f078e17646c987b103ea08d44c288130e0a019a6cdc4a30b79380e0f285651442287c6118e0314e62ac46fa82d30fc62a82701c9fb03ca15945108a1f1846380c4fd8a9714b229140f288850aca0bbc32c8c991442287c64b8a11141e29bc4ce84410eea0a3430782d312d6102413285990c5620b44b986c30c22))) (q (q (ReplayFast.packedGroup 6 0x37ca5e8cd77015220ac4418735138e292c188898d0a521dbc5f6897703420bbc32c8c970b9a334c23685bf06aa1b4c6c4843706b60f1c6308b3d0bb211cc35a826b00ee391c14a8a0d085e27dc5e88a1f1c012f4601f8ca71692291443086050f1a1f5c2988609087e2f426d3c36310a137463e48b8d029a31842b0829506ca28341b582f3085e24744ff88b3018e34b472480591bda2e0c5bc8b6f114a37445fb83c705a210dc6d3835498070c446de821d02e60b0c01485ed1152300c3a58c151b4936866308d190f922e342b08da097c72e745d28ba7081a2f8c16e4d199a321e226a4ce4718c205e408987c9046a2d0414a836b123a031c6a44e5b8792396639382fe9a8b35144284d499a92303a68cc10f1042346272bc03f087e394429885bf0f193956671840d17820b441ca8e53054e049c3a586b508e617641e3843706aa2ff42364e5396da0b72728cdbb0da610dc6d78d3988da2f1c69c4d798ebe0e546bc82dc9b0321843c68d8113f5393e21f84c49c9b350c0054e4b88fa333c3044df38a02355455a8df29c93009c30e89c09a93060c6a44bdb994e2d2422f8bda9c8f060c6074e459aaa2ad46f04e41949631846eb8e410f9222cc2b0842f141a0a52716c1831c5935ee5d688a51756163c6bd84209b1f22a40af8b151afe363c2df82471c87049c68482a69c83292c6eb87c9029a15845c6831a9b8f10fc6e3835a9c7f0e1c0554d7b975235ea71ec6af014d38ee26b8005088a28226bdcd7b156a1d1c16e8cd11c730e5413182d09c4721e4472872b03f22d8c5b288a505ba388c3784e3788da2f1c0fc4dfd8f922ab46fe4e359aae22942c784211c660a5c5e64e33941238a4718cc53014d35de0d08d770edd38be62b8a089c03326c51c8a5911fa34a447988bd0b7627225eccc9b152e296426082ff12d6099445e83c917b1351e6a3897897cb121c20385e310322f2a70ecb6b114a2db45b38e1d03b9358e64d8a3918362a5c52c8c231422358c5f2844105a61a542cc8bd89ac7326c54b8a591ac625ac4e488f303b215547004e1d85ba27ac0fc897f160b1bc41274e1f8e6a042a5ebcbd70a5136d616980091575372643c85289833326c54b8a590e1e16c45ecc8f303b208526f6cb4b169a1bda6aacbcd08420edc2c7897f1aaa22946f682dc9c4b198c21b8529062221e4712872a9bef18746b54e09996e28226ebc5011bc22f343f0892503ba02343af8dd717462eac5d6840d05ba22942f18053090e38226ebc311131a14a470cc879181e1cac5b18e189c1327ac05c4e1b95422aec33285af03812e6629181c29bb3136c3c44e21981a14a26cdc5cd08da1b4c4218663181a36be6d782a69b63332439f4cd78bb21ec411a4e29978619145e08bf7081a0b745d08e289bb7376c4524bdb89ea2f6c3024de990c21e342984db7814e10345e086449aaf0edc4bf86c713d610846ab4d6b991a1acc6b54e2d85b201626d6c57b06c602ca688cc911a2138965d48bab175a1d1c16e88a510321bc42038e249bdb27ac5d38ddf890e1d1c40c8406979b140413182d10d8e0e5424382dd080e178c40c8bcc9c5711b46dc85cd073a2d745af8e2a9c4f37842e6846d06aa198c21b8529062221e4713872a9abf152c6af4d5d835235726adc8c71ab536ee6dd801e978b2f142fb4bef84b62fba6decdbd04fd36e66dc862e978f2f1c2734c13978e304a6d0c31b1a2a0a526b3c66106c6089a6bbc1ff0b7e36a45098bed0942348c38d8581054e2b946928d08979314045e44e0f9c1e224a539c97f13d60b7250fca1f14e606826b0c2a71beb160438d4a7383fe16fc5098a73054e160438d8d2317da1dba539cda915ca34244ca8247136212843b74e1786c615ea701c4a30005287e54b8a5903ca28845118a1f1c0632ec70b8cb70ec208542cc813f05a610243f1829d141231645504e179c0632ec52581e5110a159432c8a21143e308c70b8a731566254c6b18df51ac225ac169850108ea002455d8acb1b8637cc18885cd08da367a70bcbc71b7619647018e17130217ec65e80a91056220c54b8a4b03ca22142b28c991442288c50f8c97184635dc6de8bc71b76196452585fb1c0626043e689fb1ace3684054882b11061cd44e38a45162635ec30488610b9a3034667846d03420a9c23e83551bbe1cec06686d313a6087401f84c51bda10fc03b853107721e340ad85bf09e236b26b3c31104fe367c10e846d09ce07e45b382a70342218469d803f003e10dc1e385d908e61ad43a581270b7e1e343b7853117da10fc4bb84c50a2a274c6b34d779b860c446cf846d0b9a139c6b48df30a0233444d281b31ac235dc2bc848d1c5a2a8c0fc8b6316ce229415381a117fa0b445e18bc1081a2e745c987471b6e36f45e38861172619646cf846d09ce07e40d08b67054e2a8c2e68d6904fe0874054882b152e288c64b8c231bde37a409385bf19ae36f40d088610b7e1e34298843f029201a42ee82cb069636a452286091726321c551827f043a05cc6118a11141e1bd41dc8c930ede029c03b8bed09423144135875117aa211c35a8463114618f446187c9046a028c6ea80cb025e22644468cfd0235335e0ad84f108e61ec435a823504d601dc2568cd69b6f00fc00f8437078e176447884730f62056c35a82350e9609ac09380770b7e165c66b4e2d9b7a) (ReplayFast.packedGroup 6 0x24dc6f6805916fe2dba5e7c8cb08be2e7c6308bcf085e28343308375052a3924719c1831c652f3e465822709e92f6e60d8a230cb235dc5e88a610e4a292c1888d811b7a08740b982c3005234a403b8e35015220ac4418735138e2634669886119c6300c0af861f06be1dcc3f483d30b1e108472a8c87173e37cc2248e51007e35a4609809907da32740d082ef192e28e45228a11141e1dbc5f6897717b62ccc59a8b3d168a0d6c3e484f705960d2c3608aad08be232c20b87510c122f3c27284f5094232bc1e88705044e23145ea89b105e62614217891d08c6091c3ca89ff12f219841b888c31a121f4c0cf861d16562cb45b782d908c22dd402c4e3396de358e5a58b4d042d2f6e4658bda9c6b02a441588830e6a271c4c68e51007e334c6098dbd043a32ec25683b91c6a38de6cf8def1a72049c1534d2984d6242c35a812708e60a9c2ec8c15078d3906643845f172622626c0cbd107da06846c082ef034216fc7208b3d06b636245f6876e9c832f4452583111aee1964720807704d61ad423985d9078e10dc1aa85bf192e0bbc0d0876f17da348c6c488d906b6318469489f7085e283471b82949b031e2446c8d2317da1dba6eacd2317da1dba71bc85316ea38da6ccc2f313fe2dba720c5bf05de06847208a4b1aee02a441588830e6a271c188898d192e0bbc0d08bd10e4a0fb464e8d9903422f441f68dd5167a1e2446c8d2317da1dba6eac1a117a20fb46ea81a10b7e35dc52583111472325c32c82ef17a2257c6c08df303660a5c2668d690e4a29841f68c9d18362a5c6118b490ede2fb46c48d631692355c6b48dbd043a19645118c23197612b41dc8e331b3e056c7148be31b7213c405384730d6a09ac302835700160bcc13d85b7026634445fa8aa3156234fa688c39d16ba2d7c5c88d11175d358e6b186049bab1e2446c8d2317da1dba6ccc03f0da611b46cc8b3d0f1223646918bed0edd36665e38c6103f2060c14a8a0d085e27dc6cc8b490c0936663c488d91a462fb43b74e4186b636245f6876e9a530fb43c48c9d169218126b1c8cb18c21b544fb8371130a10bc48e8577141a231414a85610f922ab453e8a6f09ea012c1d78b3a9b0316fc054882b11061cd44e38a4b0622263429485cd08da0d5421b83c70bb211cc35a826b00ee36047238d8311b2348c5f6876e9b030d6c6c48bed0edd36166c48bed0edd35565a4880d033d360e63083ed193a1e245a48b3d052a283421789f70c092f460d0876f17da25dc28a847d0e76274c6bb82ef0cb228e460d8a9714b2292c5228a1317a229fc5438a951522360c55a85fb042a16c46aa85cd08da0d5471283c70bb211cc35a874b1b0a355466985bf1b0136161888b13162a18244ca88610d822f646c282ca9b072fb44bb81a1015220ac4418735138e1f8464b8a3918362a5c52c8a4b148a284c6c18b13162a2d4c5aa8ba31af618244ca8861081a17343608bc108da0b2c16883550bba0334034821d029205cc21f82c30a6200a43c685ed0b7e358c6cd8bd906b61d2c4858c610d6a01dc23985d9078e198c71385290a02386472385b11af20a5410a8d290f9228343b0803f0fda10bc6e1822700cd360e0d08bed12ee145423e873b13a602a441588830e6a271c64b8a3918362a5c52c8a4b062236f44c6821d02e60b0c0148d83015220ac4418735138e325c51c8a59149634a42d885011be6389c66983c70b7e17646c4847306b61ad47208d989b07360c6b48df30f9221842d88dd5042a32f43b08dd710c2292c1888dbd043a2fb44bb8a451b1216fc6718e510b1e300c01f842102be136c72a861f0f120d7c3b987e907a613dc165834b0d82105c3a88609179e12843eb89b117b6091c6f78e429baf0d6c6eb83111ad202a441588830e6a271c4c68dbd043a37446cf8d39054e27ec2628d3b1cad375e03b826b12161ad423985d9078e305415381270b7e1e342988dd697a31dbc5f689770342287c51c8c1b149629145098bd1156a38045898b151af618244ca88610b9a1b0423682cb06aa17740348149087e14c43c685bf17b21d2c35a84730bb20f1c60c8e249c03287c51c8c1b14960c447008c191be5380632c8d770b9a11b41aa8437078e176423986b504d601dc054882b0f620bbc3b78bed0342334c2df8d8906b6220c39a89c7131a14a45e886d31c32287c5118c97193628e460d8a9714b2380401f88cb183217ec5e682150ebe22f409f896b0812272414e88f31a9232ec1dc8e2f1b3d375e21f84c513f5360e5f689770a2a11f439d89d319a616fc6c189fa9c03287c7004bd18ede2fb44bb81a1143e28e460d8a4b148a284c5e88b13162a18244ca88610d820b2c2ee8069029210fc298878d0b7e2f643a586b508e617641e38e27183214025ecc8a9024e057c153861f1a120d7c123877313621fa425083d317be36960ba89669ac712643fd894714060a2c3368709065613dc4b383d317be1fa4250877313620d7c123861f1a12057c3e582a697a3287c51c8c1b17a230646f94bd197a235dc054882b11061cd44e38a4b062226342948a1f1ac606843b78bed1a460bbc32c8c971472306c54b85cd1c46334c23684870b7e23641aa86d31b1210dc1ad83c70bb211cc35a826b00ee369401f8c1917b2232c6eb8bc91b4234645a087c89b4b287c7004bd1943e28e460d8bd11832)) (q (ReplayFast.packedGroup 6 0x24744ff80c71382016472482a5073a2dbc0ad8e2f18aa124c002844509ad360e6c58bd10e4a325c511865905de35dc0d08c9d07da257c53080991b02394401f80a91b0635a46ab8df3052e21543748e37167a1e2446c8d2317da1dba71bcc6114960c4455e8ab51056220c39a8c1b152e38dc5c08b83174e388c3a3835519a210dc13183c70dfe191447888cb1b3e0a54506800306d610bc13d891d044e22cc37280c71a5a270402c8aab054a056c7178c57000a11141ee84d70d5e2044053881f088d38de0d088cb1c7a10bc71b878911b2348c5f6876e9b0720ac4418735138e292c188898d0a52360c46c8d2317da1dba595c35b165637cc43082971b12338c2c78c03119610840af861f06be1dcc3f483d309ee0b2c7188d39165e0a9c16e8127072a1d2c16886b504c611cc66885d909e21d1c2d08e2b1c76231448e83711ad6355430486c112ee2fb43b74e3194960c441aa8437078e176423986b50e96049c1538d630cc210bc6744d898b7e36245f6876e9a5301dc1358d290d6a11cc2ec83c7086e0d542368e230b9a22946f986e91c6216fc6ea88d90f122cf46c2835a9bab348c5f6876e9c63292c188843706aa2cbc16e846d0b9a163c2108395178635a47118c15034238c41ad8c611baa10bc5068375052a214c5ba8b6f0686277c3e480a715561abc5f04dd59c6e375270cc8d90f1135ae3c484db1b122fb43b74e3b89ea20442a882051c752cbe2368bc7165d38ae6dc8c5718aa313c0ad8e2b073a0a945e18b911ad6029a71dce3b02b5370e02c82d903f138c62df8d8917da1dba6bfc2630c892cae525831119a616fc6c24be1952e292c69a8c5517c133a60a982270c06292c1888c13157a29641aa8437078e176423986b50e96049c1538ae315ca2db458c8baf093e20426cfccc30ac222043e480a715561abc2a94e3d98c228343308375052a39246618561110238cc3e48bf71556154c3228e3c9c6f2d244fb86049b172f443928c97144619641778d77034232741f68a611b02394401f8a4b0622306c1dc876f17da362c65d8dbd043a334c6f982971c5e38da6c5c5bf1b1606845e88725192e288c32c82ef1aee32741f68a611b02394401f876f17da348c1dc8cbb015220ac4418735138e292c188898d0a52306c46c8d831be60a5c7178d9f08da2f1c6744d839c8e360a728c0a91056220c39a89c714960c444c68dbb0da6394421b85bf078e176423986b504d601dc5958d7f06b636245f6876e965716fc595846d178e318471889f71b863752595c35b1b122fb43b74b2f96ca07e26bfcb3d0f1223646918bed0edd38a60c18817126d37563c488d91ba933a62df876f17da348c6c488d906b61e2459e8c611c6227dc6e1878911b2348c5f6876e9c6310bc5068295030607e2711c46d178e2d8c0fc4dc39692181271acbaf16ca07e26c0cbd101321c94530895f07da32740d08d7701520bbc32c8a23192e29146c08b131af6182443085cd08da0d54066821d02e60b0c0148d9b007e38d46bd85cd08da0d54066821d02e60b0c0148ba3081a2f044308a13162a26545228b130c1235cc60d8a4b1976370c65d8d7b0b9a11b41aa80cd043a2e8c2068bc1095a0ee43b78bed12ee1b0416585dd00d2052421f85310f1a16fc5ec874b1bde1ad423985d9078e198c71385291c46140432282971c61370e03b826b12161ad46c7847306b6176463083c70cc6389c2948e231b86140460687a10c8a32dc14b82a71412049c62c8c5311b20e74053878913be2d2459e8ce89c6b38d46bd85cd08da0d54066821d02e60b0c01485ed174610345e082d1148a2c4c3048ccf08fa2eb4452886117562ea45aa8b531056220c39a89c7149638a45988d7f165e232c59589ce9aff0d6c6bf8d8f11f61d2c03486b508e617641e386631c4e14a471182dd0a02386460686451a6221546bc82a711961f2c4e7815f09b60f4411388c50c3e1e24179842f123a0d7c5a284bd10a20dc43b987c9060627ec1e08dfd155a11a40cf85e7159a330c05383cb181e1ee42234e299af617342368355019a08740b982c3005217b44308a45162618245aa8b531c5211cc2ec83c70cc614a460682a70f96057c30f835f0ee61fa41e988cb139e089c2178a0d17b63184723829497b70d6c27b82cb0d8225dc5f6876e9c532eb45d58b5516a61ad43a58d8f1c520d6a71ac07704d6242c35a84730bb20f1c3318529181a0a9c09385bf0f1a14c421f814900d2177416586c112ee2fb43b74d8197a21c9453083ed193a35dc054882b11061cd44e382ef0cb2288c64b8c1b14960c446de898d043a05cc16180291b023944601803f1a5201dc71a8bdb0f12136c5e78cd319c6163c2108e5503422fd44658b2f173e304c69f842f141a19841ba8bd49a7f117c11384f497eb0d6c6c48bed0edd2f3e5258d77015220ac4418735138e0c444c68d8119c6300c5e883ed17b61e2426d8c1b1446196453087251b7a08740b982c3005234a403b8e3519a6163c2108e551ca200fc6098c9d03420bbc64b876f17da36245e7835a9a2335cc2df88d91afe1e2459e835a9c533184465806716570f4411382f3085e27fc506866117a9366e6bd8861148a2c4c30480a91056220c39a89c70fc2366c2df878d0a6210fc0a480690bba0b2c360897717da1dba718ce3114112f567248e339c66) (ReplayFast.packedGroup 6 0x1bfc39a4d598dba28041c387c110b215dc59d8af514de14ea50acaf50a75362e31482b108c6362c50a8a111ab1362e68f8d8a9b4b1dcc3f483d31b49348e01482c3179705cc711c21d1b7b36f406683551c460b445e5846d1a4617326afcd5f10c136261aa84369ae321846b88ce09a5b1a4c04b8563180714343268bbe981b057c60bcc17181a2f846014d2397c20c4260bcd7b18192efe0d08bbf07be073c49780d30b5a274c39d847d182e091c6fa88611abe0e941ef4bbf80861c6c1d28bbe9a4f349c38d858115ca0a9a5f9c1a115ba2fca693c1a115ba349a5dfcc07054d37d668482a6943b28746fa8bbe943b2b8c1534cd983422b6c5f9cd8b08fa2fca5dfc1a115b6349a5f3cbe7177d2cae71b8b2b0b1138de71b8cd9143a28445e14e37943238744ca4bc3939a2fe270ece1d1786037c476836897872f0c42b882701bd2f0e000890706d1387670e8bc3000217a41b44bc390ae0d0406f4e1d81be05c41b44bff99960a4a5f5cd09048e2b94571867f1362237c5f589949b532b7c6c58bf308fa0682729ccc312b92f0665386049aa72c346a9831116d622945e082d11ca614a44c689c70e6a220c41580a91b5133de5a78b4b19ed36a60ff85bf1a12091c430878d0a6210fc0a481a100d236a42ee82cb17fe26c4250876e99a31e6447e802c9aa72c1c55b840d180e1c6c021864d0a1a158c04b8693157221843a38d5319a224942f184871c39354e5868b0b16121f8417d89c706221cd452881a11106182441580a91aa52ff6658856a9c4711b47118bfd114938966508c61193638944264e358c3e0d7a5f0cab9156e37825f4cbe90509333e625810f150a08925eec1a108fa14544bb8bed0edd33860d08b13161a11f46708ccf17b934e61e0846899d32a14625882107821e6c1128e599cb20fc26aec0ef1ab92fde57d8b8d168e19c40d3831b1c6736540e64ce394b208526a6cc9d00912cc654f8a99155a14b42724e3d9362171a70ac8cb1c2a1c5c3e0861d05ee2baa6f9c96b0e2229f26abc063079a27346664d698b5e131a669c7e1138d304e39a88829b0729b41154d979b2e0b726a7c0a90e6a353a67bcb8d19ed2cae5248a4f17e2044439d89d30b5a034c49780ef10c1344e59d87d31a261222606c5cd08da0d54066821d02e60b0c01485ed11521f2c3a582a70d6a303423985290bb2198c1e34d8b81fa118c43888c3141e2efa6f0cde11c8f2f8c66d4def8e4e0f225ecc58104792f264e9873a9817121c54c8a9d156e2ae46058bc90c8a0a5c0538c530371370e2988d7d9afa1772575ccad13822bac2cd4bf1869625dc3a886c117e13856631861d00f1394e7298e15181936fe5a48ca71089339e5a78b4b1726189c3e94cdd9816337416e4d9f83fe16fa603cadf1a4e0682604cb49194e04d44934d0d962e2c545898b0d0696343460488df050a2fac3a88c07132934460368c2f10292f2e5d48ba31783098c5e08cd1179535c60778d709b1f128c1bb4e2599da214a6b9c44718da24d2728cb8d19362b8c56f835700160bcc13d89d106ee04cc49689b919321dac47c4d9b98c2214c6768bfa99df358c6778bfa9a0f0dc46838bfa9a5332dc5a88b4b1b22273c6f3cde703e9360664f83d497a32f4404c872514c2257c1f68c9d034235dc17786591446325c60d8a131b0234a458a8d7b132a173423683551b36033401f821d1ca22eac16e80a91056220c39a89c70fc224940ee808d175a229402982ed069a35ec2e6846d06aa2ad45d487471ae6292c3bf829712d6389440c8951078e101c2ec84870f7a11cc70e89eb0d6a0a9c05c874b04d6363c093807706b6344446c8c611b3e1e2414a8b4919cd39467288173058600a44308b131b7e0b2c2ee8069029210fc298878d0b7e370c65d83b90ede38bc6f78bd89b8701dc4858bd90edd36fe52286090d8225dc5f6876e9ca335ec2e6846d06aa033410e8173058600a47288dbf1af617342368355019a08740b982c3005217b44308a45162618245aa8b53162e2c5446589cf07a2089c179842f0fb619846b182a718b61f2c093815f0e96187c35a835f08e61dcc2ec87e9078e0f4c331852910f223946e18e4706b613dc16586c112ee2fb43b74dbf80ee09ac48586b5024e11cc1538dbf0bb139464308a45162618242df878d0a6210fc0a480690bba0b2c360897717da1dba694cd8117a229841f68c9d034235dc1778659192e292c1888dbd043a05cc16180291a522f443928c97144619641778d77034232741f68a611b02394401f8a4b062236f410e8ab5183629146c58b2b1b162f443928c97144619641778d77034232741f6895f14c202646c08e51007e292c1888c1b14b231846c18c1319a635a46ab8df3052e215437488cb1c7a2cc45a08d4d19c610bc11d8a0d00fe19841ba8e491c662e545cd8bf718ee191457f8d9f13820a9462f4ce394960c446698d690f92338c6de821d1836284c1138ce91a720a9c093874b0d6a11cc2ec84f1078e2f8456086af09ea15440ad8e2f000a111465a89a304a21de4324831c9c7b334c671858f0842355c6b48c1318c236f410e8abd1c7a10bc0a98e3518c22d2c5a68e53042e0e540638bc3123a367c1b582949c6b0a9c093874b0d6a11cc2ec84f1078e168421b835508da36e45e38e35174a0b741ca8bc31b3e0a541b2836b05e6)))) (q (q (q (ReplayFast.packedGroup 6 0x128c2de8dfc9f1f2a8c1b182391bf92f2655187c10e2e37f275ccaa302ba37f2606c861038e303430f86de9abb21846ae81c69c6b21846068e349b8b27ec1ad8eb91b89372e4fd8eb91b95393e4fd8e4f1791356e4fd80d31ab536361ad8d8d07a613da5f7c35b17de034c2d64deb834237ac3044e4b9c9606826d2cda503413e360d082cb06953e2e0d0847d0a292f66142876f0be612825f6c2850ede1d445f64db9850a17cc0984e399c720b726c4c39d062236e46c44e1f873a00fc6dc86d29adb35b41ce4d759aea0e726ddc311007e36ec21b4e11862211b46c44dc19b820c42696cd2d05f60c42711c15b046a388c7084db382b6388c6d94bcb979618f411a4c03846a387c6014d23854e01dc691890b024d357e153878917b2357a6d5c2a71b56049a7c4c0330c11383e707840c9aff35fc0534dbd9b7a168426b4f878dfe135a709c0771c262efa582c8a5160a07e25e2c8a50f922f142c74ddd9bba22927c2c8e503f12f1e5e381f89f0700fc23686d2982f00fc43c88429bb3305c6ec4aa18e4e264c5504a7d8e4e16e453e4f818e4e03c27bfc72707e13df639387ea987316bc1bf8c389ef716bc1164f798b5e26ea7bbc5af0d1d3dd62d78866975f051c3f98bae96df051c2a38b6e9677051c2448b3a9ee7051c5054f718946072c5b74f6f8946046459d4c5b89461d9c62d4f6d894604027b5c4a30bad3da6251803c9ecf128c3834f658946106a7b1c36305be04927b0c36306ea2dba7afc3630186316a7aec36304ad3d6e1b1883a9eb30d8c3c14f5781a221b461c4f5581a2055453e4a5781a2202452b4ce381a20bd46714f5381a2265a7a8c0d10cdd3d3e068821e9e9b258c4698a7c9a6b258c26a8d349e97258c1254f4992c619a263bc545048231da7a3c5450f7e2cea58cc5450a4e2c627a2c5450332316a7a1c54513213d062a287ba9e7f15144864f3d870e16dc5d74f3b870e125c0924f39870e1db458c4a1b870e1e5450d4f37870e062a79ac38701cd3cce1c3891e9e630e1c25e4f2f870e132a607c64905ae303a796c6490fc62a82795c64904aa295a794c649117d3c9e32487789e4b19242ad4abb8b760dbc55d4f238b76006c61c4f218b76174c52b4f1f8b7608cc69a4f1d8b7622f46714f1b8b761dfa78cc5bb05213c5e2dd86849e2b16ec0a04f138ede09bc1734f118ede105c2504f0f8ede25dc5f64e3d932a199c1d681649b1726543338e3d1b153c363e088d1175d3c2e3e0801116dd3c263e0894b18ed3c1e3e0857716753c163e0827d16313c0e3e0865d18b53c063e084509dff1f0433b4efd84ce303a77dc7f71a693be646a8d349def055c69a4ef58e2634d2779c6e91a693bc60748aba9ddf150c55d4eed88762a82775c1d518713ba61838c389d1f201c7474ee7846229f2772c4cd14f93b8e09f8ce29dc31f746714edf8b32338a76ec5b119c53b6e4758a569db305bc52b4ed789da295a76ac153175d3b4e1858bae9da313445d74ecf90c62dba766c3e318ed3b2e44b8b3a9d93067458c4ec792462c62762c60118b53b0e41b897e9d8307744924ebf905602a275ec45906bd3aee20b81309d731dcc1814bef93a62fba75ac4e11d693ade46f8eb587d62f9a759cc9b0fbe1984179842f0eda004c29784a5083e2c62677ccad19dd3ac665685eb19960bdc29a805916fa24d2668ccc119a134a66608d289c9332b47244df7995a2a8c5c88df6996f33040334e2f996e38ba757ccb700093ab665d842c9d57331c4dc4ea9998e1bba753ccc70d0d3a9666383b49d4733040334ea199820ca2658ccb105993a7e658847e9d3b32c43db4e9b993a1b1274ccc9b0a5d3a5e64d892c9d2b326c3054e9399362132748ccc30c753a3e53f84e89d1b32ec1284e8b997605aa744cc9d0a353a1e64e8034997332e40104ca3994622aa742cca30b093a0e66584fa9d0332dc2694e7f990a076a73eccb70fe939ee65b830c9cf3330434d4e779982204273accc109e939ce66089ce9ce332e40824e6f995a0efa736ccad138139ae65682169cd332b402c4e67995a166a50dca1b08c1399666589d69cc7330c4124e619996184a72fcccb01b5397664e89e89a33327441a4da1998227826a4ccc103d1306666085669c0333041c74e57996e06e269dcccb065d374666586a09c87331c07f4dd7998e154a5eaccc10d7134fe660802c97eb32b42ea4e55998e1e6a5e7caa3108d2f6e64d88f2981f2afc3e14acd99621d626fecc6300f135e665686f69a63331c0284d85992e14726eacc9b034d37366258dcc97832d245e04d6b96aa32fc3a74ccf994e333a604cb431811338e54b8ce2981732dc6054d839942360a6f6ccad1bd9358e6568d629b2332dc6c84d73999635ca62fcaff18bd34d66268d349a23332c6884e3b996e216c61b853c9a67331c6994e1d9c3a0f32715ccb715322a741ae8c1f0a792cbe663831a9c63344c6398e409a27321c5b58ae3169e2d2c5c98d05060a2bec22f82731a26151453786170a7537ee0ad88f11105390655e8b4f169634147208dfb0835370e25185de9b9b329c03282590b51343666187ae97e32fac2c48bf1059606826d8cb6d16ce36c25efcb470ce22bec5fd4df59ae21c6c43081ff0b0216fc6fa8bdf0f1a091c09885311a1a10fc6e681a097bf21845ef878d1b861ed268fc4d71106) (ReplayFast.packedGroup 6 0x42465e38d6ca11f2d9c8114e719a122b945268e3d210e4232582cb6d16d6376c71c8beb1e223e346be8de90b7e07fc75f8c131a1238d46d289e71e262b945838f89149a38f45e68939161a30541e38da319761564071890110f637947c38d97210e423404886e5160a322c6a98cdf112239c46b98cbf071a34fc1c48bc4960b32045b58ddb179a24e4582889119b6188c72f8d3f071a141c5e250879d7e28dc843508d9bc6422e64b8d62a10f2dac6ed8bcd0e1e13e40a68cd7210e2f12844cb0d182a0f1c6d18b0717d638848048f111b823e346098d9f9afa3afc6cf8de8966f323c59b508789362a545ed5085950e31de0948bda966f0e6408e8f731c2e123c6428ae519022c1416788911aa63ef459b8c76960b32045ff4c17a03a2d9c7c28c169fb72a3c2058dd6a03b301c6698d2d182640727a3cf4714de2e1c2a286171429309e5a88b4b19263a0263bcc77184e3f6a760cec116ce2dac58250839b46215475f8de519ae048c0d18d331f8a016c62a8de09ce32d445a68e70a10315444098ea2a0ff2c445878f02a0fb2d6c6b6507b9ffe279c5298a5114963fb47c48b11161e2c1c5e18bd91a4941e65f185cca0ef2f842e65075951e2a4c82f8dc6a0e70c5c1f78ea2a0e327340318e1d1e8941be32d855d1de541b66418f92a0d72e046ed8b9319bd41a65858b0918b53fb67888fed17d9419e5ad8bc6a0cb2d945e35063949629446f58be8a0c30e4c7d2505f9bb237a25dccbb91d4141765de8ea097e72c4c79e4cd99b5233645f98f02a0b7397c6a28b2ea0b33e2c7875057904207847235055848a3c4457050539c26304c3318dc1078e37d4828cda31bc93a367048eaf1d1a111418e8f2719693a367048eaf088a3a32827cdeb17d1413659f82451906277c5fd904b99da3e52824c55111960a947358d910f8a381a6a8cf8b1c962c1c5f44bbf977e003c2968d50a02b3e3480a504794e63772810cc57204141166fd8e12a087188c70050419f1a347281fcaad1dc940f6784853517fd40ee23283ed1f12347281acf8d206940e66418d2aa06f392c7c58a4517d140d65f6902f1e1d40ce75d89e71f1229146dc50319426285c4e68f90a05f29146f54d2d99a634b46098ebf1be940b64518fc4a0572694559865b09c63bcc6178fa8a05317ec69a502798b23f12812c3891de52f962808be49aeb3e146ba5023978e3e0a810ceaf1c5e111465a501f9a3635ba80ecebf201d383e4d285011ea633546bf8023189e3bea761cdab17d63ffc4f38a4b17b22c1c8044ff19fe22ae455b8ec314e62e7c5d28e0ea0373e345288a4b202940667888bd9160e3e2280bca99153635243758c18a02b3c3c5f68b071bd5404e54f8a99155a1392808ca511c96292c5838f8b17d1403e0ff8d610b7e40366c38bf0a007400c66f500b94962fa47ff8a511f1234745f58dab1bd616fc6c350099ffe29447c48f0f1e2237ac5f58ffd9afa36ac7fe500795722adc802cd7f1b6e400e5ce8cda9b1737646f48d7d14a2292c6728ff39fe637aa800cfff14a2292c8008fff13ce294c5258b0f160e04d45ec8d8aa00340047878e3514a6294458490031afa37a46ec80b71b4a3fec6c5500394a237aa570cd8b15c2199c33f816495c32b745708bf8a0033e245f64fff9c6a36927fec5bf1bd13fee7c48f109ff3361c7c64ff796ba2e446ac4ff598fe3e625f8ca5114962fc27f9cf8d160e3472666ca5514a638741118ccc9fe32ae455b85011bfd3fbe7f78a5314a2292c7c68deb16222c3c5838bc31a3a34927f7ca53149633945f48fed96162c246928bc299ff29646428cfe99e3329c5a48cf0999b27340318ccc9b372cfc6508d9a9c2b2e445518e149d6f018c25f88c3132a0eb475b4eb580c612fc4618667008e3ad27f5cc4b194e0e4c2d44e2d89be32b47164bcf984a1c9c0068bce9fd329bc393860f13393f9e61285af13f22f3a7f2cc270b5e1bcc3444dd3957a051c4b68dd29fc72e1c251877d14293f8661380d111721a227efca6f01a206ac4ce4fdd94de258c498899c9cff29642a282b71cfd3f6e5cd8387084a02ea7eccb87070e216450a4fd7984e192402a86889fab29bc324844113393f4e61285bb0dae2f3a7e8ca6f0b761dd44ce4fcf957a1f042458dd29f9b2e1c3e080e114293f2e52c87c110ee39fa7e4cc25038a2f3a7e3cc2506b22f3a7e2cc2503662f3a7e1cc2704221a227e0ca6f051a26727dfcabd0236374a7decabd05aa374a7ddcabd0142374a7dccabd0c8e374a7dbcb87089a28527daca590f3e39fa7d9ca5908d639fa598c73d14762cc268bcb3f1942320c57d8c61193619f426488811a2e0a52714cc611942137c7144d55994e1f5c6aa4fb1998a12d2600ca6d19423002687ca93194e343a6fcca9f1bf13ebe54c8cbd0a3d3eb6655839e9f57312c65387029f53312c65380649f4f312c65383ce9f4b312c65382249f47312c65385a89f43329c5a4852a9f3f329c5a48926994b32941e54f9d994e2d240cf4f9b998a2e0c1a84af399322bcc47c4f9998c232844294d3d994234f27cbcc61194224da695cca118c234aa7cacca118c20a527c9cca118c214da685cb471936342a657cb4f195e2d643b44cb5996a290c4d14f9180c612fc461867f1d6d317e61087c10e32317a644cca9169632225f3c9cd1186253c5f34dfd9546)) (q (ReplayFast.packedGroup 6 0x2fac87790411afa426486e8cb319762b945718d7b1bd230542df83c703fe368c87c8d7b17d641046be8de90b7e07fc60a83c721ba32ec87b50f99d8e378c64b87ad1ac6379287bcb23164e3afc6d18cb3169a2d3c5a582610226379487accd721e73a7412e90f19c0a325c73550ef97d643bc5868c15078e368c58e8b1f160e426486e8cb319763afc6098c970f5a37946b182f71a0205e47fc8e2120123702877c1ff0b7e37a46be8f8d1e2142267c68f1117d53fe65b590b91789437686e8ff9211243b487589e71e2543b65b6901d1d8229cc5f590991522427c38790d51afa3e347885089a11243ac5f589e717b142ee5278a4d15ca2b7c10682ef1d6d43865f08d7b1b8143ae71a8da49ff33fe46be90eb21c12a366e58a37210943962c88659044543860ff85bf1bd143ae8448beb21d62db480e8ec121ba29cc7fc8d7d21aa1c3c65d8ae516d62b7c7108d7b182a38d482f83c71b46438484c8c9721ca291c524909f14fe2a3454a8d8d178a31fc5e88eb70b2242ec6f250e5a1124392875d0eb14963ffc4f38bd8a1d73afc609908917d637045898e351b4a425285dc561217543a671a8da51af630541e38b4d15ca2b8c5a58ec71f12378c8438e6aa1cf2fac3eb9094a1cb38d46d289e717b22faa871ca2d15ca2b7c52682011d6d438671a8da513ce3c4a86fc507071221fc80250bb969a2d2c8578e6ea1af1be472150d5a03a3b045b58bcd1fe2376c6f48e210b7e07fc75f8c131b822e8c5d48be49ff32fac7c68f10a13f28d45248a4715ca2b7c5ed8a1f213d437671a8da521122fac8688d7d21ba3fe45f08d7b211243446be8de90b7e07fc75f8c131b8238d46d28beb21aa3fe45f08d7b16d6376c8448b6d21ae337c71c8be319b643446be8de90b7e07fc75f8c131b8242a46538c15078e368c5e68939134a32ec5c98dcf1bf61564071887b1bca34fc6cb84c915b2322c7d38fab152642ec61d8bc514fe416a86ed05f026a425286dcaad1ac9373e57d8ebf182630541e38da319762b945a88ae31696189c6c8889d091e0e647b28b191b9e339c5908b27099230446f283371f0d435e7fc908921b2435c6be90d0a1af38d46d28beb20be04d484a50d996d6376c6bd8be11976436453b8a7f15262a2c5e28671171a38d46d28bcd17d62db48688d7d1b1a37a42df81ff1d7e304c6e090d720de435286ccb6b1bb638d46d28beb21b2436c71a8da513ce2f344d28beb0aba3ea461690ab17b1436e84784a5212943666bd8be117d637046098ebf03fe16fc6f48d7d1f1a3c4286bcc3d189e365c64181e320b5435684790d3894a4252868cbeb1f1a3c42867c427219b315c77950cba03a3b045498df115f642e2761cab31de543266168edc9ff3388433183c71b463fe40ff8ebf182643245898ec31b8143268448e351b4a42545f550c797522e8c85fd0bf1c713fe62df8ff917d542fe85f8cdea01b2fac8618ce4a18b4314589900d1b8143165f58ce51bd235f4861cdeb148a4102860cdb71afe42fe55a8cdaa12b279c5ec8f11213b29147c450ab947a260476e50b7950a22247d34b058aba0cf485eccdb19a9424e5568dd69ff33fe47885089961a2c1c58f8b1d2112424c20f90bd1afa417c5828d7d1c6a2c3460a83c716d62f846ed8de90b7e07fc75f8c131b82423c8528a8b1b1a42dc54980b321552c167108b05182a0f1c6d18ebf182640246e04b0583fe16fc6f45093961a30541e38da3160e40248448b1d163e2c348498b051c4237046098ebf03fe16fc84e5093a1122c7c5838cbb16a22d2c68c81170ae233cc6c890931c42423c71a8da513ce2c3460a83c71b462c1c65d8beb1e223c4c7c68f891afa37a42df81ff1d7e39c484a50ab99ee2f1285bcebf1b4632ec5b68b511696381470b8d911bf6156443d8de5216e365a852cb0d17c237a42df81ff1d7e304c6e0908f214a38d46d28b0717d63c448558f88a17b2fac7c68f10a17736a45b58881071a41d45e250b9969e2d2c5c687d2a16f2d345a5867d110239ba85ac14f1ad242b43f28fa8a1672ab437c8d6499eb33d473550b18cb2164475b50af9c1a3e52852d01d1d823fc485250ad8a02157419e8dfea15742a47108939134a3e9c23c8a6b1a7e196c6f050a99c42157419e8de0a14f279c71a8da4a14b2c345b58bcd1bb637a471085bf1b82353e6a781fea14735f47c6508b960e2fac6728deb1bd235f284ecbeb1bd235f47c68f10a13f289475b4b05961a30541e38da3160e32ec5f58b6b1bb638d45e68da50e1e279c58281ff1d7e3c447898f8d1f1242646be905f213e293c526909915ca2b7c84b909d1bc9427e2d590a1213e3792850c8cb214202cc702908aa1432a445868c15078e2d3c5a587d3172628dc6a98bdb0936335c4578ea2a13f293c5268ae515be427632c85911d6d426e5a78b4b171a1fb43e9509995ca342456f8eb59c7a284c50b8a191d69425e465908c960b16fc58250959bf615646f25093961a2fac6e08c131d7e07fc2df8f11166f3e346f48d7c960b2fac6f48d7d1f1a3c42844cb1b163e1d7405b908917c22c345f58f111f1a35f46f485bf03fe3afc6098dc1211e2fac7888f8d1afa37a42df81ff1d7e304c71a8da5160e3e244f38f1316d6376c5868c15078e368c65d8b6d16a22d2c5828dfb1b2222747388de5066e18cc7c38b371b2d) (ReplayFast.packedGroup 6 0x35f279cce211af630541e38b6b1bb62f3449c90dd169a2d3c6538f39160e2c9c59190a1211e42a4815898117aa38048648cb30a2e426485185bf03fe3afc66b8e9d02ee3d04744502ba142423c79c8b0721d6279c6dc909911fa38845b58ddb179a26948548a9116da38e47d3893921ba368456c8cdb20562f8a850cf391c422dac6ed8bcd134a2db471c90eb13ce428487d8f8d1afa37a42df81ff1e2643b484c8a911b9e365c7108d7b182a0f1c6d190f6a1433ce458390eb13ce2f645f550f7a1ee09846a04f399e72423c8548b6b1c42376c5e689a51c6a437487590a111fa426475d8f8d1f1242dc6e550a1a11e42a45b58e211bb62f3449c8b6d1c7243ac5ea8da12142426475d8f890c46336c32d8be2a14342a45b58e211bb62f344d28b6d1c722a447d38ad919b640ac5f14f39994e38846bd8ae515c63ce458f8b1d211235f46f485bf03fe42848538b1d163e38845b58ddb179a26945b68e391522373c7fc8d96a14f429c84c50a19c4235f46f485bf03fe35ec60a83c71b4642846a78de516d6376c5e6870f21d6279c78990e2a14338846be8de90b7e07fc6bd8c15078e368c87589e721422dac7108ddb179a1c3c87589e71e26438a850cde51e2638846be8de90b7e07fc75f8b6b1bb62f3438790eb17d6426484b85ab21423fea79ccf3903e23a1a7fcccb31af630541e38da302f209846f284ad21e23fe26a7cb6b1c42376c5e689a516da38e487589e7095a365c6e78a911e2642626e7cc471b9a3ea466d802317c5429e87589e71e2543665268a4f21c9438e8758beb21322a4451b8bdb0cb23c448718f88a1bb437486c90a714b243ac5f590d11afa417c09a9094a1bb429c52590dd1b9e353c6088d7d1b3e35f45228a4721d62b946848f891d7638f487c81ff0b7e37a2608cbeb1f1a3c426cfcb131d7b37046f490fd982643f42df50f99d7e304c87088fd182d353e6e790d9214e296452590eb180e2fac84a8b130fae37046a78e18a1fb3afc0ff4dcfa14e296452390dd196632ec87589e716da2b945b58b51169634247108d7b1bb630545e683c71b46373c7108d7b21b2429c52c8a4521ba43ac87e8d7d1bd2417c2df87d703fe3e2487c8ebca1fb43648538a59148e301c5728d091f1a403475d87d71c7a386487e81fe9b9f423c47780ad1b9e35f46f485bf03fe3afc6f28c131b3e2c84593908d113a02446088f870d5624046cb8dfb1e26323c71e8e7d146a308476e4d9f9af632cc5728ae3211a3b1a6e7d0dd214e291c5728d091f1a3aec47e8e3c9d7b3aec84c50d9a1b207fc2df8ebd214e43746e78d9f182e061c5b6901d1d8229cc8688d7d21aa26948558c2d1f522a146e550d9a14e292c86c90dd1b9e367c60b81870cc60f1c87a8b6d203a3b045398cb319763afc6098dc116a62e8c5d490c717ca26948558b51169630b460e8fa9219637ea6cfd0d921c2304c6cf90d09b9f43d48538a5921a5436687a90a714b22db45b58e211af6376c86c8bcd19be43446be8de90b7e07fc869908f21563afc60a83c714b230746e78dfaa1a743ac8698beaa1eb429c52590f51cd643748808df51b8229640ff85bf2146440c8298a471a122b9471e8cb31976044c60190f3201a37a46be50f3969a2d3c5a58b27164643ca881c7ad21b9428e75d8de92145440633183c716da40747608a73148a291c5258cbb21d62b946848ebf182637045898b5316aa2e8c5d48f8917ca3aec71e87ad2202305c0c380ad2191440651a8cb316a2076476e8c1d1d46379c6c94e6ba1ea429c52c8a47149643746598cbb169a2b945a78d0921c2304c75f81ff0b7e37a46be8f8d201a3aec5938b231c7a1eb48298e6b0fbe33f474e8113180539ae5a68b4b192e39aa864c9a5152228d48648fa8a1eb43d48538a4521d6279c87d8f8921fa3c4c84c50f583fe16fc6f48d7d1f1a43ea87ece211af630541e390dd197643da87fccbd0aa23b7460e8dfaa1e32d345a590f0a1f73c445f550a7a14e2fac87589e717b1358e6808704a14f429c7108b07161a358c60a83c71b4640226b1cdc118263afc0ff85bf1ac637a46be50cba19636b46c850a797d6429c5838b0d21ba2fac87d841f21fe07fc2df8de91afa3e3478850a7a14e43f405b905f1afa3e3478850ff97c238d475f8c131b82423c6b1818716d6376c5e689a521d62fac7888f89216e372a6b1cbeb1f1a3c42853d0a71e2543f686e90fb213243f46038d6321fe358c71090fd19763afc60990c51bb243d447e8c16a1ff07fc70c90eb2132437447e90e7182d43d675f8c130cc60f1c6d18cb30fae402c6e08b5316aa3a8c2d5908d04c2414a6b1cbeb21fa41046be8be11af637a482f85bf03fe3afc6098dc121f223f484750f9982a0f1c6d18cb319762b9457187d71d8e42341308de4a1fb43f45f590f917c22c3475f8c131b822fac47e908f0eba417c6be8f8d1e2143e60ff85bf1bd235f47c68f10a1fb301c87e8e21161a2fac75f8c131b82362c3ae88fd182d43f60ff8e190eba23f460b50f1a1e202ca877ce051ccd43ee87d8beb21de410487e90f91c42198c1e38da321de329c86e8cb31976358c87c8cbb21ba43d484c4d63992e1eb46f28d6308663d0474350fd83fe16fc6f48d7ca1f743ac4f38f12a1eb2c8c5938ebf1c42198c1e38da319662d345a78b4b04c2044c87a8de4a1f3))) (q (q (ReplayFast.packedGroup 6 0x37ec4708d91091e04746798b190e0a39e424f8baf1926374a6a7cd4f1c6a43b46e58f8c9a9f353c8478e7d14b22dac7108ddb179a35ec60a83c716da38e458e8beb147a33c45a390f91c62337c55a8cdb093e358c87f8ebf03fe16fc6f48d7d1f1a3c426b1cafb0fda33dc6b18ea099e32dac7108ddb179a39f48438d7b182a0f1c5f58cf11cfa423c7108d7b182a0f1c6d18b6b1bb62f3438790eb13ce0ee48768f8d1afa37a42df81ff1bca3c4c6e74cf19bf63afc0ff85bf1bd235f47c68f109b9f4264130909ea1db3c445f54d4f97d638848478e7d0fda379c75f81ff0b7e37a46be8f8d1e21379e5b58ddb179a421c51e8d7b182a0f1c58e8b51169643fc6fd8e751bce3642864c8c51716322c6e95087947a421a84fd099150e427c84c4e7d9cfa432457c8b07211e38845b58b1d169e2d2c56f8d4f1bd216fc0ff90ed2192423c58e8fb2a1db2f14182879321da373c82f8b4319e239fc75082731a0a354c82e88af1f3e002c6c78f6715e63a5a876d08f0f260c145568e211bd216fc0ff8ebf15f235ec60a83c716da2dac6ed8e39179a2d3c5a58cff1cea31d462e85ab1c8237ec7b28cdf0fa6315c2138b351de643b482b905e9cfb2fac87589e717b143e65c68afb0eee2d1c7108d7b16da2b945b58ae3169e2d2c56f8ec71d92363c7b28d431ece3a5c6828eab15e61dac5d74c119cfe09ca6f0caad16d638846ed8bcd10aa2d9c5b08a89178e35b44518c511f8a375c72a883f07823bcc6f04dcf955a38846bd8c15078e368c5b58ddb179a26945b68e3920ae2a4c6e78d97095a3794700c73d1c013fee6298aad084e438e3578ef2a1ef24a47174fb3968e2be46428793171a3ecc87b8cf69a9f2fac6be8f8d1e213fe66758bc0a14f2ed473b50f798e23d1c13950ed99e239d2744cc5d01f233fa864d0eb13ce2fac8648bd89cff2e6473f8c6b17813a7684b85ab1ce9391e2f386af1c8d38065b58e211bb62f3442a8b6716c2375c86ec123212143a668a8f94a1ab359c73a50c9960e38848478b6b1bb62f343878e3521d62fac86490d521d22f140bc8f11151a3e2286ad0eb13ce3c4c84c50e9960e321471a8b1d21d6279c5f58afd0f262e347d9909b18e209cc7898f111e8e3e245a090bb1b19305e3e68cd6a1a712548484fb395fa1e4c84d8f651f6543265f58f8d1e21434663f8bc0a0572fac7c68f10a1e3141c1c48e46963b2c748788a59205643446be90c91b162db480e8ec114e6434c87e8c1721d243544d28e35215630b47d48a851b9543a65258de90b7e07fc75f8c131b822e8c87450f1a1e238845b58ddb179a24e45b68e39163a296481590dd21a235f4864905f2152260470089a5215630dc6168fa91f5629dc56c906f1c8d43268758beb026a4252878cb1d14b240ac869908e963b2fac58e90eb13ce2f62738c507071242f2857c443168631fc33e90aea1d32ea45824c27a18e3af2852ce051af129ae7c68f10963b2c745358beb1f1a3c42535cbeb21d62c1c6be8ded1f123c42862c1451e9218fc6d08bd50c46196c6da4b1da1d6279c5f58bd92056107c84780b7160e2c7471090dd21d62fac862905f215229ac7c48f10a18b2fac6be8f8d1e2129ae4018b6b1bb62f3449c8e01134a2db471c904314d6336c7d5855517c630bc8374b1da05643ac4f38beb163a02dc5ec4b1da1d6279c5f58bd916d638846ed8bcd127235ec60a83c7205643745b68b1f16362c7420f908f218a37a482f85bf214a42a40ff8a9317aa3afc5e2865b095633dc66f8dfb184e02ca862cbeb1afa3e34788502ba056431452590e9162637046098ebf03fe16fc6f48d7d1f1a3c445f55087983a1d8476e502ba18a2fac8758a59212943168628beb160e43ac4f38bd8a1b312ac70450c5a1d243ac4f38beb218a2f648758beb1bda3e2478850c59afa42226f6cb0d1bd9309e70b8c269a932a6c54c8d489b17301c5f58dd91c32362c0ff8ebf1826370458690c4a1fb438487e8de89e7343ac4f38ebb1b723e345868b071afa3e246f6ca511d79428666b84811bc943a687490a114b243ac5f58ded213223f48478f390fae425279ccf3917d6417c6be8f8d1e2137b687589e71e2543a685090e916d638846ed8bcd0e1e38d487589e717d63c4c788909f1f1a2a1c6e550e9a1d6279c78990989f0f053485750a1a1d6279c5f590a1160e2f62850d0a1211e437487589e717d63e1c850908f21d223f487589e71e264262874d0eb13ce3c4c58e8b1f2142423c86e90eb17d643a46f68e211afa37a42df81ff1d7e304c84c8d7b182a0f1c6d18b6b1bb62f3449c8b6d1c7243646f2902b1c4235ec60a83c72132368c6f2908716d6376c5e6893916da2d445a78b4b1ce243c444e90b90fa6364c5e28b930956337c1c48bd49bdb3e2478850e997d63e347884f879a3a36e484c88fd21d63e248068e211afa37a42df81ff1d7e35ec60a83c71b4643646f28f87192e43a2857c561215e37b2706ce0d1af13e1e6098b6b1c42376c5e6893916da38e46bd8c15205740ac311845d19b63e1c5f1868b0cb6365c4ed8bd4a0572dac7108ddb179a24e46bd8c15078e2db471c8d491b42196c2558be31bf6336c2cb89051b2d439e2598b2ea1433ce485090e71e722fac3ae905f1afa3e3478850e79e7243ac8068d7d21ce417a850cbeb160e1f5c8208b27a0be) (ReplayFast.packedGroup 6 0x35f46f48dab0b7d41066729041149629146f48dc11afa2c4c6f5511b9f4a3d4c7e45041a08237045288de91afa3fca820cb0d1b0e410288bd11920c62c445879116a2332c2c5849117a0622fe27f9cff319c930de61b8dd4a22331fc888511593be34ac6a58eb89c8b14047224b1d8f26107c58e5111a2223fd2889cf9922230b947c94b1d97f6366c58e8a00a0930ee4824510f801636fa886ccd5004635fa885c4a708463ada884c4c917f5441e6b08c0398063c3a5a7ca451ac22d3a766cb9517363b32682cb8d1a09407e80f8e6aa20b348473550f399ca300e80f8f8a969f34847254e7f970e2e047834ffb939a3ada85dc1811bbd440e61f8feaa1cb39dc1748e78a203060466d502b971a2cba735cf8b17d1426e7d190198dd63e92818d0311a492cae6b08b2b15c2339468d8d6f1f152b868188ae0a02334848084fff9ffe279c5288a4b203143ae8758beb213639ac8758beb212a2fac6f68d7d1f1a3c4284dcf891e2139ae57190eb17d639ac84d90eb17d640ac7358e2116d644045e28d7b182a0f1c6d18ddb1c6a2b8c8758beb08ca43948818de920be16fc0ff8ebf1bca42544658b6d179a2b8c64e90eb13ce2fac57e87931e263c4474e90bb1f1a0ee42568d8d1bf6365c59e8ffb1cfe337c1398b4ea2072fac6be8f8d1e2140ae7c48f10a137423c3cc8f891e2144068758beb220243ac5f5909b212944068808ae308ca2c9c81551019f123c4284dcb4515c6327484d4e6ba1d6279c7899098a197340c4fb8bc0a1eb28a45fa4c218f8e28d65588fc4a1cb293c52690e495e7130c7504f679ede3f8e5378fe29aeb2ac4813501da03a2d9c5b0864b1ae93e7e6888acf1a652d3e5a78b4b07d22e4c3e9509d9902365a79ccebb1e7242747c68a4b1b3e35f284fcb45178134160a68561165d394628383c11c853efe22f8fbe975f292c6cf4e4d9c9a2cba857ca551b3d426e57e87931cfe09cc84d509da1d63aec84e8f38a19b2f348668cde99cf0bac5974c1196a62d547504cf19a2a2cba6f3ca3d150a3ea47d38c2f185a043c6718edf1b6a40265598efa9d7b2f7c719ce33165d43ee5298d9e95c72b8c87d8d7d1d7a292c6cf900921d642545f550fb9f1a43ea75ed00921d6279c5ec8beaa05317ec51e8c2f185a40a47704f4b9bfe2a4c6258f491e96414c7d38e431856226c7a64bf196262fc475e4c2799ba309a61bcced1f3137fe28081e1104237fa837cab320dd414e2808a931f5237340f08dfea11307844108db4a11737b46f5500995c62c1c5868663078e368c8048dc118263afc0ff85bf211637b46be9088980f198c1e38da3180e379480790529a9f2acc70750039c720cf42ae9002a1532a2c6228dcc963b31ac7e54ae395c638d46e58b1c9aa7002c7b28b43160e2bec6638d52a1f33eec6498dfa963b2fac7c68f10a143368c8508ebe95c72b8c5b58e211bb62f340a78d7b182a0f1c5b68b1d1b5243fc5e290f92152353c5238a492156421c6168c1b044630dc65984031bce30446784de79b2e43b466f8b8b1bce2bec6738dfb1d7e384c0ff90af0b7e37a47288bae9bcf38846bd8c15078e368c5b58ddb179a053c6038da91c32417c5d781ff198637942b08de6986f353c5718b6b1c42376c5e690ab185a30dc4c090ff178a43e41b3893916da38e458e8d0515c62dac71090a921fe2f1487c8b47163a33c46408bc10016363c84f4d059b2e43b45f18cdb120a34fc5688e6519862eba673cc9319ce189c7b28fb89b9f165c7334d63971638c66458fce99e32fac82f8d7d1f1a3c42728ccc31bcf371c5418c009a9f353c6f34c11968e32045e0800b1b1e427e64b8bde9a9f38845b58ae321fe2f1487c8b4716da376c5e68b1d15f2353c84f8cb318222be45838b4719022f040058f651ca130466cb90ed19be0fa46088cf6a13f353c87c8af91c422dac57190ff178a2d1c6ed8bcd163a2db484f8d4f21f22be45838e2116d62b8c87f8bc5168e2c746408bc100163d946a9509f9b2e43b466f8b8b213e32f46788e7f1f761b546368bc0a13f2b8c5b68b6b1c42376c71c8bcd21da2f8c66d8905160e24e48758beb1a7e188c7c48f109aa719c4728ccf71ca2354a678ccbd0cb63f2c66f8c7517163f3a6a7d0a920be35f47c68d4e975f19c45c68b47165e0bac67c8c9717bd353e7888beaa1532b8c5b68b6b1c42376c71c8bcd150a42a46a78baf021e30bc66d8be30cb63b0a87cd0eb13ce43e47898ae316d638846ed8bcd0e1e33c484f50f9a1d6279c5f58bd9160e2b8c7108b6b1bb62f3438790eb17d643e451b88fd210a3e2478850f9a1d642644f38f1299e323f484c4baf95c62dac7108ddb179a269454290a91f5143fe5b58e211bb62f3442a8b6d1c722d9c5b085e121e22a245568e431bae0f045e38cdb1ada2f8c552865b1de5379e87589e717b22faa73ec7cd17b5354e1f48d529a9f2b8c5b58e211bb62f344d290a91f4d43b632d8ab313b6313c7794ae395c638d48768dcb1f19438e62790e295c72b8c7108b6b1a9e2f1473e908f1af630541e38b6d1bb62f345f590871c8e365c37a8dfb1d7e07fc2df8de91afa29aa723cb6d16d638846ed8e391c8e3782571cbeb15c63afc0ff85bf1bd235f47c68f1095c72dac7108ddb179a39f48438a3d14b2423c6bd8c15078e2c745b68ae516a22b8c5a58de721fe)) (q (ReplayFast.packedGroup 6 0x36ac2df8de91afa40d26d6cba3175239c48cc885519c2435c7274c6f9bba38d46bd91711b923e145d590c71be22aa48ce91a123322c5c58a85eb18de35ec8b88dc91f0a13248ce85eb1b5a16ac5aa8b53196e37748ce8d7b22e237247c285eb0b8a132416c8e690866352c8d289cd1756431c6f88dad0b5646c437291a10b9a3e0c6b98d7b22e237247c28aa923322154670848318e20a5c6d18db31b7a31640e48c1f120212ac7044c719b5616fc6f48dc7151e12542f08dd698df3c0c5fc86e72062466c6be8de90b7e36ac6d98c5913fa3f1424a8e7b9b1a2cfc641867d1f2946966418e28a36337745d58d7b14e617345d48ba316aa2d4c73891b09b5b2c5c58a8de318b636462e282d91cd146766ee8ba917462eac6bd917114e643048638df12342466458b8b15233a37745d48ba3175635ec8b88a732182431c6f88bd7139a46641b9902ca33b2fe4818919b1afa37a42df8dab1b662f5c4fe902ca353179c1e08e54a3633a8c7c151a799aa179c66d51a19bba2eac53990c723322ea45d191a1234e27348d890c1235246c48d38afb234246745ac8b5716a619c45c68d71195236446d687d2a35337c41b9902c9ae337745d48ba3175629cc8608c51233235c46618a349ae337745c68671168e2ea45d18bab1af645c453990c118a22bec6e48f85233235c467091a9168e31446bd91711b923e148cc8ce105d6352c8d28a351a460b6c2df8de91b8e205c1228d3ca35334c45bd8a350f8e0b6c69185bf1bd2371c7278c61048a34f43738d0300263edc5738f07193a2d248cf8e18a363469c4e6919d2362320c8d451b1a36233cc5ab8c8f16a639ec6378c711b22469c4e68d7b22e237247c2919d23522bec59f881712123e4c6818681229146c66bd9171191e37247c2853516e546be6708cc3092a048c69185bf1bd246b66e38b3f1a5546ae6ee8e35175629cc52e8ba917462c4c58690351afa37a42df8d230246386c6e54ae79d2e2b9c5fd4b7397fe2dcc72f4fdb9c6a466442a8b13161a13f47ed8d8d206946a68d485bf1a46108c71a8b13161a363481a51a999c237a47f58dc6a34f369458b8b1516262c345fc9095206146968cc8c510f8e28d28d1c1a3146946866bd8bd722e13fae5898b0d0846348c7f5519fa33226945d48ba3150a44d267acb5916a62bec3e9519d89922d5c5a98b17162a46742e282a519e9467662d889d054a36428cdcce516262c3486151999bba2eac5d48ba317ca29ca816caa918a240b28cbcddd1756431c5d48ba3198617ac3a490c11be231445548fc499eb45c46e48d7b19ea0b647c250d7911e435a67acb5716a633d46c8519599022f0250ccb8b1d55381e7ac8e171c0e3642570ce3715c1403e672918f1ade3e2a851d0a3213140467088ddb0b993b067c18b65178d407e5a78d61203d37761db8ddd16c6334c76091711f0a37226eeccd31d8245c46ee8dc89a5b279c6d2ce351b49334e6698c131d7e34b48079010942f285c50989cd14323e428c9ca1d1a4e45627c7cf8f016546467b980c69c1b0b6426f9111030638327b7cc6317223dba7feca49149e3ff47f9518f9a3636ac70c4e6f9cde235c734518d9f06462c2e68bc7092a2d8c5e2518b9c3e3e0c8c4cb5b178d2bce67c8af2a1cb127c87250c9979a37fc85d8e75219237c2867cab3219d461e5598ac11fa542ee280910d1afe2e7485d518595f232148848a011f96012c78351839afe314c66a910d084e40228c0cc57201145fe57d84a5060a3a5a8bec4c915f644245918dd4963b2be459f8b1ca0c330fc830517b93663c1a8bccc471b9a3ea40118db4a2ef08147035019987e40628bacc7f22e7346c5f74d219a423c3a820c4272041300e7a382eaa2e345c46018ebf2082304a601cc03161e2c448b88bc320623584879517198062c4c33183c71b4636ac6bb8ebf182637042df8de91afa292c52d9014a2df2e4c6438afb18c22cfc6ac8dd4a2db1fb4597516b990e2e4c6ac4d219a423e2a8b4cab11dc9459e470916582ce3c1a8b1ca85220545864d38d82a26b43046238fa91b9a44d28afc9df12123c2a8aeca83188a22247d1515b9a6e35ba86bcaad1512435a73eca87022639f28acd031178544ae57c8c85225645328abd03117f1455677891538cb640228a8cd03002645328a7caad0bc2390a6acca011cfe35628a6cafb17f5444e0bd8c7b2225452e6f18e68a2933edc7654bfd82422ff2601cc0314a2198c1e38da31b5616fc6f48d7d1bd63c3a601cc030cc60f1c6d18dab1d7e304c6e08b0d0b7e37a46be9034a28f0cf42ae8db4a28b23f45ed51439c0638a469580271ee129f60a282ff1faa29f26adcd1b1ab5448637391211da945065438889227f11947d14c039ac2300a76ac6e71a06380c73f8ecd1da944f66b090f29f6f29bc7db513b8226126c5ed51398b922fea89bce45134a336c82b8ccea26b008c85e513388ca4212898cc7f1a5544ae5008d5918e23f2a70dca8917ca215473884fd1bae34cc5558aa90782386a620cc41225544be2c68b2ea25b117c718512b9226360a894c2490566413a893c46507da413a892c7990e4a3c82891c6f5191139367268fa0a2432e4c7834feb8b7e361c81a5019872640647f5511f9c0e39ea820c663078e368c88e8dc1162a2c5c5e19031208236ac2df5031a0622864692511d9fde) (q (ReplayFast.packedGroup 6 0x348c1138bab22e2431c7398df114e62ea45d18b5516a605e44658ea3095a43046378ddd175629cc5d48ba316aa2d4c72491a7218212b47408ea2945b37746d28bab218e39cc6f8903b23321c3c5898b0d066228dc32c8bdb139a42545168a251f21469e5d48ba3234d39ce6ee903b1fb635f46928bab14e646644d28ba9174639cc6928b4118fe2eb44598cab1a0a348a739d05f226a320c5d682271ce62d545a9899f095a3a8a739ccab1a4545b65c6916c995735ec8b88d2523362d0458b8b150cb2273464b8f0319552eb66bd91711a4a466c5a08b17162a340c6958f5e99571b9c7ca503b9b4a3f6c6be8d25162e2c545898b0d193a40ec64e8b5516a632ac5d68b8d1ce635ec8b88d2523362d046a18b2e9ce716ac7504bad9bba32ac6bd8bab22e229cc863919917522e8c5aa8b531be2325c32c8a231a462eb473984ad17ae430281dc9cd17863c0c81886d52076417c59e90d09c93466442a8aad1bad2eb66ee8bab1af645c4539919917522e8c5d684ad21822f5e8168bd6975b2c5458b85ab18b6378c3828d25175a2eac7248e2d1e1532ae46586591a453f6e5898b0d2069349671a8d251b1a2c4c5869034a1c72aac8714f6198a20b6c1b98fc49a4b3e3c6d28b13161a42546924c41950631028a5d14b0dc93a066ee8d7b175645c4539919910aa17345d48ba319663a048b88dc91af62d6c7c24e819ada2aa46eb8e7111963e0a849d19910aa1a8c8494cf58f7217ac6b94d25962e2c5450b8d2515c20bbc5e14e7b9d6a2f0a8cdcdc904d23e128cbc777165d3e3e7c78d7d16262c3481a4c6f91462f5a6fac195178146ae0918bd69f1f35ec8b88bd71bba35ec6f485bf1b563e3c8d58db3175645c48638df51be231bc65d8a731b92466414b85cd17522e8c5548c591f0a2d5c69189fd205a3f148cb90c1092a12b47c1919b225227328cdce35162e2c547818bf90dce40c473d919a96af316455488491ae3048c7e24f8f9bba2eac6bd9171218e37d46f88de90b7e36ac539919910aa17345d48ba319661a7c18284c917963e0c6918e7117ae048c699805b2346336c62a8cd4a35737745d58d7b22e2431c6fa8df11bd216fc6378a73233217345d48ba3162e2c548d58f8f1bba46ac5d58d7b22e2431c6fa8df118de32ec539919906ce21542e68ba917462c5c58a8e711ae237745d58d7b22e2431c6fa8df117462ea45398e71235637a42df8dab1b4631bc65d8b5716a6165c4748c8f1a4636f427e8cf51c2e3a046358bd71bba2c5458b8f5f1a062e8c5d48bab14e639c45d68aa315523d847ed8b3f121234aa67ad19910aa03746bd85cd16b22d54059825d19ea2e446b681a3024634cc5fa8cc5195608dc6588bca9ae343046b88f5f016633d45c885e121da35b466a88a31f3e336a7c7cf830dea0ee48608d231f1e09cc7a289cd23422f5a7c7d1991af6173467a8b911ada068c81651a78d5e469a8d0c6d9205935c66ee8bab218e37d46f89199139a35c41b9902c9ae335ec5eb9170a35737745d58d7b22e2431c6fa8df118de29cc8cc85cd17522e8c654807502b235b481690c10dea46ac7c14df59b4a2c5458b8df517f240c45898b0d212937d63388e3522e235ec2e68df51f0627345a38de90b7e36ac6378cbb1b92466414b8b13161a2bec5c68d7123423e3c6b68f85225236cc2cb8d23084640d46c68c61048a320c69588171b36380c68181171f6e3a6c5a48ecaa2530dcc60f84ab18b238227c7cddd1c6a45c46e48d7b1bd216fc6d585cd1bea3e0c6b891a1171a2bec4e68b4718de32ec5d58a73233224e414b8ba917462c4c5868c63191a3e3c30e80751a4636cc2018c1f0956108c64b90f719aa336c5658c9d17be41347fb8d8d169244a482f4f8f9f1e33d26b8cddd139a2eac6bd917114e637248cc829717522e8c86090d91b6635c45ad8f849ae337745d48ba3175635ec8b88a7321822e344e68dc9233217346b68c5106e628d47c28d7119860a942e282d919ea351c6bc51a19af646826facdf5171a2bec4e68b471af631bc8b88dc9233226948cf84ad0dea2bcc64e819520be2a148818c0d18fa30445c68b471dfe142c5978c9721d23faa608c58d23422cba8cfcddd15f62d1c5d58a73233e2b9c6c785ab182137d671a8b13161a372c81a51a1881e3e12579cb5516a62bcc573519f993a06548cf905e98df31bc3388ddd18de46845d58d7b22e229cc6e491991bea2ea45d18bd71f0a2ac46d68cc30e92103c64490c09b5b45c46bd8dc91f0a2f5c6378b47171a36b46c88b2e9b5b46845518c6f171a3bfc2c68b47171a2cba644cc511f8a468c638c9fd18e13bfe77f8d01191233d26c8cb17162a0bac4598f451c0a3642638cdb31bc9436660f800f18a621ec86c4c6f9af645c46378bd69fd738d45898b0d1fd6363481a4df78b8a37da637cddd175635ec8b890c71be2468453985cd1bea31bc6388cb3060a1a7c7c18dad1bba2e8c5d48bab14e639c48cc88551bea3afc0918d332346316462a8e2319aa016c66d4dad9bca348c5e585bf1bd236b2638cb13161a31c46ee8bab218e37c455491a1233236cc8138ddd18de2bec8ce8bab22e2431c6f8919910aa338458b8b15092a048c69185bf1bd235f46e3919b167e320c50b8d2517f246bc1228e031a0616ac00991b11baa0b2472790d71795409e4fe902698e3) (ReplayFast.packedGroup 6 0x1f7c2d586a50dca39dc6b98587093e3cf46d88c8b18fa397a845cd9d211d3ffe7ff8e3521053ffe6038ae51a122b7c1068f131d6930166038ae51a122b7c60290830bf238d2602cf131d69420e5f58f8d1e2140ce5b68b6b1c42376c71c90571c0143c610682ef1c2136768758b0715c62fac5ec8f130e4a4262603cb6d180e2dac7108ddb1c7236743388bc5060a423c87884c920661a7c7228855196630541e38da916ce2d845568dd7151e371c6f485bf03fe420c5e38d6c980f36746038bf1195a3012603c4c9180d36765f58d9d1ffe37046098ebf03fe16fc845506b97d63e347884d1d9f1234726cecbeb1b3a2dac710906b178a3ba471a8f8d1e213ba67108b6d16d6376c71c90571526391442a8b6716c231148698ee917c62aac6eb8bc703b235b462a8ef2a1a72d9c5b090d29dd32a4c72289a520ae3e9442a8cdb15ae3ba2835cd9d20d631147108e45134a2dac6ed8c9716da3d746c48b0d16d638846ed8b6d1b122ad466f8c8b1c812c368479003161a333c6e54f5da0d62d1c5b68b6b1c42376c71c8e451b3a325c5718c9d16ce2d846cb901115f62e345ef8a01002607346808f5d1b2a33dc5978cbd1a1a33bc65d90bf151631141b389a503023e945698d10a17f336c85f8be29b132a2c6228a6d16da2dac7108ddb1c7239146258cdb17c6362c6618d8915862b0451f4d8995c638845b68b6b1bb638e466d8be31c8a32745b38b6115f62f7c5008d0119ee32f45598ef318aa2f1c6b64a3f947e28ae5178a2b1dc928fe7108e4514da28fc0a78c0116ce2d841118a231f8a2f1c6b64d8b95c6327475ecb47171a3af2835cbeb1c6a3e347884d9d992e36a46ce906b1b3a325c5f58b6d16d6362c64b8d889b17362c6ec8e211bb637a48798d7d1c323e345898d7b03fe442c6be8da9203a393a885cd971d762d1c60a83c71b462b8c64e8ae515be2e345ef81cd1b2a2cbc1c6910b1bc941ae6e38d8920bd40765418e211c8a053c5b38b61189240446008bc71c2235b47b0cab11ec136265a48b4715c6327457d8b8d17be35640e68c6919f62f026cecbeb16da2dac6ce8da91b12325c60a83c71b462b8c64e8beb203a41ac57d8e9117f6073467d8c0517462dac7108ddb15c632745b68423094e38446e58bc11c8e42725d1cde503fe16fc6f48d7d1f1a3c42835d01d182a0f1c6d18beb15ca2b7c6ec8de91afa43cc7c68b131af6386475d910b03fe3a446f24d899b8e417c5a18b6b17e238846ed8da9192e2b8c64e8b6d1b8a2bec7238bfb1b2e073467d91949b3b37c45e28e21184e35f47c68f10980b3ce46038423094e30147088dc11afa304c75f81ff0b7e37a280ecbeb168637646f48d7d1f1a3c42748cc9715c632745a68b6716962d8457d910919de004c7028f5d1af212cc7485033982a0f1c6d18da916ce2d848198b6716c24074091909117e140ce6038de503fe16fc6f490d31b8d2c365718b0d17d542fe6278ab300463bca853c8b31a86369c2d590a71ae5416e6458b8b20b540465b38b6105b64242708cb131af6088a7c7cf8f1c2241945e38b63217e4042864cf8f202137768648ddca2433e3c8904ed59f1e3b526d2cda52065334e6ce8cd2a0cf3e3c70885cd20ca2a045c08ddb179a419c6c481a320d631547e28123171a2f126ddcf8f14a20acc6dd50959b4a42526c6cf8f0cc636ec83b8f829a5b3e3c6c44df19be237727f8cff11bb93c4e6968f1296333e3c58c4ec79f1e3b1a7c4cda51f1138d671a8d8c9da33e3c7684ed39f1e3b4a79ecf8f1e793c367c78f0c9d933e3c7644db99a5a36e2782cf8f1e092ea67c78e1097b334b45ec4dc59c6a37126e5ce351b9529ce5398ddc9b833e3c6e04eb39f1e3aca60acf8f18292eae7c784f29af72fac5238a4d1fe52c4e5f58a49149e3fca80ecb6b203a102c5e24b0d84920acc7f94e01955a3802845cbeb166e3c42774caad1ca928fe51f8a411dd12fc671a8beb19ca36a46e38d8d17e2422c8064d7593fa35d27c7cda51f1e2fac5868b1321293e3e7c785bf1bd235f45898b0d20693e3e6d28b13161a3e3c6bd909515c144566418c8d222935ee6ee8d7b1b562eac8b88a730b9a2ea45d18fdb20763e0c8cd90c71ce2424c8d58d231bba38d48b88d7b0b9a3e0c3518ba317522eac5398e711afa34948cc8855134a1c3c51b914f18de2cf46e5905f09c63e9c2f28bda98df37746bd91711b9217347c18ba317522eac5398e712126466442a914f1f0a331451b8c6f2182330c6928bad0d46368c49c870f14ba2d645aa8b17162a325c7ca86e706ca3c0c67e89cd05b2205c5088a1317a23cec2418dbd193236948b88d7b0b9a3e0c5898b0d0f323e245f64c9997b632645fe8bcb227621a402d8a571a7e196c77850c79bba2eac8638cab1be12eb68cc89a5187631fc82f84e31f5132ae6ee8d251682466c8b88d7b0b9a40ec7c18fdb1afa2eac5399199134a2ea45d18cab20be2c142718fa918762eb44598e72995734945a08c7f175a22cc6558d051a4528b65c68ea49ce732ac6828d22a33738d47ed8a871b9540ee6ee8fdb1afa34945d58d7b22e2431c81d8a7f152a2a446f8905f23362e343f68c7f165e2eb4459503b9bba38d46d2903b1fb62eac86391990e1e2c5c58a8b13161a39cc6f88a2d1ebe2734519817917b6287c5f68a8d1f1128b66ee8d7b145a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f163b08c1d1c1132be6e28dc721fe417a6e7c2a51b9d34b68b88b6516c62d6c6b68d2d19ba344a7f2c32d01963aa288fcd731cbe120c635911e9bfb20a430e8dfc9a3b292c5288d1c97cf2b8481882ef041a2f9a6abcbeb1bd235f48618a171c6e2b84177820d1aad431652890c499d3329c6638ce8a0832adc8204e0d902e2cf47064ff798c63fda810cab720412fde64d8cc717ed34e65448cc71a71308662881a31841406654290189ff738747fd511794aa445a7e6ca6f1f9929065208fe49faf29047eb4af7970a2bdc6574cb5953a32d27c2cdc9178a3e126edcdc91bb63e12571cbc50b99344e6ed85cc99ff330467f4e8999823a22873cb4521cd389659f8e249d7b19c475e4b1d860a2c726fbc4c91bed442657d91089ca32a247284df5968637d273eca371cf934165a08d04a0532acc814502595564092830ca8520c146062139180a1a32cf48685111967a44427f6cd131fd9400665390009feb2cf47fa4d139a26285a88cce37223142464c4856f1d5235146b94b078c96468a6dccebb160e36e276ec7251db9430e8618ce4a3132ea48c48d2c96bf45c45af8b652121301e8b88b5d16c64242832cba90b9a41945e38cdf16c6376a722d1710a02391466a85cd14e62d7c6b650eb8a023fc471350839c9639ac6f48dc69c9729146f48dc71c9537266e4917197d645c260acc971f2943fe6238181199d2f665ec8f109a273c445238a4d17b32f64583cb071f112fae5f58d13190e321463390ff182a2e3484190eb15f6301c59f8ae3193a2db45b38b6b15be2c9c6698c9717be3e1c6cd86dd1402004c0e68cf91e5e2fcc6808f5b1b2a360424f8d8b21723aac6d481e30aa22ecc756857f169a2d4439786cd1971344e87f8c15171a420c8758afb180e2cfc6308ae3193a2db45a68b6b16a22fac5838b2719a6344c7a38d591da609cc39786cd05d62fec74b849f217219f45948eab165e36a42a88bb303c632e665c8eac99a7334c7004beb982a43ac5718c9d17d64254535906b1afa3ecc66982b31f123c42535d0ff20be35f45355095a12a2faa87fd0ff182a301c8758b3f15c632746a990d0a1ff43fc6038c7f169230545c6908321d62bec59f8c6115c632748878b49182a2e348758afb180e2cfc6308d58a21f443c74b4c15982a35f47c68f1117d543de21390f6a10743ac3388c151afa29aa875d0eb1afa420a875d0eb1b3a334e5b38cd2a1d730545c68c07168243ac6308ae3193a2d9c3f68ae520be2d24868800b19f6350c7b68f67118a3aac1d78ea1177204bc7cd4ae595c62b946848adf21fa0fb47898eb4a1fb43ac5838bd917d5334e669908f21f9305660a8b6d16d62f146f88e21184d305660a83c71b463ce47108ded175e40348058d7d1b82304c75f81ff0b7e37a25d7cf391c4237b45f590831afa2ebc5ec4e019afa41aa7ecca6f1fb143761628c18a21f3d9c596910e9bdb3ce47108b0717d629ac6be8ded1f123c4287fd09517d529ae5358bea964f2fac5718f1117b23e341248b269c8f311c7d24f3996d6376c6038c6115c632745b68f39210635f46e590fd20be391c87f8b49167a43446cb800b0daa0d5c67d88c521ba301c5718c9d1e72420c6be905f167a372c87e90ff16da2dac6ed90d119f623146f485bf03fe3afc5cc8e471b2e2a2460a83c71b4623845c9804b1d4239d476988af095a335c6f2888f1c0143767b38afb075e059c8758e311d42127c5f94e019c022ab45b68b6b1bb638e47228855198e437469c8b6119b62b045f14b6196ce2d848d19090a1bb2d9c5b090dca1ff43fc8474f399e72415c5718beb19360fb48758b0717b1415e5b68b6b1bb638e482b8a93155a391442a90d7226e2db45b58ddb1c72415c5498c4b155a391442a89a50782336c5f18c35219a2db45b58ddb1c72415c72283c119b62f8c8678b67178e215486b8a93155a30541e38da315c632745b090fd1bd240cc6f090ff1ada16fc6cb908f154a07fc7798ebf1bca32f466b8dfb13aa12b44578d28a19b35f48354c359bae21d40ec8ef3185e30d47d2889b1dc944de721914f1caa076439e8cc3226e39144d28b6b1bb6301c60a83c71b462db45ce8be3219a3bcc6178c3d189e3e946cb8393190641ac6be90fd1bd2303484785bf022a07fc7308ebf1bca3dcc66b8dfb095a23145f0513799b644dc55a8c4719be41ac6cb8c8b1afa43f48478e411e26426279ccdcb20d52f864579080a2d330948b44c07980e2f847108f3921322fc48758ae515be08341778e111afa42bc87d8eb697c3301c8758be121c2301c84b8d9d211d438679c8bf121c2367c84c8c131afa3afc6bb820d1c21425e84b8c051ffe391460a83c716ce2d848788de90b7e07fc75f8e9d077237ec6ba8bc71ad93a766028c071d39425e71a90829d3b43ac5718c9d16da2dac4658e9d212e117c2d590e51da143c66038d7d1f1a3aec87890989b532b8c64e8b6d16d6130c73b8e75093e117c7694c05980a301c60a83c71b4636a46f281ff0b7e428c6f48d7d21e2371a7ffcc05180e30541e38da31b523ffc8698fff180e36a48088ebf03fe16fc8518de91afa371c1778e10a1a737940ff85bf214637a46be8dc705de3842808cbe1182637046618b6b1bb6301c5b690831c6a40448698d97178a422c8758ae3193a2db45a68b6b1696267c2568e67211a) (ReplayFast.packedGroup 6 0x16fc6f48a81010e3d445268a4514d2119485a83c11dfa33248bc8cc31caa2aa477650b5982e37c259ccb39198632e46f883c1155a395259ccbeb22e2053c5e68bf31b6a2afc5f28a391a2636041248f8307da291c64e8c8b1fe243241e38da31b5616fc6f48d7d1f1a2a047be8b11161e3c4482c8ae1206235bc6e38b3f17f234dc82a8d2b08f605ec3738e031a06389437280131672397c8a686431f9d3df652c9034a2f339843728e03235b35f47c68f111e1e2fb45708f8b235a446260bcbeb179a3fc451c90c9078e368c6d585bf1bd232e48294db597d6053c5e68ff1147243241e38da31b5616fc6f48d7d15022fcc6b487e51192377c6da8c1722f23df456290b5029e3fc44648db51efa2d445f59171182e35a43f2814f179a3fc44648db51efa2b148308a81147243241e38da31b5616fc6f48d7d1f1a344c5228889216e343c2328f831e223c3c5f68ae11f1644646b78dc71a6e09140bd8b1c96a317ec6c050b59be232e485a9171029e32e451c8bcd1a2602f45a88f82a16b42246c090b7193a11948294f7d982e2a140a78bcd1fe223246da8bf31ad21f947be90b51b02222477d8aab17d642d46c0814f179a3fc451c90c9078e368c6d585bf1bd235f48448a8122f232e46c58c9d08ca414a6c5d17117d6053c8bc8cb9179a2fcc6ef8d690fca3fc44648db5182e2a1485a8d8111123bec5408a3921920f1c6d18dab0b7e37a46fe8d7d1f1a344c0a58f1b22c642dc7d19147185a3e0c7888f0f1fda2fb48838f8b22323afc6b78dc71a6e2d0469581151c061b947308d73191e32ec2568bbf1b152aae6f88dff15563bda829cd7d1f1a3c447878bed15c23e2c88c8dc720aa3af26c5ce091bf529e66be8f8d14763fb285ad17122f2305c542814f179a3fc44648db517e6377c5408a391a2635a47be90b522e2053c5e68a3922f22fcc6ef8d1304923e0c53c8d8b1bfe37c46ed840f1312414c5f5814f179a45e451c83ed14b22a047f890c9078e368c6d585bf1bd237f46be8f8d05d616346a58f11206a4164570907f1b8e2d1c6955053971a42e285ad0b5029e2f345f98d690fca3d446ff8aab1bba414a85acdf119722d447c190ad216a30bc6168ef714f63b8a65cca39179a103c6ed4b5197d629640a78bcd1fe228e486483c71b4636ac2df8de9171a3ab46ed4b4d9e222b828add15b1f153ab65f58dfd1afa262485c82eb0b1a352c78790351f1641fc5d9cdc71b532d0469550b98fda3aa26c5cd690fca053c7f888c91b6a305c5428efb1ea2402277dcc2f15823e9253cc14f14be3fc460b88c91b6a3d446258699064e0e4c7eb8a7918aa3bb253ccf5114f2052a8bccc17150a053c5e68ff1119236d45f98d690fca14047a8814b189642ec6bf9061188e313c8bc8fd71f4a299c6c08a5f14c229e67918a791df536065f5814f179a3fc451c90c9078e368c6d585bf1bd235f47ad88c921123caa703ce051c0e124c7334c1797d6053c5e68ff1147243241e38da31b5616fc6f48f0f1c9e3e2a6eecc2f1df537f66418a739e1e371c7c55089949a4222722c40f21212a065f5814f14722f347f890c9078e368c54089cd1b5616fc6f48d7d1c8a44648ac90349c8b2fac0a78bcd1fe228e486483c71b4636ac2df8de91afa3e347884d0194722f345ad8dda9eb72fac5e68ff1147243241e38da31ffa38da8accb11161e456251ccbcd17e62e845d38be4a1133fcc50b4a81950245c4844814f179a2fcc6ef8ba71a2628e47c18f5b1a0237c2540d17117d6108c5098a11188a2a2c536814f179a35a43f28ff11efa23246258fc114763b9c5408ab315622ab47228db521d637c45d08b9f1b9a0f1c6898a73193a368c6b68c911bfa45c45f58c45151635a43f28dcd193a053c23c82b31f4a3e0c85d87ed08be37742568de5220d37f676c824907da3e0c64b845f1f763ee467c8dfd17be379489e8ae0a257301c83ecd1320fa376a7adc14f211242942808bcd17e633547a88dff1eb63bb251cca1314223114545814f1fe23df485a82b304923b62680cbeb029e2f347f8908917e6377c5d390c9078e368c6d585bf1bd235f47c690a50a0233542118a13142231145458a6d1efa35a40a58c4b1a0231546ed8f5b158a44342078a3917d6053c8448bcd17e6377c5d38ddb1fe243241e38da31b5616fc6f48d7d1f1a108c6b487e514b60bbc8ae9035220e3c4464e91191bca2b842e2912a94733b6460d8a391e463b8c7e18913171a305a7adcc55155e284c5088c45151635a43f2814f1fe23df47d28ef9111217ec76c4d019ea23bb260bcbeb029e2f347f88ba721920f1c6d188c91e4a327434c8d211e22358475f8de5095a267c8538b2f1d522d1c662876b0676305c5704bf397e629ca852cb9d173e377c5395089a2e231145458d690fca053c7f88bcd0a02232455a90ff1b9a333c21190eb228e42241e38df117e629cc66a8d7f1742344c8528f8297e72da45b28ddaa14b2fac0a78da3193a34846b08de5095a267c22f8ddca2570b6457e8749171a05345a38bfb2256004c18b90a49e5f1d2426f8817168234147c3cd151a79334e55b90ed179a432254fca99153e1392593cf8f15bf2adc55c90bc96d72e2c5b3cb45165d2db6372800b05fa32045a28bc11f42398459287b91949411e54d8a99183137266e48b6316ca411c6cb90072191)) (q (ReplayFast.packedGroup 6 0x36ac2df8de91afa3e345f189cd08460bbc5118d211e223f9c6b08ae118b23afc6f28dfb0992189c2cb8b611d6142d68b88beb19162f3485283c1155a343c1e38da31472344c5f985011aca395465985e102f21cf46ff8f8308be2d8436a870520ae42d473a84ad1bca357c6408df4a0af2fac68783c71b4636ac2df8de91afa3e347888ae09d4335bc8a38ea097c72fac68783c71b4636ac2df8de91afa3e348bcd179223535a65f583c1155a343c1e38da31b5616fc6f48d7d1f1a3aec7ad85e71caa25440438d6918023bec6288fd3144627345178ffa96c32e4c7e74c138bd6376a6e0ca39179a1d246ed4e2d8866232c51c8bcd095a38b46ed4e59979a2fcc6ff8c4721fa3e9472c8e54a01b2fac68783c71b4636ac2df8de90846371a5d7cbeb1a1e0f1c6d18dab0b7e30fc8add15b1e1d3c8e7918e6512f63f5a6f6c7c71df53ce63bb84a52299425684a8e829c2b12b470a4c278c963bea697cc631a5d388616d8efaa11f45c451c8bcd1a262fcc2808c91191635b416d8d7e992b28e45e689091bb534be36a8d2f1e132bfc5818f089d732e4464a8eb8a1fb228c77d4d09892a3bea5dccbeb1a1e0f1c6d18dab0b7e37a46be8f8d1d763d6c177820d1ff5446e5f58d0f078e368c6d585bf1bd235f47c690351e22451a557caaf18aa31145e68bf31bfe125488d4e9797d63a5a750cf8b206e339488c4ae597d6343c1e38da31b5616fc6f48d7d08ca36761f68c169e8b2fac6ee8d0f078e368c6d585bf1bd235f45708ab91eaa2c2c7a2510f94722f340c18dda9aa709a46ed4fb397d6343c1e38da31b5616fc6f48d7d1f1a3aec7ad85910cb23fea835cb111d6a2fe2535c2b3216d42566288efaa2af2fac50e8d27227a455a700cdd715523bea594c1231df53a5e5858b091e8937765f58b11161e3d125dfc7250f323542687ca391a1d362e60d824921552aae5b28b691f09462683e9188a25744ac8b8507da2e2301c55b907c9df745c46038bcd1a02344c6b64d0f979a3fc48644e6b9f163c3a725cdc71f16339472591191cd540be0978e769fdb3e347888f0f1fda45648174b5197da45e67889118945f291c5268c169daf2fac1578c751cea171483485aa9fbb2fac71a8ba11b5f418c84190c91b5e16fa53dc5ab0e0a363c53d4c7595f20abc67f8e7518ea16ac3828fcf1b1e2cd45fd50b5832a129420f90bd1ade2af482f8d7d20c642d46d18e27078d42d65f5918e94f72fac83f85c508f63a64599914c99bb2e7c5ce8ba10bd61acc6ed8e3919b6141c66e9022a17b129420f903699bb2fac6458b9f17422e4c22f8f711f71408e81191709573430c5704ab78d8e2adc55c8cdd173e2e9485e4a818d8e2f1c5d48cdd173e2e945934d819be22b8c66e8ba89eab2c3c5848d879b0e430a8c9cbeb1ac243cc8c94ee7957e30ce5e68be517e529f65f587ed171a2e845cf845f1f72350c7b890eb965e2dc450c4f4d9f4e2fac56b8479156a312c7a689a505fe13045e68f5b21d63dfc6f883c7155a390c6d181d910ea36ac53e85bf184630cc6f48f1d1afa3f527a6cad708f2312c6e68c2b1e9a3b9c5248f551b0216fc6f48a809dcf215455c8ee714f628ec43a8e431be23f546be8de9216a16fa773cee7155a3b945158fdd1dae284c6e58fd49dcf45c455c8df116722b8c7738f850b7e2d6c6f48d6d1afa45a47ea8a2f1fba284c76b4f4d97d630ac55a8ab9179a3d6c8758df1078e2ab46d18dab0b7e37a46be8f552112295c76c8ed70b963fa472188751e9945466f88b3915c5392e6e38e4b1f162c445878ce522ad305e7f9911917d237ac8a3cb11161e455a827c4a5083e413a6c0cdf1216b3b9c59ccab517422da466f4ee797d62ae45718ba9078e368c6d54fd5939a3fcc8ac9119209d3d565568c2d147a3d547ea862b1dce3b7a7aaca3d155a30b46158f4d1eaa3b842e58ee783b2390a7e0cfc11dcd36d65f5814f179a3fc451c90c9078e368c6d585bf1bd236d4540cf0f1c9e3e2a6dacbeb029e2f345f98db51fe228e486483c71b4636ac2df8de91afa2a046b487e50a0243fc6bf8b391bfe37c485a90891b02451c64e8465182d451e8b88beb029e2f34540850117e636d46b487e521fe35fc7f88a3921920f1c6d18dab0b7e37a485a8d811afa422459c8dff1be232e468988c9228e3e0c55f8be51f1a01847888bed14f244be570841f20a529e65c58d7d1f1a3c3c5f68a791f160abc8428dc71c6232cc5a0912ea16b45c45f5814f0a022f345f98db51ad21f9487f8d7f167237fc6f88abf17ca2e2c51c8d1311923fc48a38f83150a43241e38da31b5616fc6f48d7d1f1a2a0452c90b517d645c4523814f0a022f345f98db51ad21f9487f8d7f167237fc6f88cb91472344c4648ff1228e3e0c86483c71b4636ac2df8de91afa3e345408c9d07da37f47be8b11161e3c4482c8ae12062371c59f877717f241548a850b59b9a30ec85a8f11206a2f448ac50b597d6053c65c8bcd1fe228e486483c71b4636ac2df8de91afa3df45888b0f1ea335f47c68f111e1e2b848188f8b168e1ddc5fc8dc719e333c46955151a2a234aa59cc14f0a022f345f98db51ad21f9487f8d7f021e2a140438ccf20c23e9c61d8b3917d62a146da810f1ad21f947d38c9d199e30ec0a78bcd17e62afc5f2850121fe35fc6458ff1147243241e38da31b56) (ReplayFast.packedGroup 6 0x2ab486b8ad3078239547218cc319663df482c8d6f1a36358475f8de519ae43740978e5f156a39da688cbe519aa2acc69a81ad127a416468783c71b4636ac2df8de91afa35bc6e38d1b1a6e32546b081151a223cfc81a4d119d7e343c1e38da31b5616fc6f48d7d1cc235cc64784ad1bf63fb46158de49e7f272c5878b110dca001c62d8f3f02f63442615c35d208134461d18e84956b3dcc4624faf9a1e0f1c6d18dab0b7e37a46be8cb917163df45888b0f1ea140a65428bcd17e614047d48fa72052043c8528cd49bcf3fc44c082491bcd2b4e5428bcd17e61cf45948dff1c013eae5e6852d0a022fcc7d590a519aa313c5598ded179e3bea7d5cded1f561c347bb8efa9f572f3451c8d131f562b4c7d78ab5212e37b47ad86330806241469d8d11185630a46248ad1159e195477d8ab103463f4c7f3832308ea25cc3618bf5183228a47d6808912423f0456685651d1d3eae7c18ad31f5e2f3455a8df11dce37b451c87ed1f5634ec61d8eb7168a45bc84f800b1a862dac50c8b711bb53ade6f68faf1a7631245698bcd156a37c47738d0f078e368c750918f1d6e2fba7d5cee708be2f3455a8df10fda2e4c68783c71b4636ac65d846f1f5645bc70c8d209f57343c1e38e7509861c145cc90991f9e37ec6368ebf213e357a569cfaf179a2ad46f88ee7172637b46658a391a262fcc85d8c471cca34ec5698cbb0c663bec6ed8f831562068c7e987ed08be13047d58fa5193a29fc73a85ab1a8643aa7d7cc511df542561a18b41165d2ad66f68ab5212a37b43868f771df5425684a8c2f156a1cf42f38aad1bda344477d8acf03463f4c4a88d32956b1cf42f38aad212e2ad46f68a39179a344c7ad863308de3e0c77d8ddb18a2068c7e98fe70e1a25444db8017096e375c6998a7514fe2a4c02d8acf1bf239942728c3b1f5e296487d911b192e205c6ad8f9922de432a6adcd0f078e368c6d58e191ab5425e6f68bcd212e37c455691a912a23ddc77d50979dce2e2c84b8efaa32f386469050979dce2ac484b91971c8237b470850979a1e0f1c6d18dab0b7e37a46be8fed1df6068c6288ded15623f4c26090ff1d422f344a891a91be228e46ed8ee7190e343c1e38da31b5616fc6f484231c962cf463f8269192e45947ca50e19f26459637383651a960bac8b251a9951246a287dcd0f078e368c6d585bf1bd231246e38f8b1e1d465e8528ded232e43ec6f6870d1eee3bea87dceb71a76314477d4eb796822e2c5e68c87147230ec6ed82691a561b9c1b28d4b05d645961348b4118c22cbc7ec91649eef2ac47bb5197a32e2732857cc7f16822e2c1a18c911a561b9c7e7831717913a8668783c71b46463c8078ea09a773a0c5638d3aa32f343c1e38da31b5616fc6f484231b8e3e2c7874e11979a28e468986331f0611bc5c590a51a1e0f1c6d18dab0b7e37a46be8f8d16823c3c7f68f111a423e2c6b08d6f1d7e37ec43790990e0a1634708916f231e43fc2608f770cb235b45708343232d38465e68a391a2618cc7c18cbb1cea1ddc32c8ae097e3343c1e38da31b5616fc6f48d7d1e1e3fb48068f8aa133324c4378fcea2df343c1e38da31b5616fc6f48d7d22dd390668783c71b4636ac2df8de91afa3c3c7f68f8b0846371a694cd0f078e368c6d585bf18f2456a8b7c75d0fae40d27bbcc511a3f068c7e950958bce42526f0cebf1c2635848c9913d22ae357c6ae8a131f6605ec63f8ae11bea09140058e031fe93a2e32a8efb18a23f4c74189fd1d1540ce62883731fa533a65568bcd214a0f042808bf31ad235fc2f38e5512a2343c1e38da31b5616fc6f48d7d1df631447e983731fd935a66b490a5155a33a489b8d0f078e368c6d585bf1bd235f48198d69214a2ab46748c13191642945ce8de11906336472f90dd1d7e35846904de19a1e0f1c6d18dab0b7e37a46e38f8b1e1d40ce61a8fed219b322c64a90cd1cbe39843d28cbb20663784852903314262ab468783c71b4636ac2df8de91afa3e3475f8de51a3e1cf42968d39010e3ddc7d98bf5192e08dc7888cd715c21a7c164916e9bc3357c59e8d2b0dce380c00590d11f422c9480f8b1f16c140ce68783c71b4636ac2df8de91afa3e348bc50cd8dca4334834911aa19b1b947018c951a1e0f1c6d18dab1a562cf470c8d20986b343c1e38da31b5616fc6f48dc71f163c3a89bcd0f078e368c6408c83231e2fba66ccc831a1e0f1c6d18bcd14721b9400385351c062e647a190b51bba33646b7918f167a44447d08ca509fe376a85ac6e51c0628e45e691a51bb545c63728e03167a325c7ca50dd955a343c1e38a39179a344c65d84ad0b2e1a2c7c18dfb1a3e141c2f08e51095603d47bf90dc982728e45e68c1299d3043c6744ec19d8245c27fecbeb1ff9407e5f5901ea317462c8b8518da31a45c2807cbeb201d463e5f5918ea2bf2fac8af513d97d644f28a1cbeb228544765f5911c969f2fac5a74b2b97d62caa883cbeb220d41fe5f5907ea0e32fac838506997d641a270fce1f22e13d7e5f58f5e9f073e0c8b84dab97d636aa767cbeb1d9d36665f58d989e172fac7854f7197d63dc25b7cbeb16dd3b165f58ec49adb35b48b84c5b97d6316a691cbeb1a453c0e5f58f029ac32fac6b04d5f97d6357a6b4caad179a429451c8bf30a0235a46bf90b5010e3bec6ed8beb192e322c68783c71b46))) (q (q (ReplayFast.packedGroup 6 0x3b6c5428bcd1a1e0f1c6d18dab0b7e37a46be8f8d1d762fcc7ad850115a62b9456990d7155a2a145e68d0f078e368c6d585bf1bd22fcc280912f1dce043c1e08e591caa390c6bf8cc31a1232cc0bc8c8b2096371c5f78e4b1f16346c6728d6115c23afc6f285c5217a335c2568c75206e40bc5f58e35174229ec6d7512f94463b6c7f88abb15a6435c542912f179a2fcc7f88abb1bbe2ab451c8efb1bb62a9478f8cbd084e3d2c2808bcd17e643f46bf856f1a12330c68783c71b4633148878e011a1e0f1c25688cb1ae614d47b990b51e0233cc46291571b2645dc7514e019bca384c8ab8cd71bf6205c40988af01461bd47b182271d45443e68783c71b4636ac2df8de91c9645cc6b08ebf1bca335c6fd84ad11960b6445790811ace373a7a5c1d91c852b964e69193145e3afc6f28ffb15ca3d2c725910f155a3b6c5428ff121fa38048d48efb1576315478f883f225d443e8878d7f1a223d127a5cdb5155f31146848c0095cb3d6c5e68d0f078e368c6d585bf1bd235f47c68ebb139a28bc7fd8a8517e628dc0bc8ae50b062abc5568f4a955f1c045ed4d119a1e0f1c5e68bf30a0230f46478c8b1bf633542138f1ea097343c1e38da319063d146f28e131ac2455c89e8cd71a362b841648d6f048a42f459f904b1d293d1664184ad1cbe1b9400390b51c063d1433e8b3f1f2939de68783c71b4636ac2df8de91b8e2fbc7258f8b1a3633946b08ae11d7e37942e290bd19ae12b409088af1cd2359c73b512f955a3b6c77d8c551fa53b6e5428db51a1e0f1c6d18bcd17e614044a88edb225e37c45568dff15a634446618c13192a39546f283c11ac2464c77d90a522e60dcc66a8c451b0625bc5574d1189822f345f9912f1be237fc830895115a63b6c6888a851472344c7d7888914d642dc232915b1f4a3e0c6228d0f078e368c6d585bf1bd235f47c68b511e1e441c8d68f8b1bca352c7168dc69f5f343c1e38da31b5616fc6f48d7d1a224052897cedb1972343c1e38da31b5616fc6f48d7d1a2244bc4449014a25f44bc6228ca11f5e34442608a85179a28e46898bf31f4635347d28c9d215a3e0c520914122aa456c3f68b8d1a1e0f1c6d18dab0b7e37a46be8f8d1dbe2d1c7888ae0948328e45e68d1317e642b47c18c9d1a1e0f1c6d18dab0b7e37a46be8fd51fe6354460b84231ade2b7468d8d371ac231f46f2899f095a2e3476f8b4717cd3b6e5e68d0f078e368c6d585bf1bd235f4688908909822a146258bf31eb63fc42808d7f2176353462390ff20c222248528fd51db633546118a41189e288461c4bf19a1e0f1c6d18bf0a2b7343c1e38da31b5616fc63e915aa2ab343c1e38da3095a2fc65f88de5220d3b7e5e68bf320b62cbc8538be4a25f44bc51c8bcd1a263b7c8aa8f831a2227242608a851a1e0f1c6d18dab0b7e37a46be8f8d17e62d4480a8fed1e1e348444491410cb23e2c6b08d4d175e37946e38a79095a42d45f281151ae544be51c8bcd1a263b7c8aa8f831a1e0f1c6d18dab0b7e37a46be8d1121123e345f68f11225d309e20f8ae0a2ab2f3468783c71b4636ac2df8de91afa344484484c1150a2fcc7ad8ff1215a29ac7d48fa714ae30bc08791549dbf34446138ede9a9b2f345f985011afe42ec7234c279a1e0f1c6d18dab0b7e37a46be846520293ebe5c68a39179a344c26090191f062fcc83090bb22c60e4c68783c71b4636ac2df8de91afa3444844858b0ffe36d47d78c411226309c5dc8d4d14ca2f4c6648ac71bb6377c4c490b91166369c6b98d41220d3ebe2608c3f22c6344468783c71b4636ac2df8de91afa3b7c8a090149dbf343c1e38da31b5616fc6f48c9d1afa42248294d118982344476f916307da32745e68bf3217637fc6f88cb91a1e0f1c6d18dab0b7e37a46be8f8d192e3af47888ae09dbf2f345f98d11217637fc6f88cb91472344c8568f8314b22a1468783c71b4636ac2df8de91dbe2f345f98d11217637fc6f88cb91472344c8568f8314b2343c1e38da31b5616fc6f48d7d1f1a3ebc5238bb89f5f325c81a8f1115c2129475e4edf9dbe0fb46fe8faf17ca376c5c68eac9dbf2f345f990bb1bfe37c451c8d13215a3e0c76f8ddb14b230ec65c8bcd1a1e0f1c6d18dab0b7e37a45f9911b166a2d047568bef17ca117c69b8c8b1c621ee429a8e60a23730ec52c8d0f078e368c6d585bf1bd235f45d7911b206a3c3c1d187b900de3e2c6e38f9306ca380c71f86e5194631947304edf979a2fcc85d8dff215a332c2e884c11896373439885fb158228f476f8d0f078e368c6d585bf1bd235f47f64edf9846306c76f8ee31fae30e2688ca5912a213045e68d0f078e368c6d585bf1bd235f451c8d1317e614048308de71f0640a46888ccf214a377c66a90351a22297c5308a4718962f345f9850121ba35fc62790091fc23d5c6128efaa1bb297c5308d0f078e368c6d585bf20b235bc68d8d371ac2437463e8c951d7e04545598d0f078e368c6d585bf1bd235f479f8e611ae630f464784ad1a6a37ec7f68de5035a24f461550dd893e0fb464e8d0f078e368c6d585bf1bd235f47c690591ade346c6b08bf11e22379457084ad01ae29ec73b4d1194be298452c8bcd17e614046178c3b188e31146bf8d110a022f345f98c471afe311461d83ed193a2a1468783c71b4636ac2df8de91afa42946458faf1be2) (ReplayFast.packedGroup 6 0x40d47888c2717e22b844cf8ed69d473d6c8448edb1fe23c844448a39179a344c7c18a851a1e0f1c6d18dab0b7e37a45f9850115a630e46f88cb91d4628ec72d8f6305de11947d382ff1bde44cc6598dfd2052441c53c8ebf17ca33546da8ab31a213d8e7ad90891db63fc47908a5b184e343c72d8bcd15a637c48148cb9078e368c6d585bf1bd235f47c68f6319062d445f88f1115c2171475e4f63979a2b4c6f88d0f078e368c6d585bf1bd235f47c6905b1e222b828d6cd0f078e368c6d585bf1bd235f47f651819e323c6c68783c7179a2fcc2808c8f191637ec66a8ae9801e307c8204c279a1e0f1c6d18dab0b7e37a46be8f8d206a3c446135029878e368c2568de5220d416e65c8bcd17e628e45a3877720b6376c5f28989214e3a9a72dcea3179a2b4c6f88f5b21123b6c7f88f210846396c8148ae919722f3468783c71b4636ac2df8de917e614047a98dfd1ea2335455991811a2237ec37a8e5f0dca380c8d64ae99d7e441a814cf5b21123b6c7f88f211cb63a8c2118bcd15a637c465c8d0f078e368c6d585bf1bd240a464e90529ea345e456e8adb1a1e0f1c6d18dab0b7e37a46fe8cb917163d42751cd0f078e368c6d585bf1bd235f47f64e5b91122a1451b826108ca44cc72d8fa694c7343c1e38da31b5616fc6f48d7d1fd936d665c8a39179a397c3728d431d4e26246ed51839a1e0f1c6d18dab0b7e37a46be8fec9c1f41a41578fb8a113343c1e38da31b5616fc6f48d7d148e422261ccc3915623bea61ccd4d05fe3d4c2808bcd17e635fc51c8d131f062b4c6f88edb1fe230e47078a450fca3dec0a28bcd1472344c7c18ad31be2343c1e38da31b5616fc6f48d7d1f1a3b9c84b8b8b1e46460c6da909705fe3e046f78a85141e28ec6c2812908ca07645ed4db5939a464c7258de5168237044cf8b2f05d63a5c5f65183979a28e46898f8315a6340484b8ee7179a37c451c8d131f063b6c6ed8d6d18a2460c4e683731fa6330c5c58d0f078e368c6d585bf1bd236d468783c71b46205c7c38de5220d36d66e38f8b1e1d460e51c8bcd1a2635b46288ddb1716343c1e38da31b5616fc6f48d7d22ae392c75f8de5168209a44cf8b2f0b1a42646fd89fd1632307c7f64e0fa14a377c55d8e0f2306313c6da8fab197a441c68783c71b463afc6f28dfb07723b6c4cf8dc1179a28e477d8ddb06e626247e982db14c63a9c16c88b31a8638142d58e691d462ba45da8f629b6b311c5e68ad31be22a146da8d0f078e368c6d585bf1bd235f47c68ebb1eb627348c98ffb169e3b6c6f68f771df52d3e6f28b4f148a343c1e38da31b5616fc6f48d7d1f1a34141758e9717d92d3e7258c0105b63bea61ccd4d0a022f345f98d7f1472344c7c18ad31be23b6c78c8f1b194e3d6c7f88f2114b230e47739097169e416484b87e51ef63de46238edb1df60b6c6288e8b1cc9416682c8c3d19222ec46b68fbb147a0bfc7c08f49141e306c77083ed1b093eee4e68fbb13fa2f1460e8c22a0b32f345698df11dce117c82c4c39979a2fcc7f890a5157617ec7074ea79d4e2cd47544a63948a343c1e38da31b5616fc6f48d7d1f1a392c68282eb1d2e2fb2791cc471db62a146da8c4b1a1e0f1c6d18dab0b7e37a46be8f8d1d763d6c5368efb05b631446008f2314423fea7c3cb41133e137c7c38b2e96333c6478d8e091847140c65a8eaea12b2e2c84a8c22a0b32e2c7e7858d20b22c64611cb4114f9416668783c71b4636ac2df8de91b8e41625a7cb4f18a23bea5a7cbcd15a637c47738b8b197a1d846538a59212e3eec56d8add169e27346118a6314c2043c3f28f7b05fe37bc7a98145188e3b6c6258d0f078e368c61c8f231fae330c4bd8dd1197632fc5e68d0f078e28e48478c931bf6376c75f8e131ac23cbc8b94cbf9f9e1c142c690b9198a3bf465f8e791d4612944cf870b1bca384c66b8e7d16552c663f69094969f296468783c7169e2c6487c8ebe9f772e2c68783c71b46455c75f8de51bf637044cf83b92132324c2b887050b1a3eec73a8b2f1bba2d1c7434d4d8a022f345f98d7f188e3b6c5428f5b1fe2353487f8fa911122aec7908ab3189e298478f4ad39db62a145e68d0f078e368c6d585bf1bd235f45f98f5b1fe214045568ad30b963dfc7a98f7d150a36d468783c71b4636ac2df8de91afa3e3475d8f5b15ca2abc5728ad30b963d4c5568edb150a312c68783c71b4636ac2df8de9184628ec6f98baf150a36d46228d0922c23e925d7cdc71f163c3a557c9cd145e392c5578ffa9efb35fc6a690ff11122aec6278ef70bf6422479050299db63d6c7f8902895cb2b4c2e58f531db63d6c7f89179139a284c8148ad30b9645e44e68ae514263d4c8308aad1db63d6c7f88f7d150a296c4448fa51a1e0f1c6d18dab0b7e37a46be8f8d139a284c82a90351e222ebc570817b16393df67908f7d179a343c1e38da31b5616fc6f48d7d1f1a27345098f5b1fe23c8482a8a61192a320c5f98501185e3c7c66a8c8b20b235bc69b817b1f2e44bc3734f7d979a172c7a990611db6343c1e38da31b5616fc6f48d7d17e63fc46678ddf157643747be5029a16e40a4790512f88be2d82572ca851db6308c5568c4b147637cc5098f5b1fe205e457283ed08ca3c82572cf531e9e2a145ed85791f4d45e668783c71b4636ac2df8de91afa3e348bc4ad3955a)) (q (ReplayFast.packedGroup 6 0x2ca489b9187231e357c5f78de5095a336472f4f218a022f345f98ddf0bce35fc7738f21219a2be461a4f219bbe3b9c5448ce90a022f345f985e71afe28e468990ad1f063b6c79051879db644dc6458d0f078e368c8968e5f095a37946b08d20a19b32b45448ce918763b6c68783c71b4636ac2df8de91afa43347f650b5a16a37928cacc951dce2a246748c3b19163b6c68783c71b46397c2568de5186a43348c9512d9db6343c1e38da3179a001c29a8b99225a46543ae87d7203e3f7466c8de49e4330ec68783c71b4633746f28d611a4133766458d0f078e368c6d58cdd095a397c59a8e191a412cd60038b990a6a45bc5e0912d966a44b26efca39179a344c8568f831db6343c1e38da317e63fc42808ddf15761abc6bf8f211df6376c2b79187198634245de8d611a41461e8c38ca906e627f48c990451bca304c6b986e51bc6232c64b8e6c977b44dc51c8bcd1bb615bc68783c71b4636ac2df8de91bca12b44658d730dca001c7b98e031bc62e6446290b5177a232c51c8bcd1bb60b6464b8e68977b392c8888b3d16fe3e847338bbd20e542d668783c71b463a848c790b517dd325668783c71b463252822c4ad0dea4112790cff115762ca477d81a3230d42b67f890ad0a0e0e2455d50ad95122ab45e68bf30a0242b432d8cd51e422ca46748c2f1a3e3bea790ca890bc23d6c8448ff1215a26047908aad0cb62aec72885cb1e9e0f043158f2514e242247ad8ff1224a31da538c4ab197a3b6c68783c71b4636ac2df8de91afa3e345388ebf1bca37ec7e58b5094e3358468d8d6f1f163c3a57cd0891a1e0f1c6d18dab0b7e37a46be8f8d1d763d6c21184a71ff53f2e68783c71b4636ac2df8de91afa3e347e58f1115c13f2e68783c71b4636ac7e58d0f078e368c6d585bf1bd235f47c68af917d93f2e70c8d2095f32d0c2e28c5d15f202dc7e58a0122113c9679289652112343c1e38da31b5616fc6f48d7d1f1a3aec7ad8a7114763fec1708a2703bd42b65568bcd215a3bec2808bf319aa2a2468783c71b4636ac2df8de91afa3dfc6748c2f1fa60dcc7f64f7fa1123fc47ad8f7f224a178455690ad157639440438f751a122ca45348a0f1b093dfe77d85e1155a3fc45e690ad157639447bf82c50b9614045f98cd51e2e3c5454490891eb634fc31187911e4237e451e84e519c62a9c6168ce8a15b2ab478f8c551df532566098c951bca2fbc6b08d1a94d3343c1e38da31b5616fc6f48d7d1fd92f565ea8a69183130e65a18bc09db72f345f98ff1150a3b6c61c90ad1bce0bfc7a991531ba630e476d90891a1e0f1c6d18dab0b7e37a46be8f5b1fe23c747a98dd3179a2fcc61c90ad1db63fc48048c390566222452d809d1ba6353465c8bcd17e642b468783c71b4636ac2df8de91afa3b9c8218623171632ec69f8cd119663bf461c8cb31a9a3b9c55f8cb919822f3468783c7147233147538ddb0b1a22cc1048d631c0a369c67e8f371ae6120c5be8d6b08ce0fa418b8cb1203e399c8504efd9dfa33246b986e50a6a350c6b18b2f168e0fa455c50099576402462a8efa9e3b3c8451e82491e3a306c7f651539efe37c455685e11ca2375c55d8efb154a454a6f3cbcd17e630e48568edb21123d6c7f88a6b1bce3c826e9cd4d19722f345f98c39215a330476d8ca72112343c1e38da31b5616fc6f48d7d1eb63fc42808cbd0cb6200c4c08cd515763c845c58c8b1ba6358c087862314b629ac15990c5090a163429a814505fe32ec72f8d731bde31ac8c18cc91476303c8998cc51d4a2ccc5a38d191f6a2ae26a6cbcd17e630e48568edb21123d6c7f885011afe35340a282ff0fca37bc7c08f7b15a63c846ff8a0f1476353c32d880315763eac8998f231b09353e61c8bcd17e642b42808d7f211235345078f53013a1f947bd82ff1f02051476d8d4f212e3c8c3118cd11b0937fe68783c71b4636ac2df8de91afa3fb26a7cbcd17e63fc48528d4f15752b4e61c8edb1a1e0f1c6d18dab0b7e37a46be8a3d1302092478e8c1b1fd930e68448a39179a344c5f98f8318722f345f98dff15a530e66f88c3921763ce476d8a39179a344c7c18ea3201a32e452c8d0f078e368c6d585bf1bd235f47c691811bfa40d478882ef15c2325c2528ebca3033afc8c08c1b197228f468783c71b4636ac2df8de91afa3e3472f853519da3c7464e83ed20b63c4457050bb9ac2348261cd0bb187133b65e68bf30a0232f42fd8d6319a93ce668783c71b4636ac2df8de91afa3fb2806cd0f078e368c6d585bf1bd235f47f684ad14b2343c1e38da3192e34848068d610cb23792806c4ad1972343c1e38da31b5616fc6f48d7d1f1a348478790351e2235847c58ae11bca40345a38c831f2a33b479c4ea394722f346898f831db6422468783c71b4636ac2df8de917e63d6c7f88f2114b63a8c85d8dff1be232e48d68d0f078e368c6d585bf1bd235f47f690891db60bbc68783c71b4636ac2df8de91bfa32e46be8f8d16a2441c7878ebf1f16371c5a08d2b1c061b948c08e5f1f6640a28d6d1ad1ea240a42118c2720a53d465e68bf3217637fc6f885011ea2296c5e68bf3217637fc6f88cb91a1e0f1c6d18dab0b7e37a46be8f8d157a2f9481a8f11184e2b8482d8c6b168e1ddc20f8af9214e33fc0258b2e9ea333547a88a5b1a1e0f1c6d18dab0b7e37a46be8f8d1942) (q (ReplayFast.packedGroup 6 0x35bc221806b15c2335c5df8e7ca2af2f348568df11716321c76d8a391ac2455c6af8b4522e543f687e913ca2e745cc6ed881704d2438287ec14b214a425c76d8d0f078e368c6d58de521fa42546208d291c32348287ecbcd215a37c485290971a1e0f1c6d18de5133e37045c590fd19e22dac1758d4b17323f7284acc6d179a42b46f8899f17163b6c68783c71b46425468783c71b4636ac2df8de918fe371c7c58f0ea12b463c5f790950b1a117c7e74fdd968a2f3484f875d0fae3f7464b8f9499e32f348568df11db6343c1e38da31d42463c5f78b4119e143f65e690ad1be237043868b8b214a3b6c68783c71b4636ac51c8c491df6376c64b8c511a7632ec7f8800b22de386468d8d6f1f163c3a8b7d16f213d3fc64cf8d431bc642e45bc8e68a15b2f345f98501155a42b44a88ff1214a43f45e68ff1214a0f04856895115122ab476d8d0f078e368c51c8d131ad22ca469c8e550bc21cf47c1913d19ba379287ecd7f21fa46a2594cff11ad2322c5e690a51472344c59485071f0642d46a08d611a412ca65948d0919863fc46b48c8b179a42941e090ad12a22a245568a391a26435c721914f196605e47c190b51a8235848259172a16b2ca46848ff1173a3b6c89690b49fe32ab45e68d0f078e368c6d585bf1bd235f451c8d1317e6140466a8ff1084e315c77a86af21fa3be277acd7f1dea34d48108d0f078e368c6f288cb1a1e0f1c6d190211bca304c2568ebf179a2fcc5f290ad12a22a245568edb1b5616fc7738d0f078e368c8108de5182612b45e68bf317ca28e46aa8bcd17e62f944578c13095a28e43728f731bc623148398ddb1142399a6aacd730ade376a773ccd7111e1be46b28d09226e3b9c0038f73216a2e644628d5522e2420c3ae879320ba3e7269acd611a413bd67c183891df23bd469a8efb1e4e24f45539041183e3fb2773ca39179a3b9c6b950218a022f345f98cd51fe2315c2138aad165224a477d8fc7179e3c9c30c9021183e27348bc4ff18a022f345f98cd517ca42b44a88a89155a28e46898f5b1fe20e245608ac50d5e3e0c6bf8e131a1e0f1c51c8bcd19862ca48228f211a1e0f1c59490451db6342489b8cc31b4636ac2df8de90dca42d46f1901f1d7e37946fd88cb22e20a945758e4a9c27384c39e8d650df23bec0d18fe7136e12dc6fc84e51476298a709d0ad12a22a245568edb1c2635946598179111e325454490ad12a22ab47098d65111e343c1e390450296368c620915b227a3afc6f28dfb19ae304c64788af1cbe3dcc4629080992b325489b8e771e52343c1e38da31d7e37946fd8c8f1e893ca680f8d5e9fe314045e68bf319aa3be459490ad12a2435c2808bcd17e633545f28475155a3b6c8448d0f078e368c51c8d131eb63fc466190fd1afe3ca46848501179a2fcc87e8d7f226e343c1e39045147a14045e68bf321fa35fc6848cc31a1e0f1c80f8ebf1bf6335c64788af1a823dcc4629080947b357c85a8ebf1a82323c6fd4f299f06178432d8efb1bb63154553856f1dea34d479483b31bf2139451e8a3b1e56464c5ea8ebf1bca32ec6fd8cd709f235cc4508dcf0dc944f66b08d209c27343c1e39045215a052c76d8a39179a1be46ed856f1c26001c7b98b99118a44f476d8d0f078e368c6098c951bca31046b08d5f22de34a46ae88f51f3944f689e8ebf1bf6335c4579080a27b357c640901f1a4e357c89e8df517cd384e76d8d0f078e368c6b98c13192a384c6f28c411bf6357c6948c8f16e53c866b98ee78ade376a77cd0ad12a22a245568dd71df6315455f8ef913e63f9a6e7cde31b9d407e6b0901ea15b3b6c5e68a391a262fcc28090ad1f063b9c7908cc31a122ca487e8d7f1902377c5ce91869bbf2f946ef8501179a2fcc87e8d7f165234246618bbc9bbf358480f4f2194722f3468990ad1f063b9c5448aad1a1e0f1c6d18dab0b7e37a46be8bf30a023c846bf8ddf19aa33a46178c2d219a2aec59a8fed14722f346898f830a022fcc6bf8c811e3642247f8800f1fa63a345dc8d6d197a2e3c71886d51bea415a59acd0f078e41146458c81179a28e459a8b731bb52aee8668501179a2fcc6ef8cd5173a3fc455d8f211afe28e468990ad1f064654773501fa2ae45cc59e8d2b1c06002c6aa90d10eba407a8cad12d232943365e68ddf0a022fcc66a8f211afe433457c8c349bbf377c62a8efa9bbf377c5568f1f1df61e747e94f2194722f3468990ad1f063b9c5a48ddf15122ab476d8d0f078e2fcc2808f2114722f3468990ad1f063b9c5448edb1a1e0f1c6d18dab0b7e37a45f9850119b2313c5568efb0f3a3f4a66cccd519d230bc61d8c49188645bc66c8b9f197a2ab468783c714722f346898b3d21a2002c36a8de117263f3c84c8c911bf635b41548fd299b3371c7c58f0e9e433c8466a8b9f19d230bc61d8c2d188633648b78b3d21a2002c36a8de1172642646fd8b1913fa003c6b689cd1a5d336668783c71b4636ac2df8de91892371c7c58f0e9a5f32446974f21989e3c7a6f0ca391d7e37848a191569dcf3b6c68783c71b4636ac70c8d20957f2a2455681d91bad42d66af8d0f078e368c6848b292169350668783c71b46330c5948d411cbd35a65448edb187644dc6848d689bbf28e45e68d13215a3e0c76d8d0f078e368c5f985011bbe2afc77385e71afe322c7908cc31a12) (ReplayFast.packedGroup 6 0x44fc6e38d1b06f2302a530cda114c230628b7cba1174e3c6666d8cd49def0c5c5b04e339c6645325f7d0a5134a38e46cb90ff19b536a68038e3120c945e66d585be97172e745d28cdea167429442a90b299e336cc6d54ea1971a19c45974ab5956a35ca605cde51ac12fce6058bf295bf2b7c5f94b27964e2fca886d10d17e544d689a8bf29c37386c5f950c1a1822fca86fd0df17e52c165828bf29b6f36dc5f94cd599aa2fca802d00517e53ece6458b9308be3ee2761cc4715223ea2627c5fb189e3b0a6e4cafd1e0d401e5f990071b922f1c5d44c0398c22cf47654bb78b8a2d0c8844bf38d8e2fca5b5c0b7026a40d28a2ca372289299e7d48a671f49422671e8bf89db7362c70c4f6d9f422c945e04be587d22d8261cc0b71871427e5f3820d05de387251cca370f3245126cdc56f1ae53fd66308b4316923fd46cd86e71a0623847e68eca9a17321457d8b8d1ab2342a65ccbc717512bc65888b0f18b52bd657a8af11e0d2d9656d8add1d8d2da65b48b65226f2a046ed4c0b9816307c83d4c5d98ba2fb2856cd0f231230846e48a81178e2fcc8038ba89cf727345888b0f1cf52f365d48e2720f2336a699c4fd0a0e34ca6bfc5eb15022fcc6ed8ba1174e2c9a89fcde9214a053c6b78dc7188234da8b1d0a5134a458a61fcc3f03da44fa852d0a51afe2f348568df1168a44dc6a18cb914722fcc84f8be51bb626245c68ea4a13f35fc640909f1eda44da84fcbcd215a37c45a291371a8635fc65c8b8d165d44de89b8bcd215a37c46bf8cb91a1e0f1c6d18dab0b7e2fcc00586e5213e3b6c68783c71b4636ac84486e500162f348568df11afe32e45f98b49168a32047d08b6b17ca2eec5db8e61171a059c6398c031d49422670c8d20a13f42945a48b4519023e8484f8b2516d62f945dd8bb71d4e39845c682eb18e63d1c57e8afb1aad429676d8d0f078e368c6d58e191a4144de68783c71b4636ac2df8de91afa3e3489b8f11179a42948568df12112343c1e38da31a4235846f286711f662b8289bcbcd215a37c46bf8cb9226e380c6a18ea1168a2e3459751379afe3b6c89b8bcd215a37c465c8cf1179a2fcc0058b8b17ca35fc76d9137215a37c465c8d0f078e368c6d585bf1bd22d147d08bbb17ba3a9c6e382eb1a9634ac8bc4cf1971a33c25c5cd7f1db644dc5e690ad1be232e45c58b6b19e13db65e690ad1be22d146bf8b8b1972350c7b68ea51f37322c5ce85c9065a358c7cd853516ee3982750cd7f1db644dc5e690ad1be232e468783c71b463a848c78da917dd42965e690ad029a37c25b5cd7f19022f348568df11972322c5b58bcd1472376c6bf8c8b215a37c45c58b9d168a32e45bb8ea51a862db25b5ce610dca14d46a18d630b922daa6bfcd7f1ac234826bfd179139a14045e68bf31afe429466a8c4f156642b46f88d0f078e368c51c8d131dee3c6468783c71b4636ac2df8de922de371c7c58f0e9def3e0c32d89db1dee38847d5814d1bc9388678c9179179a2fcc2808d7f214a2f948568df11db6343c1e38da31b5616fc6f48f0f1f1635bc6e3918f168238848cb8d2b1c06352c00582eb1f422eec7534f199e32052c2808bcd17e635fc6268efaa2df2f345f990ad1be214046bf90a517ca3b6c51c919722de26246ed516f979a42b46f88e21168245e476d90891a1e0f1c6d18d2b1c06352c00582eb22de3a9c8079032a32f343c1e38da31b5631fc8cb5033933e1ddc6f28fb315c1388651c8bcd1aa53c668bc89cd0a022f345f98d7f214a335455990ad1be23b6c68783c71b4636ac2df8de91e3238847878d211f16358470c8dc71d7e37ec5a08c7f20660d0c6958d4b1d7140ce4e68d0f078e368c51c8bcd1a26376c6b690331bda3cbc6f24eb980ea3ae2710c501179a2fcc6bf90a519aa2acc8bc89cd1c4240cc77d4f199e323c6c5744c4d9c4231245418a6d0a022f345f990a519aa313c5598c4d2112343c1e38da31b5616fc6f48d7d1f1a3aec7ad8c4118023fec5108a23179e3f0c775509782ce2cba852cd0f078e368c85290971a5238846af8de5179a28e46ed8d291c42330c8568df11db6343c1e38da322ae343c1e38d291c4228e45e68ddb1b4636ac2df8de922ea2f348568df1168a34a46618c7f22ca325c7ca51759b8e3e2c78751579d42463c5f78b4109be205c69e91659716321c8b24d5f9db635846af917522ad2ee640b8d3c9a5334a45588efa9a532f348529097215a37c468783c71b4634a45dc91931d7e37946e090fd1bf62efe6498b8b029a189c5df50fda1fa28e45e68d1318a634046b689fd1fa52ee687e90331df52efe5b58d431f7134a687e8edb1d4227348198efaa1fb3b6c68783c71b4636ac0a590fd1a52386469050fd979a42943868a391a2643f47c189c90296425c76d90891a1e0f1c6d18dab0b7e37a46be8f8d1d763d6c5df8a6d150631246208c011df63fec5dc8a21144631447e38fc91a763f5c43d8f57152e45cc6b78d1b1ac23afc6f28dfb17c62fb40418fcaa2e73e2c7874d299a1e0f1c6d18dab0b7e37a46948c7f188229ca5dfcd0f078e368c8ab8de51a1e0f1c6d18dab0b7e37a46be8f8d1e222f348568df11b82455c75f8b8b1db6343c1e38da3177e2f348568df11b822e2c6438d0f078e368c6d585bf1bd228e45a28f0f22f23e2c6e38d2b22ca376a5dfd18f19e2))))) (q (q (q (ReplayFast.packedGroup 6 0x32ec8958b631a2628745a08df117be35846904a1d8dea32ec8958b631a26287481c8d4b05d645b46f88bdf1555287637a8cbb16c6287464186f519762d8c70d8bdf1be245b41758d4b182928762c6916d1be22f7c50e8d271ac22fe4879903094e72e945b18a731d7e2f7c6f88b0706e62dac6f284231c6a3e3480d8f1121920f1c6fd8c590cb22f1464b8ae117da107c75e4b079a1e2d8c5398ebf20f63fb48648e35078e368c6fd8de518b22c1a62fcb690dca366c5b18fb31da135c66878aa90db235c2514cc8b1cbd31c683d8ba894e735846904bdf97be0dcc5b58a7297bf2f7c0d18c7097bf3afc5ef8de51a1e40cc0918b570e7a37ec5fa83c7145233345d44aff95fe317c5858f0297bf368c1e3907b1751386e50e8d271e052aae6b08d2096d736cc60f8b6a94e7343c5cf8ebf1bca2d5c5988dfb21920f1a5b5cba51b4636cc1e38c5917522a647044b9586ce343a5cbc8551a1d2b7e49c8d0e974b0a5c6874b9f8892343a819c0dd1a1d3b064d28d0e97bb053c68750a58e1e343e68783c71b4636ac2df8de9214a393c5ee4ded9e22427a7d8c88f15ae3ec286ac2a51196154486a8aea965b43445928fa09f5732045e04b6996d20f1c6d18dab0b7e37a46be8f8d1f562cb47888ae0965b2cb45a18ded1d8240cc6408b69078e368c6d585bf1bd235f45cf8ba515be2e5c5ca8f0f1fda34845b58f8b1ac22f044fb8da71cc22ffc66184b31bca29cc0f18aab1c36393a6f6cfab16d20f1c6d18dab0b7e37a46be8f8d1e222b8459690331902325c683cb43032a37d457d83051a0d40ce5d28b9f21822cb45a48c971f562da41e38da31b5616fc6f48d7d1f1a3c3c7f68f111f162b845a18b6b1c9e40cc57d8ded1556371c5c68bdf18c235626f6cb9f174a37b46194b6b9f562da41e38da31b5616fc6f48d7d1f1a3c445708b6b165b2da41e38da31b5616fc6f48b2d1e1e393c7c54a7396d20f1c6d18dab0b7e37a42118a72965b2cb47d58b69078e368c6d585bf1bd235f47c68b9f174a30cc4d28f0f1fda3c446908f8b15c2386454291971f562da41e38da31b5616fc6f48d7d1f1a3c445708afb1e1e3e2c6b78d211c322cb464b8a451db637ac76084a5228e0c1423d8e990026340c8868c971f562da41e38da31b5616fc6f48d7d1f1a3c445708afb1d820c147878a451bd612948a3847b1d32280467986dd1e6a2c445878eb31fda28845118ebf173e2e94619829715be108c6f290491bf61d8475c8ccb1d1a31645af4eb9974a2e7c75c90c0a21b371c59f910d167e2da41e38da31b5616fc68b9113189944366f2910d21b640e2886cb9f174a30cc4d290c1221a43fc6278f18a32f40545a88bed1112465c5428c9716d20f1c6d18dab0b7e37a45cf8ba51866269476a8dc7084631148ae8de514ce32748808aab071a3af28cbd19721813b565b483c71b46318459f8c831daa40e444090db1bc93b566428afb192e2e945cf86e71a063b547e68f0700262c6c470914ca1b7330c0f18aab0e7a436a596cd611a413b6e5b483c71b4636ac2df8de91afa2e7c5d28c331fda3b6c69051098cfa44226dfc19515e241fc0058a011b7e2cb48bf5191a32239b2626cc4d1a6d3eae7878f8b16d20f1c6d18dab0b7e37a47278b69078e368c6d585bf1bd235f47c68fab17da32148888c5d1a4235847878f8b1fda326c64b865905de37946e38c611d9a3c3c7c58b69078e368c6d585bf1bd235f47f682ef1b8e31846908d610cb237947c68fab17da32148888c5d202a2a1c5cf8ba5186626945cd8b97172a11948a091351876165c81e4ecd9c3231fc59e8ecd1c062f0c7ca4fab9e1e3e2c6b78b69078e368c6d585bf1bd235f47f682ef17a2371c63d8faaa223444475f8d611a4144465b483c71b4636ac2df8de91afa3fb45b483c71bf6368c6d585bf1bd23c3c7c591111c9d2a465488c3ea22344441778b69078e368c6d585bf1bd23c3c7c58dc71ade288c77d8fab17a13bee32c8d21183e28cc5b483c71b4636ac2df8de91afa405452d8f8d17da2d447878f8b1ade34dc77d8c611ac2379464d8ba515fa451470c8c7f178634ac1b28f1b1e6232927d5cc7f1f552f0e5d28b9f110215845e14f1b990a2e945cf8e031daa002c58d8dbea2230bbc5b483c71b4636ac2df8de91e1e3e2c6e38a231a42196460f8a331afa3e3463d8bd116a240545f68e4f15fa35845b483c71b463794642817b18f631846d58ba5173e451470c8b3d2222380c76a800b16362f025e1caab178643028a2c129150e2e7c5d28c33052e26943878adf228211948998c2f188e45140ec8e8c9bdb3d845af4eb99d720b6c5af4eb9973e2e946198d7516bd2f0e5e18a8916d20f1c6d18dab0b7e37a46be8f8d1d762e7c5d28c3310aa2ab45af88a318a228d46eb837302f23ad2819cbc3173e2e94619885515122ab45af88a318a228d44f98dd6989b2e7c5d28c33134a44348304efb96d20f1c6d18b9f174a30cc4d28b3d1682463c555910120c1427e84f8ae0a32f44347235101974a2e7c410910097872e945cf85e70d5e3c6275ac9cd15c239ec7aa8ab91d6a2c2c5e14d9d988e2a447618a671b39449e74b8ddd1572449c76150db973e2e946198855155a2a4c86d8dd7159244060f08f18a21b2e7c5d290c1220244327d5cd37231e38861f69162981736ac2df8de91ade) (ReplayFast.packedGroup 6 0x2aac52890c9200629aa5efcaab17be36046a98d8d139a28cc76e88fd188235446b78d1b23122ac41b99137153e103c8648a87155644dc2078b8d168a320487a8c81168a2aac4e68a1314222b7456d8dfb05d63b0c5cc8c7317823e846e48b25175543d62ab858d165e3a944c48d60950f2a1c47e8a3318823b7417790f4950f2a1c70c905f1d8e0bac6a58bb305de2732763cec705de371a543c8fd150e312c80184e322d23e9c2bc8bda9ac33e6c7c74dfb881e2e345978ea50b9226246b18f0c9d87320420788b31a86369c5b6856f1cc12f7e6c689cd14661a8c5ef850707123bc45d48aad153e0dcc8c44a1f955a2a7c1b9918897bf46246c686a3198e27345558a87155239446eb8aa517be2ea477890258cb640926a9c9cd1556401c6a98d8d11fa273480382ef1b1a28cc5438c41143e3b0c2388805120a276c6fd8ef11b562ea454e8a99156e35846918e57202636ca761c9cd146636346208a87143e401c7618a1520be35f480a4d539b024624511902ca02734845558b8d029a0a948098b411aa6398c45950139c6a405272bcc1f18a6395a6b0c65913993b1e68286591a452e1e5558b86942b27347618a15146631045438a1f05de3b1c71a90149a432aac3a49136a15f0dcc51a4ec7968a2b7456d8aab18c244dc40b8abf0dce380c0058fa121a22c946e48ec697132d141a18b8922621b9c7018d4b00160bac7d08ea5177642bc7864a15950e287c5198c41142a31fc80a82ef1c69285682f8d7d2029287e5198a1f0e4a2f6a6fdc5bf1bd237ec50a8e191a4137ee2df8de91afa27345e89014942b35f47c68c9b18fe3c3c7888f8b213e371a5c3c269226d31063cc90849c433c3c7c58d6f1a4230ec63f8e211c32450480a4d0f9556060c89b51059896386488250b79a4242dc70c4e1d971a05346bf8b2e98b727340318e1d18b52f163258e349a77401c5f780231715429655591371f6615bc5934abf84d23e4a5b4c1e110423bc285bd0b714c22b8285bcf8d1e2129865428a61202a119485b4a6187da2f4461d8fa89fe73fcc5704a91a0be41846064ec19d822a426cecec11b39449e760912695bf2b7c5304bef96d22fba5eacadf17a9299e7608a66972f2e5c55f5133a14a44ca723cec11c8d34ce5cb8d32972b2e5469d51a9972e46a2830cec120c136065b48d80974b2e945e250e3a1c6343a657cec1195d43fe76090fe9e9b3b047a6504795be411a535cec114d5362e6c58d0ea2d345a46874a2b9456343a867d0cf1a1d44a65d29128a1b32e9486c4a35946a343a7b0cf611a1d35d66ba8d0e98433084687502da05a343a8a7cb97229d2d5e5ab8d0ea1ef2e9487b51a3a346343a5eecbdd1881457e5b4915ea1af2e5c86b50199d8240628a1cb692285450676091409cfb429473e515d9d824572801cb69200539465cb8e509d1b2e9474650a99d8242a285bcec1216d41be8378d0ea10b429484250eda1da343a855d0ab1a1d421e8438d0e9a932b7c6a44a6f94de2e1c0a3829b1429337e5b48cde9f8b3f146875025a04a343a75fcdfb1d7d333e7608cce9b9b3b046e64ed196d23b42769cb691da53c365b48f0c9d9f2da47674f0b96d23c2a7b8cb691ee1335e66b8ebe9bcb37946b04e3996d238e25cfcb9f2025405e56f90169de73bcc6874ee59dca343a6cbcb691b2d34e65cb8d389b072f746c14b31973e2cc2565cadf15953abe5d28eae98032f746004fa99d823ea27d3cec11f4d3a0e5ca8e829f4b3b047d24fa39d823e8a5facb9f09c938265d28e089b432b7c6d04c1995be306272bcba51cad38ee5d28e3a9ba32e546e84e43972e390a6ebcb971bad40ce8198bf49cab2e5c72a4bdba14a2f6a5f5cb6917d6203a715cba51b56348c6d98e2b183e0d748328ac51c5d2ad65cb8e431caa32cc6618ab51ce9445e60a9116a32f2e5c54483c110423952619ca2314762a7a6acc4952311313e5b48d0f19962fbc5c58023189d2c1e5b48b8117123c2a818cda317960f1c2b68d8ca2f73f348bd50519a1e35847c18d8d2316349c1e38c2120a13e1e5c68f869cc7340c7028e1b89be386a564c4c91cd935965cb8dd715923592616cba5185e30b47044b6f96d217ac3598b6e9473429451c4ebf9d7e35826cccb6920061e9c6f84ff596d22d0c57d8c61048a31fc7fa881715da3a4c36e8a011fee39fc6cc4d619ac2348281fcd0f18962a4c81f51519d8241840f0882122a13bc65b4916f1de2344a8a8cbdd188212545508eee95c72b8c5d391509e5b3cb43588e62a1373b0484d515196d237c48a88cdb1c71354e6a98b2ea1e7035c2e28e68a1eb320c71a90149a4f2da46cb8d2716d2365c55e90f52181349e6db8ba11a2530565258a511fe5386e69e8aef1af12f265a0834317223184175858d1a963e546338c6d1e8e26cc5e44aab97422e9c5934cb99a1e32e48168d2c9dbb343c519898118363b72761cec109c63b0a5efcb69173e28ec6c0901306e641f250ec8a3231143d65d38d129b9332147e68b8d1b913bc671c8a979716336a710cd1b0b7e31fc63d8e191c4234da882ca97220930c66878ab10bc22a7c6128a35186231546878b970bc23b946eb8fdf0a0e3bc250bcd0f2066048c8d18c3d034638dc50b85e114763fec5b98cbb21e929ce5858b091e052a7e5cf8a9e98bf317c8958b631a2632ec37a8a730dea)) (q (ReplayFast.packedGroup 6 0x14d43138fce9f7b189c6b18fbd0b1a3d6470b9189226e068c7f2911f179632ec47487911b7a368456f8237056640545e29032985b36cc4948559095630b471d8acb18322f54521824915b203d47d28cb514ee29d42998bf51462295a715ccad1c5629146f485bf1b5632b48678db31b722af47c78aab21ea360452a8edd20ce1bd489b89891b36351485c4e2b9b1a306c8c44cad9b72432452290b12346417c8018fbf157a2acc5608f8f2192291485891a320be400c6c68aab21ea360452a8edd20ce2ea46f485bf195a46245e3898921720bac4598da71b3632ec7154fbf9b1a36e45d4906523122f1c5518a5519162aac87a8d811dba419c65687ed1f7e117c53e8fb31e662ccc7b28d431ed23f9485c8af716ee1f4c891909094ab401c61091889b7336e451d852d153e2ac48c44db9949629446dc8a5514a642c47fd8fef094e38d287ace6b148a42c48d1905f21ea2ab439e90751aca375c0f08ef117522cc468e8fef188a38d2858ca451bd216fc6d58aab231244dc85890ad1562068c82f8c8316ae42b45559137168241b48568b4119062aac89b8d4b192e2dd2836c2eb20da37ec3734b579b0243d439e8b57152635947e28bab1b66375c61e8ef10f4e2ea46c68b311fde2dcc37a85511b9614d47b98b61216623145938be1179541b65a0890920da2dec5164dfd955a2a4c0838dd6948b29146be8fec948b39ac5558a451b0243d45568b310e7a2ea46fe8d2d17563bc469c8e4e9bfb2aac89b4a459cd629142118dc716822aac89b8dfd0dce352c1758dfa9bfb39ac52284231b8e2d045c38dfd192e3e52522d00718424622787cf8d16a23c447878a45228e37aa524ca49149e3f52578d019181938ae37a8dab1a4638ac6d989cd1092377474b8fc5178a40d2834c821199d32e637a8a28945f28bc7fd4e09983e072462c8e0897b72b8c6b64b759f2a2dd47cc4ec995b62b747644bbf895a366a54aca951f19334e1b98da3078e2aac66990d9211240b48328db319862efc6c050b1a16242b254aca951af93b4e44085611b2e37c27d3c9051de12ece0f18df0953739fc7b84d6f9ade39aa54ad1791bd139ee6d98de4961f2bec3388ae6a027141c8094e95892a2a3c6184e51955a17847284c1b9562315432d8ef2a253368c1e38cbb095a165c89450ab983642aa74cce9916663a525efcbdf15c1422662890ae9623178486f8aad1bad2cee32c8ae098c7318c5c88b3aa2b31a7c1648e9896b735b46038b5b1f0942ce54490b2a1932aac8644bf9911e42ca5b6cedd1d7943de6cc8f9b9f062da457150b1a162468c5c38aab226e3e2e63f8b45171a3e2c63f8b4505d6352c64b8f949f1737ec75286e716f63e4a8d1caab234638d47c58fef219227345178f8d1d7642c45a28a81215a419c6408edd1f3627345a28b4905d63b0c8388c730b223d1c57d8e3c96d72d145a483af0b922cbc1758ec318e63d1a7c5cf8b1902401c61091889f1742c45a28aab231244dc8568edd171a3e2c65d8b6b1d4a37ec5bb85351ae52dae4598d431d86369c6458d730ade3b427c5d0b1215a3b7455591371f16468c6e38de90b7e36ac5a28b8d1f3642b455591370db242c46a18ec3191e322c6d98b6b1da2307c87b90789f373a945978dfb1312155c7cd8b26a25336348948db2a347108c8c48aab0c96129c6668c5b21922aac89b90b1215a468c5d58edd187a2e2c5b64d339bd62fa2858d0b10cb22aac6c08d3317522fe47c691591e222b8271ece3d16222c3c84450b1a2b227348588f8d145e3aec73d8aab1b0234cc39e8aad175243d454a8d651de22eac8c44e7b9cf638f655c8b0b16124222858cd3317522aac6c08bf9a1ea372c556873d1a7246245d58ef09a3b33347f78c011c6934ce5558d8122b22cc46668d33166227345258a511b7229545298d1d0b2239ea68ecd1d16162c245fc90b11c7934ce2c88ae0a2b32aac6c091591a662a6c54c8bb322b234cc60a8d7d1bd216fc6d58aab1b023b4c7d34bb39b1a2ecc5ed800b197227348348af11a392ece5d990069a6746245d48aab2192360487a8a810e7a32e483391a3175642b461e90651de232046998c81139a419c5a18dbf1c1e3b1a699cd8d0a0e34cc56a8da50dca44e47dc4da5939a2bc48348ec6a2b32aac6c08cb91f4e45644e691191d8e44746d28b43193632047698d8d20021cf45568aab13ee369c8c491370346285c54f5001a0022f025b9cc8f0dea2dca50acdc70b7e37a2809c3891de1395e27e90df1bad2ece27e8bb297b732045a18c9b20022f027d3d007184246225d9c63321be3062769cc8121ea2aac6fa89f71732369c76986d5172642645d991889da73b4c5559189226e468c6ba856f187a36cc37a8bfe976735d46d94ec79d8e43d45d591889d8f3b1c81a5139997a2dcc65d8c1899732aac6c0852d166232e45558d81166243d489c8135016e40d47638bab231144e66408aab1b022cc48338b431782002c36a8d8f22722aac6c090f51756462289cd0651c62325c89c4cb99972401a763cba90e7a2ab487a8ef11a72372a5d5cc55234544e657d91389f173e2c78750f582464622543cd230b7d354632c8b4c9883427c2118f111a463e342df8de91af942463f68b8d1dba42446b98b270a6a117c6b14edd9556103c89b4a299c061b946a58aab14523b4c6cd91369aa7) (ReplayFast.packedGroup 6 0x97c82f8d7d21dd29165d490e31de229147874e079b660a94703502b9ade4324540900718a22ac45558ba9172e36045a08d0f173a45b445990e31aea3f14654879d1c0e36cc8c78d3b17de3bcc5c54e1b9ade401c6d5918f0b7e2a1469d8c4714ce313c6f48d7d182d381e46583b90aa2381a5cbcaad143a46a45cb8ef097b32aac4e691471682360450e90892311451e26f8d0f1556451a5a8d0071a1e2aac52584df16a2451e69e8817226d2d464e68aab1682360450e90892311292e5288a4b16a22f648a34a299a1e2e746418a28973b35bc7358d8d21c6318468d90f515562e7470d8d8d173a40ac87190df20be36345ce902b21be17845568cc70f4e462454990251bae2a9c7a687a71526453c6628aab21c62e7489b90f51bd216fc6918dab17d2320c2f08e5115e2435c5d484ff0f722f2c82388a119763cec0d791789e9b372c57f8ba91de23d346dd824909c63fca70dcd81171a2d0470d8b41173a438c87a8de90b7e348c68282eb1a9635246e58af118f6325c7ca4e1b9afa393c6438e1b1ade2d0487a90191a92348c2df8d3718f6325c7ca4e1b9c32348c682814d0b1a22cc7028f0f1a56386c633917a990f2d045c68c6115561b9c6a58fcd05d63a9459781671e0e44dc64389891e1935266a48aab1a262a047978f0e9a93406c5d44aff973e28ec7f750df9cd636346be8e4f17be39445d44b9da1c62aac5c38abd17d23602815d02b167e318487a8aab173a40ac59f90e321ea2fa464190391f2a19f469185bf1bd235f47874b9d9b022e346738c671a563e5433e8d230b7e37a46be8f0e97d339ac2f08be8a05739ac59f90e315561b9c6a582eb205635bc8718d1b21ea2aac6618b871a1e457c5ce502ba0563a8486f8d8119062fa286fce6b1a960bac59f90e3155640ac7508d81155a437c7358aab167e352c1758ea11b0240ac68180131c061b943738fcd15f6318487a917919762bfc6b78b3f21c6346c87a8d49202e327470c91091a452bfe5d48e511c9e37a42df91891b56348c81291290b2e419483c89cd15fe321c8904be9955a437a5cecd811a46401c2f08dfd1c31437e80390df143a375c6fe8a8920be393a815caab196617848158d80a1c731845558b49167a31fc8718abd173a1b9c7018fcd00161b945e08c9d17d22bec6fa8f071b1a2e4c5c6918922f236048128cbb0bc235248324be998fe2cf45ce8e0300163e845e08b25193a352c17586e5022e1b9c8718abd15562fa46c68f8b1a0a36048c491790bc2409465d8d491cba419458f8b931c613e2e7358b3d18fe438c55e8b9d17d2363487a8aab1a4616fc6f48d7d1c9e2f7c5d48e511b023e2c89b4bdfa22e30545ef4e519ca23d1a5f4ce6b1c06002c7d08bc1164a32746a582eb21ea2aac5148cb922da1d746f28d231b0236cc2df90871bd2361c5f48d7d1c9e2b846f58a3702f242125ced0e3157a31fc59e8c971f293d1e8098ef118364622673cafb0ce23d1c673502598aa409255ecaab121244da871ce6b21c62af45ce90072312314487a8aab156245946c08a1d215e27347c98d0f1a4616fc6f48d7d1c9e445c8d48cdb1c4d3e4e8c4900718a22aac8b28d81143a42bc4e6902d195235d48718b93173a44dc63f8b3d1692318487a8f930dce0d947018d4b1a063f3457a907f1e0638fc798800b08663b2c5808b031e123e840b38c93194a36cc27f8ca31bca2df464b8d789f272aac89b8c7f167a325c5ba5165a1c62e4c5ce8aab226e31fc59e8b8722ca3e4c69584ff16f63a941758b991e8637746528fa0a1c72c9c555913718fe2cf48718d81171a2e1c4c48ea505d6352c64b8b74a1c746245588b27155644dc8038c5121ea28748168d75215e32a43ce89f3139a438c8329117223a35f46e58db31bd22a245fc85bf1bae2f2c69190df09f222846878d8d0aa222bc1dc8cb71ace399a514c4ad145145e655591371ae6397c2b78c8b164d2846555913723121ee45088e0922f128467358de91b8e288c5088a8f1ab244fc51d8c30972f438c3578b9695332a6454e8c1f001e3aba753d07105d533366668fef1c6a42c65418c49032242c2877ce091fd9391655591371afe2e340a68e45164e322c877814d0dca14d46a18de31dee3a9c5bc8e66a1df35cc5be8b771d4e16344598ef721dd2bc6578905ea2f336cc8bc4e47820e391a70acdb3150e4192646cc8d1c292a1e0f090ce94273f546d183c721ea2a1c5094fd5942636ac2df4a13949a37a46be4a4d949a284c5238fd49ffb3ff42df8e371b460f1c87a8d229ffb29246f48d7c9c6f3ff471b4a4994222922723caad1526391c6fe8e5503b22b5c8718ef09b7327cc81691889f132ab42f08dd6a28f451c7c450b185b6360a52ace6b21fe28bc82f8dc6945f3e3475d8c49150646247b082db139a29246008a2e948b35f46e590ff20bd43d655590f51b02291476e8a54948b29146f485bf1b5642c40f78bcb19662aac87a8d811b722aac87a8d81171a350c2d5858d234629146f485bf1b5642c40f78bcb0806363455590991da222bc84086f5215936e675380cb226d468e8588a451bd216fc6d58db323120b046ba50b1948a42c48d1905f1bd216fc6d58db9175232b47158ef11f7e30b46dc8a551c5641946458fbf17523bc46568aab21ea360476e9067148a42c48d1905f1bd216fc6d58da31f7a))) (q (q (ReplayFast.packedGroup 6 0x41ec51d8373173d439e8bc8aab21ce45e48c485971a1e29246be8e351bd235642df8d7519e129267358aa71b1a343c5248f0f139a28ec1b991291d2a36ac50a50e79b022e340a690e7226e3b0c7a0cc81168a45e45c6814d21ce0bac5cc8bc11f422c947a0858d1afe2d245538c7319ce372472e51799afe32045538d8d155645e437285351bc644dc8c48c971cde0b646e591171c8a360481290651726322c7188ef70b9239b26e5caab1afe32048bc91370dca378c64b8e6f1142343c6be8e351b9637a42df8dab17962a9c5558e45206236046ac90b2954f39ac7218d0f21ea2aac5538ffd1b8e38d46f4905f1f1a16fc6408ebb1b56348c6bf9179226e1b940038f731bc62e644628df51b8a325c4658a4d1cde39b416c88a1062e38f45e58e75193a39f27fecd6f21ea3ff46918e431a3638646408c409ffb325c4658d7f1ffa2a9c6658aab226e462451190911b02356451a8d75187a3154758907f018e378c7b990a4a0ff39bc73682d90d020a9418b8a7320fe36cc8058da89ffb46246b78c971c86346c87a8ffd192e2a9c5558d7f119642446c08aa920e2316c00390a49ffb3ff45098d230b7e38646f48c811afa3e348618ebb17f63fec1068eb4a14b42946b950919afe2aac89b8aa7171a42447f890a4955335fc5478d59155230046178c3b1f8a45e46549190954f35bc7218d1b21ea12b46918e19190231027fccafb060a2b9a620ce6b21ea348c2df8de91afa343c6e38c9721862fec6208fec97f72bec5a183051ff22fea861c7d7032a1d74861909e9c9b2e345a287ed1c99390e7358d0f21ea2aac7218d811dba2a9c62c8b77095a39ec69185bf1bd235f46e3906f193a4574843909b209e427a837cc971d7a426c84f4c5998b22a9c87a906f192e372c7c68aab1c86360455387ed1dba2e347198c97210e37b464e8b6c9c672fb484d909f168e107c719506f9cf62dde5538aab1c86360476e8b8d226e42448528b771a8642e273dc6f5095a39ea62cce6b1a1e371284dcf8d1e212a9e8c490f5154e35f46f485bf1a4636ac6c68d0f1c6a3114545909b1556390c6c08dcb1c8a043c894859720f636cc5d48c5920de3bc2553cd8d1556390c6c08edd1e1e2a9c60a8a331556390c6c08b471dba3a841758cf9161e22cc6d3858d2006432459190631b922c7c6348c731ac644dc730856f160928ce64b8bf6982b363455390032192305478789cd15c228cc47e8a23153e2ac48c44aa79e1e36345538d8d14a2354c6dd8ba920ea3bc460d9188954f27346c59014a0eb39ac68790a91b89390e7358d0f21ea390c6bf8d230b7e37a46e38a6d1afa3e3475d8a131ffa329c83a8cc3188a30047fd8a3b207e2a9c7d28b6920362ea2721d1891cd6329c68790751c862da45d48c25145628ec68e8fef1ab238d2515ce6b1a1e390c5b48ba9184a2aac89b8ca720ea43d45158d7d1c6a372c6f48d5917ba16fc5fc8d1d143e30346d58d23196631f45e588a1229528ae80d8ba8984b2ab46178c451c6a3fbc51d8373215e0e1454f4e439cd62aac89b90f51a1e390c6228dc71bd216fc6918dc521ae36ac5e588a109f238d461d8fed229744a48bc8c972295456657d91589c8739ac6538d0f20ea312c87a8fa51c8621d42f091691b1a2a9c6f485bf1b56348c73584ad1196329c68790751f5232747d28c4b155a30945158aab226e21d44f981d922d239546ac8aa50336371c71a8dc51de62a4466787b919ea3bc455a86e517520c5c6f18aeb222d39565568e551aea28d444d8ad71b6631546e58fe91dde435488b4aa79cd6343c6e38e4f1ab2269c6c14e439cd630945568ca71a1e41d46eb8e431ab22a9c5528ad71c6a371457f889b175240fc77880891de52a066d380129f632ab472a8dd71f623e92687ce6b21ea343c69185bf1bd2393c5a08a809c17382c7644b419ade27345558b411b02438c68d90f51a1e348c70c8de5173a46241b99137205a325c40b900719062af47cb8e0319723ecc62f8db3150e337a540ca81157a2dfa540cd6f1502380c87a8d0f1a4616fc8718d1b1c322aac5a08d811bd235f488b8ba916d2418469b8c7b1bca2e745bf8cb91f663852540cd6f21ea343c69185bf21c6346c70c8aab168236046f48d7d222e2ea45b490611a6e31ec8648a8109fe325c7cb4b4196822e1c5ce916d05d6352c5558d1517722d045c38b9d22da0bac6a58c83192e3e525dccb7f192e2ee489b4b7f9ade438c68d90f51a1e348c70c9007188e2a142df8de91afa445c8648d3b189e299c60b4d159cd643d46878d230b7e37a47274d0f973a2aac6878d1516fe28a48038a1d231237f44f9902c9a2b36045a0916d1a2a2dfc64b8a29200e2d446878aab1f2a451c6338c6d1b96445c5d48e4716a2372c88b8c8716fe28a48038d0f173a31845c6916d14fa339c17590650046449a723cd81143a391a643caa323112dfe7358b5121c6417c7274a29973a232c6878aab190612b45149179226e1b946f18c9716fd2d465ce88cb1a1e2aac5a88c83095a28a48bc91370dca378c64b8b7e96a3343c555900716a2321c6c08a1d1496273484491889497401c5558d0f16a2321c6c08b9714962ea25bfcf9716fe39a25a8d18921c62d44864900717522f6470d8aab172e36045a08d0f173a45b44598a812056381c80390c921c6291486784271a76) (ReplayFast.packedGroup 6 0x36ac2df8ec916862bec09a8d8f001630247b685db101a31a464090c11bd245ac7278bb718153b266d18d1b1b5616fc6f48d7d1f1a37b25b3cb651a862d9c6d18ec91ee62d946f18dab0b7e2cdc6c389cd19862b745a48c8119f6108c5118aa51bca32ec72f8c7317ce2b245a18afb0d023d9a564cc971592427a67dcda319023b2467d8b651fc636ac2df8b371b0e27345a4909f16862bec6c78df51ede327470f90ab17d92d9e6cb912b084612546f28b671be1363e6d18afb16862d246c78fe3176e2c3c7b78de50816192c5ed4b399c722e9c59c8cda9977343c65d8597174a2fb268dd0971986346c59e8c7f1a56380c693517b8d0245ea84bcda31cd636ac2df90971fea28bc6f48e4e9feb425c6d18dab0b7e3fd46f48d7c945f368c6d585bf145e368c4e684231bca17145a1917d039a33ec7358ca11812176c89f4a2f9bd235f481a4ff59f1a37b2742c7b900de3a125d2cba51d7d2a3e5478aad1dc92e266cb912aa12f2d2484b8afb16862e246308c7f1fea091409a8b651c063f8c7b38b751ede28ba84bcd1b1b4636ac2df8de91a4e273484b8e6b1a1e393c6be8c7f139a28ec5448bf919ae2ae463f8b3d165a002c36a8e032262457c596800b1b86380c36a873918fe2cf46308b4917062e1473f8167192e3a7c5778f98a2bf457c6cb8ddb192e2dd255ccec9157233ec0bc90d1193a42145e88d32a12f425c55190af18aa325c63f8b3d1c0644c45ba8f7117422ecc59c916e97672ecc6db4a2f97023dc25c4ce6b1b4636ac2df8de91b8d349e0058b65165b31fc59e8b2ca12f31fc59e8b49212e349c6cb8d6d1be22d745c4509798c2348c6b68ae3171a078c69586e71a963f3478382eb212d348e6308b9113be4454695917b0dcd346e6d18e6b1b5616fc6f48dc6a1eb31fc5c44fd59b463f5271bce371b47368c687c3c71cd6343c87a8d1b1a4616fc6f48a2f1b8d346e68d90071a1e2aac6288d81143a296c5d491171c6a31245478d1d211246225d4ce6b1a36401c5558c511b02343c5d48b971de237145558c511b022ab468d9007143a2a3c6dc8dd694b7273468d9007155631446c08a1d21124622778cd1b200e1abc2f38ef098a3343c6288e3514b643247358a5b1a1e31446e38de90b7e36ac5559137187634840a68b8d139a0b6465782f7018e36545978ea91b8a2d144c4905f164e314c5f28c931b6532be64b8e6ea193445c74b90c905d632bc71c4a5b98a2343c52d8e3520c6432471c8caf1a862d947874caf9cd6314455591371a4205345c68d1b200e343c5978ea9168a26246578cda94b739ac6878c511c6a371c690814d171a346c8038a5b1b8a37747358c511a1e37146e38e35155644dc61d8d21029a2e3468d82d9192e39bc0638d95165e3aa45a2898920be2fbc80d90c89bbb445c6ee8c1721920bac6278b2f168a417a628d189155644dc690814d171a346c8038c4905b628bc6f485bf1b5635d47b08c511b662cbc7548a7f131230045938c5b19263ee63138fb898a322cc7028d1b200e462416d8c51187634840a68a351952325c7364a2f9cd635f468d9007145e393a629cd1b200e314c54c90c917522fbc69d90cf20f130ee61d8aa3231130ee7358d0f1876371468d90072312314465d8c4905b63d847418d8d1cd630ec68d900723120b6c6ba83b91b6636ac2df8de91c9d36366c68fa720f62ea261dce6b197634840a68d1b200e343c61d91891a36401c6288cbb1a1e43b46608e3518920b6c7b08b95199a2f32660ce6b156233046908d1b200e343c5178dc71bd216fc6d58fed14760dcc669911717be2a7c2e28bf7059240c261dcd8d09d60ee461d8ba917e636cc6d585bf1bd235f45178dc6987739ac5559137171a346c6878d13187636f45558d131c72346c803918918a244dc5c682db21622e547418ef119b62b0c4c48fc52172288c7534dbd9b8e36f40058d43165e3aa45a2898917de417a6dece6b1556344c68d8d0f1b8e38d46f485bf1b56368c6d98dbd20ee417c5f78d3b219e2e2a83bcc3b20ee346c803918918a22d146068b4518f239345e085db0eba40d2606cc0d0eae37448778ac520ca29f46368bc10fae1d7481a4c3b9cd62e3468d90071a1e30ec6238c431892371c71a8f0f20be30345a28b2f1c9a0bac6a185db17322d9452ac75d17813e9e68d900713b63e9a669ce6b1a1e346c8038a2f1b8e37a42df8dab21da2ea46698a551de1346e6b78d1b21ea2aac7218aa71b1a35fc70c905f231e348c6be8d591b02462472285971b6612ac65d8e091fd935667358d0f1b8e2a3c6ac8d7d0bc23e248098ba91fde288c57f4d7fa31243d46bf8d230b7e37a45538d8d15563b747358ab11c9e35f472885e1175230cc7f74edd9b023b747358aab226e43d46bf8d230b7e37a46878dc719022d245c68b451d4a37ec1758ec3173231cc5e08fa119ce37245928d569d4b39ac5a28b8d21ea35fc69185bf1bd2393c6be8c81154e1b542ab858d1f422cbc7508ea517be2eec6b04d7f954e36345558d7f21ce39842c69189173e36045b3cb8d029a2d9a730d0e7154e363455591891cc23d045cf8d809cc335fc8c490e719022a9c6c68aab1cc22aac6bf913721ce45e42cb8cbb154e3634687856f164e2e4c7188cbd16d636047288a1118e139867308da7173e36045a288b31c392e7e72885e11752)) (q (ReplayFast.packedGroup 6 0x301e5e38ba11842301c6b690f51d1a344a5d0cba11b2e376a631ca95190a2bf459e8c6318062e047674b91952a321457e8c61167a2e4401391310dce3f347834e7f990a31845d08e7f11021b9c81c4a5994b22a52584cb09152932166428a9496172c2c54aca951fa23b646d18a8b18923c4c7b08ffb18020b6c87f907d14ce008c777507da0fa368a7b0ca951db2368c5458fd118923d84895907d1c16299a6d1cf0f1b462a844e68ed91fa23d845a384231bca35bc2e28beb1d7a3a8409a8b64954336ac2df8aa1139a3b647e88da31ec232846658dab0b7e2a0c2118de51ade17145ad80a5162239ac8c58c791a0d2a866f48e4e97d7301c3a4882917d5368e76c8da31bd92d6e5718b5a9db33c3c76c8aa11fa2350c6c3810700460604705916f1be23cbc6ed4d879db2361c6a18dab0b7e2bec7d48de91c9d361e76c8aa11fa2350c6c38d9d00460604705916f1bb63c3c797cf2f184237926cecd431b3a38944e68d43194e36ac2df8de91afa42da6c3cd431fa2361c6a18d9d1a86329c6d585bf139a37a46be90b71c9d361e0838e0b1be136766ce8d869db336ac2df8de91b8d2a865508d429c17008c0c08e3895432a8454a4e259b5616fc6f48e4e9f53091459f8a851fa2311c6d585bf20c23ea469b8c9d18f605ec7128f9908f6382a550cfd1150a311c5508fd121fe008c71c912a9543299c83e4b7196e23c2a6cecfd11b5616fc6ce8de91af941f67e8907d154244ac6278ed89a87350c5d38d271add2d266108de5167a2d2463089cd211243646618d0f22620a943738d4b1f9a0bac55191671c192a8e5518d131e162c1c0a68b831a61349e7878b3d1fa2273469390891c06330c8984e39952e38e26a1cf0f1ade36ac2df8de91b8e31fc59e8c611b462d247e88ccb1a4e380c6a18f6b22623f5459e8c0722853f566f28fd50cb227327eacfd516ea3f8c5ae8b831702394c5478f669fc737947f18b49139a3dc47b78afb16753a3654486af0bce3bba6ebcf0b14012a265568a890e7a25c46eb4a8f82ce3aaa8a1cc7f2286349a536ca6d14762a3a560cac1158a3a327e8cf0f1b5616fc6f48e4f1fa23a4c6e68a8b1b56425c88289cd147641a48b48c9f1d26273483484231bca28ec6e68a8b1b56425c882916914463f442df8de91afa368c81a8bed08f6362c6ba8aa51976125466189cd084637942e28add15b62bec2648bf71be2463459c8eb321e60b647c24c9f9b2e27342118de50b8a36ac2df8de91afa368c81a8bed08f6362c6ba8cc3092a2fdc6f84b659a862d926bac47b139a108c6f285c5151631146508d831cd635d464f89a70746343c7d184c9193a3a6436e8a0100263cd450d8cf31c0a0b648249022a0d32734749842317123f446d589cd1d2637345459097220a31146f29069199e32748548ab31f45333e6678e931b9a29b46d59097220a27347e88de520d216fc6f48d7d188a13248958aa11dda3cb48018bdd23163f0c81a8a21095a3d5c53d8e751582117c66f4ccf9d2637345458dab212e44144e68fd11bca41a46228fa5199e2ace5368a3b1e5a3bbc6c18ab3134e3b92834c5c5188a36ac2df90691dde44ac83e81e1219e38e4549915121ae343c66d8c9d1a6e335c6478597022a31f48ac8a8117fd3f467498da31bd93bbe550907d1ddd40fe5458c4514da40fc7e88e3701923bb424a8fb09b9b425c6b750b79b5642da549ca931c7237347d481e1152d3a4e7498f0e9b0f3c4c6d585bf15c2361c7aa906a9d2736ac2df8e931f1a273484b8dab0b7e34f457d89cd231e320c59f82451a2e37946ea8aa31ade340c59c8e3f1a562dd46618f711aea42bc5d58d0f187a337c5c98fb89a072a145588d171bca320c6818cc31212078c5d591969a072cfc56e8adb1a561b9c6a58d031e0a0bac009847b1d4245fc6f88b6302461e9c7c44dd5848a2cfc6418d6f22562ce46d18dd51a562dd44ef8beaa31f36ac2df8de91b8d34f66cb8de91742371c6b78a8517122ac46ed88171a7a330c13490af231e37c269ecab1048a2cfc56e8adb1a7a1b9c6a58d031e0a0bac009847b1d4245f48bf8df11bca41440918e569d2737a47274e3f95ba2b6c6d585bf0dce0d946818f051e1638fc009847b1d2632745908b2522c63a1469b4dd5939a091459f8afb15ba2b6c3738d031e0a004c23d917f1baa23841f78bed222a362c70f4d17967e320c68b888108f6382c6954f8d939a36ac2df8de91b8e3e347274d05979234127c6cda31b5616fc6f48d7d1f1a2b847108bd117d9465e6ed8df1232e45ba7cbcb391102137c8018f97234a0b647978d4b086639bc2568f9a9f2f220426f8c831e16408c37382f7095a3e5c5778e6ea27f208489f518fa32e31548024b3b9e222cea7c6cdab0b7e37a46be8f8d1e2144fe0f0916e952b36ac2df8de91c9d425e84b8f0e9b47368c54a4e6ba27e39aa807cda3201d35be6d1918f1add3f567ea90549c6f38dc7ef4fd19c6e3f42687cd0f1d7d36ae6d18daa9b8f371c7354cd79a1e335a6f2cda31bc93fee71b8fd51ff534de69b8d6e9f873f547e14e4f9c9e39aa76cce371faa3b625d3cda31cd636ac2df8de91b8d344e6f88b391f092d8e8118f8316c6344a5d0cba1174e430254dc00b15361b52787cda31b5616fc7878de91af9425e6d189cd212e330c68d8b671b4639ac84b8d1b1942) (q (ReplayFast.packedGroup 5 0x365c55b8c97084628845118de5095a31d47448cdf1582343a6f6cded1b8d37c66e38b091c9e27346f88c9d207e2c246258c451516371c4e68c9d1f4a393c6f88a6d134e44ac24a8d82a07f28ec81f4c9d9b8e2c2454a89cd1c9e37c42118de5193a1714264913f1b32208408381e116c6401420f8793095a37dc63a8e7519aa16ac11388c519b63dc46d38b6f177d393e6d585bf1bd232147274c9d9bda371a642ca591b8e2c246d585bf1bd235f46428c9d22ba4052642ca95190a2e3457e8b37168e19c45878a01039a3fdc6ca8ea11d562e0c5b84b379bda371a545cdc715162c22622cdc7188a2c226e3cf0f1b5616fc6e38a951612296459b82451b5616fc6f48d7d1c9e318486b8ae320c22c2454a8c8518c2435c6f88b39166e091459f8e0b21ee365c20f8b1d1ff2320c6918dd6a0c3418469b817b163a3e0c53590149b8f37a46e350d7952a2c246308dab0b7e37a47278b37048a2cfc57e90d716122a541228b3f15fa041c89f90f703c22084182841f163a3fe4802904d1bad435e83090d71a6e335c63d817b05921a7c61b4dd7902e375a630ca95161236ac2df8de91c9e2cdc1228b3f18c22bf46858dc90ce22bb450086e715ce3e6464e8c7b22c634da59bca59161227346d585bf166e28ec6f48d7d1c9e2a14788901515c2325c32c9141226629846f28c4702f2365c7698f971a0a43da542ca59161227346d585bf1bd235f47278a85166e28ec788901515c204a489986591d8228e40bc8de51a6e2d8c6f8856102f63e1a87bd0f716113b4e5848e0b1da6365c6468f969897312c584cf0f161235bc4e68c39152a37b405b8b43176e171436e8fd919d62a546348c6b230930e62118de499d72a5405b8bb719d630e26f6cdab0b7e2cdc6f64b09952a2c245858a731b5616fc74b8ec51ade2cf463f8b911bca2f1c40b8b5b139a2ab439e8b4d22622e246108d710246315469c900497132ab45c48971151246a43578eee96b72d6c54a89cd1b5616fc59b9131016e35425adcb5b152a31846e486e7157d2d6e5ad8df11842365a5e3cc85152a2e446f28c7f167a31844e68bc7180e348c6b68d1315621cf46b8812318aa34e48b78e391bb5344e6898dc903c643d2762cde91c9d3a5e6d585bf1bd2371a539ca731d2e3b147af86e7174e403c63f8b3d14de318c64b8b74a01f2a548079118a2632cf448491311c06002c7d54b4d952a36ac2df8b37016e19645a64b91952a321463f8b3d18c22bf45c88e290dce3f348bd8f0711c238325c8cc85152a2e4463f8b3d18c22bf44e68bc7153635b41b98e7f205a2d2452a8f829cff2cf473f8ba11e16220487ac6e72261) (ReplayFast.packedGroup 1 0x3c3c6228a8b161229646d585bf152a299c6f48d7d20292a565848a951be2393c57e89cd1b3243dc6f683051612371c54a841f1c16)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x10000000000002000040040040100000000040440000020040400000401000200 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10000000000002000040040040100000000040440000020040400000401000200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have b12 : plus l z d 12 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 12 = true ↔ _s 11 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 11 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j11.mp) (eq.mp a))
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
    exact Bool.eq_false_iff.mpr (fun a => (j13.mp) (eq.mp a))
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
  have b57 : plus l z d 57 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 57 = true ↔ _s 56 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j12.mp) (eq.mp a))
  have b76 : plus l z d 76 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 76 = true ↔ _s 11 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 11 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j10.mp) (eq.mp a))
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
  have b128 : plus l z d 128 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 128 = true ↔ _s 63 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 63 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j14.mp) (eq.mp a))
  exact peel_all [9,24,34,58,66,77,102,106,114,152,162,174,186,205,256] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b12,b17,b29,b33,b38,b51,b53,b57,b76,b81,b87,b93,b102,b128]) rfl
