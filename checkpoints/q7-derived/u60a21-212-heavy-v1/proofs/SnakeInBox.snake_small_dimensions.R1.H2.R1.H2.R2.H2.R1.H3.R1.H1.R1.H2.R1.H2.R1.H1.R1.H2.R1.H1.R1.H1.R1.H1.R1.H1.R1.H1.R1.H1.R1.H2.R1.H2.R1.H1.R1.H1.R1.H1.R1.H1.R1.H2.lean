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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 643)) (leaf 45631544647683)) (.fork (leaf 444985893593) (leaf 120406925860891))) (.fork (.fork (leaf 42817151055) (leaf 85221614641283)) (.fork (leaf 141302345244833) (leaf 4588003)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 55089711)) (leaf 132506789159081)) (.fork (leaf 4522497) (leaf 455858856691))) (.fork (.fork (leaf 4391269) (leaf 141303956119745)) (.fork (leaf 4506061) (leaf 136903762043093))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 51129505521691)) (leaf 85214231765019)) (.fork (leaf 70926889607261) (leaf 140204578791547))) (.fork (.fork (leaf 57285435) (leaf 66528440164439)) (.fork (leaf 4227373) (leaf 127008828350631)))) (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 4522465)) (.fork (leaf 136901614297269) (leaf 931005867666333557035696324664))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 1193447346517305449837751713954)) (.fork (leaf 4555247) (leaf 1049843277800703140339202981928))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(monoC true 13 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 25 9 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 54843921)) (leaf 436126442177)) (.fork (leaf 99515801968661) (leaf 827006209981051255601953849358))) (.fork (.fork (leaf 4260137) (leaf 452771472107)) (.fork (leaf 57449295) (leaf 44531361898505)))) (.fork (.fork (.fork (leaf 440421933773) (leaf 455590388467)) (.fork (leaf 631) (leaf 4309289))) (.fork (.fork (leaf 18143082831881) (leaf 136904835899593)) (.fork (leaf 4210987) (leaf 85221748859011))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 871577492225609516479219892256)) (leaf 1054795642494563965795006758954)) (.fork (leaf 113809185431687) (leaf 26941189365801))) (.fork (.fork (leaf 123708011454609) (leaf 133606032564323)) (.fork (leaf 5014110) (leaf 123709085556937)))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 57269049)) (.fork (leaf 4555201) (leaf 51132727140421))) (.fork (.fork (leaf 51407077454) (leaf 4456929)) (.fork (leaf 4407783) (leaf 141304358904033))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 4506057)) (leaf 130304007577645)) (.fork (leaf 55528894341157) (leaf 141304358985967))) (.fork (.fork (leaf 67626072629275) (leaf 48185458718)) (.fork (leaf 100615985488007) (leaf 911196409186092210183895384112)))) (.fork (.fork (.fork (leaf 4276519) (leaf 4391287)) (.fork (leaf 448207512287) (leaf 4407683))) (.fork (.fork (leaf 109411004637315) (leaf 54483429)) (.fork (leaf 4497955) (leaf 53331750395921))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 4407695)) (leaf 653673446877058986333161201670)) (.fork (leaf 57105189) (leaf 123709890863261))) (.fork (.fork (leaf 100616656707719) (leaf 138005152948451)) (.fork (leaf 114912724033613) (leaf 4374835)))) (.fork (.fork (.fork (leaf 452503003883) (leaf 4309293)) (.fork (leaf 935920755438411884356153589818) (leaf 132506789388489))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 64328208916533)) (.fork (leaf 443509318355) (leaf 23641312026627))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 11 22 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12, 20, 36, 68] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1030024147065341137164166103072) (leaf 135805726941411)) (leaf 461765157637)) (.fork (leaf 137997233119323) (leaf 47782756376))) (.fork (.fork (leaf 119311307448517) (leaf 141304358969537)) (.fork (leaf 4309265) (leaf 76424849481731)))) (.fork (.fork (.fork (leaf 34636831121435) (leaf 4227357)) (.fork (leaf 445388595929) (leaf 53385567))) (.fork (.fork (leaf 118208171532423) (leaf 4260175)) (.fork (leaf 124808194449539) (leaf 112706183602251))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 112705378295877)) (leaf 103915996749877)) (.fork (leaf 25840603750407) (leaf 136905775440055))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 4440517)) (.fork (leaf 62129453998121) (leaf 42334217674757)))) (.fork (.fork (.fork (leaf 4506029) (leaf 476799378221)) (.fork (leaf 91818818592899) (leaf 451026428647))) (.fork (.fork (leaf 53330676293661) (leaf 4440469)) (.fork (leaf 106114751766673) (leaf 46173003905))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 7 (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 57629541)) (leaf 448073278175)) (.fork (leaf 132506789404841) (leaf 54319569))) (.fork (.fork (leaf 4506097) (leaf 68725718491165)) (.fork (leaf 69827243729007) (leaf 40266702889)))) (.fork (.fork (.fork (.fork (leaf 44532435656713) (leaf 4555257)) (leaf 671)) (.fork (leaf 120406926319643) (leaf 1138976170883411369896697168012))) (.fork (.fork (leaf 4538769) (leaf 138004481728683)) (.fork (leaf 40134925950981) (leaf 673482905652448238364382052364))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 56515293)) (leaf 111610833232003)) (.fork (leaf 1079557465668652625655670014100) (leaf 116008879808643))) (.fork (.fork (leaf 16079800114231795843) (leaf 43085619283)) (.fork (leaf 4522421) (leaf 140202833862863)))) (.fork (.fork (.fork (leaf 95115071037477) (leaf 58384669)) (.fork (leaf 101716972740661) (leaf 70927023743041))) (.fork (.fork (leaf 56548065) (leaf 139105066262651)) (.fork (leaf 4260193) (leaf 97318389293101))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(incC true 11 22 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 40] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(endC h 13 true (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 58384705)) (leaf 141304224555201)) (.fork (leaf 127008828317795) (leaf 38521659407))) (.fork (.fork (leaf 4489723) (leaf 4227441)) (.fork (leaf 69826572574767) (leaf 1143928535577249675704961974350)))) (.fork (.fork (.fork (leaf 472101184289) (leaf 4456945)) (.fork (leaf 141303956250817) (leaf 4555259))) (.fork (.fork (leaf 4440533) (leaf 44025258081)) (.fork (leaf 98) (leaf 577))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 473711993635)) (leaf 4596271)) (.fork (leaf 4235779) (leaf 460154348287))) (.fork (.fork (leaf 48453926946) (leaf 141303956185305)) (.fork (leaf 135805189939383) (leaf 4440571)))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 812149115899509319876720771140)) (.fork (leaf 101716973494325) (leaf 881482221023039860632889884708))) (.fork (.fork (leaf 42334217707533) (leaf 4243757)) (.fork (leaf 439079592649) (leaf 1208304440598833875863278780520))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 4309347)) (leaf 51944013910)) (.fork (leaf 575) (leaf 43354087511))) (.fork (.fork (leaf 141304358510783) (leaf 172)) (.fork (leaf 123710025162959) (leaf 66526963769429)))) (.fork (.fork (.fork (leaf 4588007) (leaf 74225826193411)) (.fork (leaf 1158785629363652716749034520660) (leaf 4211043))) (.fork (.fork (leaf 57056031) (leaf 37933755179011)) (.fork (leaf 46732801122309) (leaf 15971647750865510403))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 7129)) (leaf 990414901474535384244131266576)) (.fork (leaf 68727060930605) (leaf 911196409186092210184164016176))) (.fork (.fork (leaf 43756789853) (leaf 4473289)) (.fork (leaf 35737416605737) (leaf 87421577420827)))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 41877512257)) (.fork (leaf 130) (leaf 441898509007))) (.fork (.fork (leaf 4276601) (leaf 136904298930389)) (.fork (leaf 61026049810447) (leaf 53025075))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 55] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 66528305913909)) (leaf 62128917192777)) (.fork (leaf 4555179) (leaf 4211027))) (.fork (.fork (leaf 42334217805837) (leaf 1208304440598833875863278518376)) (.fork (leaf 4424161) (leaf 69827243663455)))) (.fork (.fork (.fork (leaf 4399639) (leaf 463241732871)) (.fork (leaf 70927023611969) (leaf 4374811))) (.fork (.fork (leaf 57465681) (leaf 1223161534459014884901141201006)) (.fork (leaf 965653078595662189055595044870) (leaf 133606435217507))))) (.fork (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 49259331630)) (leaf 112707257376845)) (.fork (leaf 4588017) (leaf 4465183))) (.fork (.fork (leaf 139105067229307) (leaf 53401953)) (.fork (leaf 668530540958600925356459376646) (leaf 105014032031887)))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 15976151900248694787)) (.fork (leaf 85214231748619) (leaf 4407723))) (.fork (.fork (leaf 62125695672361) (leaf 53328528777233)) (.fork (leaf 955748349207967563039883952259) (leaf 4268551))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127, 103, 87, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (missingC h 22 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 4440525)) (leaf 46843117578)) (.fork (leaf 58203051) (leaf 5014111))) (.fork (.fork (leaf 123710025097375) (leaf 136905641074869)) (.fork (leaf 1059748007188411278803332268172) (leaf 4276489)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 140204577906811)) (leaf 26939175854089)) (.fork (leaf 4374813) (leaf 42951385169))) (.fork (.fork (leaf 55531042021381) (leaf 80823165411331)) (.fork (leaf 123705863938193) (leaf 16084304263614980227))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 132507057823917)) (leaf 101717107974313)) (.fork (leaf 50601672770) (leaf 124808731320451))) (.fork (.fork (leaf 62125695672337) (leaf 57731139051561)) (.fork (leaf 55401045) (leaf 1084509830141125496230477217846)))) (.fork (.fork (.fork (leaf 154) (leaf 4301323)) (.fork (leaf 53959077) (leaf 478275953455))) (.fork (.fork (leaf 130307497500845) (leaf 451160662759)) (.fork (leaf 57088803) (leaf 72018481422339))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 24] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(incC true 31 62 10 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 137997098901595)) (leaf 822024830477183337389646970892)) (.fork (leaf 64328477483107) (leaf 472235418401))) (.fork (.fork (leaf 58384681) (leaf 5021748)) (.fork (leaf 123709622493385) (leaf 35738356146207)))) (.fork (.fork (.fork (leaf 138005018599635) (leaf 1084509830362490931463398277174)) (.fork (leaf 68727597867061) (leaf 137997233135739))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 106115288703145)) (.fork (leaf 48934106603603) (leaf 827006209981051255601953849414))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 33538661785629)) (leaf 95115071070253)) (.fork (leaf 1143928535577249675705230868558) (leaf 85218258280459))) (.fork (.fork (leaf 4571523) (leaf 4374825)) (.fork (leaf 4407759) (leaf 72019286745091)))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 35737416605713)) (.fork (leaf 4473315) (leaf 466060649233))) (.fork (.fork (leaf 4473317) (leaf 4260217)) (.fork (leaf 43432789811215) (leaf 86322064891931))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩,⟨⟨(endC h 19 true (by decide)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 464584073995)) (leaf 1158785629363639204299945443412)) (.fork (leaf 136905641205941) (leaf 132506789404873))) (.fork (.fork (leaf 4243787) (leaf 4309291)) (.fork (leaf 635) (leaf 4440477)))) (.fork (.fork (.fork (leaf 66528037642281) (leaf 4456865)) (.fork (leaf 58384693) (leaf 4424137))) (.fork (.fork (leaf 4407791) (leaf 62128917192721)) (.fork (leaf 1015176725534081272640691126410) (leaf 53332287348821))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 123709085573321)) (leaf 56892171)) (.fork (leaf 35737416622125) (leaf 432904823479))) (.fork (.fork (leaf 70927023808577) (leaf 68725987057741)) (.fork (leaf 39033266823171) (leaf 4243741)))) (.fork (.fork (.fork (leaf 99516876496949) (leaf 55433817)) (.fork (leaf 4424105) (leaf 4260111))) (.fork (.fork (leaf 54663675) (leaf 1267728283084220669928156954752)) (.fork (leaf 58006419) (leaf 5021876))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(monoC true 15 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 9 (by decide)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 437468783299)) (leaf 114912858317001)) (.fork (leaf 58384725) (leaf 54893079))) (.fork (.fork (leaf 4588005) (leaf 698225385127853240133640929290)) (.fork (leaf 80814775779332) (leaf 61027123585067)))) (.fork (.fork (.fork (leaf 132507192058063) (leaf 139104127393965)) (.fork (leaf 58399683) (leaf 141303956250849))) (.fork (.fork (leaf 31339772813353) (leaf 57826173)) (.fork (leaf 55253571) (leaf 56875785))))) (.fork (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 4489665)) (leaf 123709890928845)) (.fork (leaf 128106594902153) (leaf 475188568873))) (.fork (.fork (leaf 122) (leaf 42414448713)) (.fork (leaf 136905372803303) (leaf 53221707)))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 61027123585039)) (.fork (leaf 1163737994057491022556762914902) (leaf 58384753))) (.fork (.fork (leaf 851768033450251791294590943256) (leaf 41743278143)) (.fork (leaf 4456961) (leaf 443777786579))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(monoC true 12 6 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩,⟨(monoC true 14 6 (by decide)),(monoC true 23 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 99509896421429)) (leaf 114912724066449)) (.fork (leaf 647) (leaf 125906229502117))) (.fork (.fork (leaf 470893077275) (leaf 4538755)) (.fork (leaf 807196751205662006868798095366) (leaf 109411541508227)))) (.fork (.fork (.fork (leaf 4391265) (leaf 727958917284696619459446849542)) (.fork (leaf 4325697) (leaf 123708011454623))) (.fork (.fork (leaf 40132468775) (leaf 4227345)) (.fork (leaf 569) (leaf 985462537371051437238592258062))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 1105924)) (leaf 926053502972486242928262037558)) (.fork (leaf 53330676293663) (leaf 134702322327605))) (.fork (.fork (leaf 54352341) (leaf 53746059)) (.fork (leaf 434515632827) (leaf 4489713)))) (.fork (.fork (.fork (leaf 4391291) (leaf 97318390243373)) (.fork (leaf 48856629288) (leaf 891386950410734484999266664520))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4456873)) (.fork (leaf 69823350956063) (leaf 117110136348821))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 51, 43, 27, 123] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 6 (by decide)),(monoC true 6 2 (by decide))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 1158785629363652716749034913876)) (leaf 4342043)) (.fork (leaf 54909465) (leaf 4505987))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 467805692693)) (.fork (leaf 86322065793051) (leaf 4489633)))) (.fork (.fork (.fork (leaf 99509627953189) (leaf 106114751766697)) (.fork (leaf 18143888236565) (leaf 55466589))) (.fork (.fork (leaf 53017886822) (leaf 112711552966797)) (.fork (leaf 140204578857083) (leaf 141303956119769))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 138003542139035)) (leaf 4571537)) (.fork (leaf 66527500738601) (leaf 54155709))) (.fork (.fork (leaf 129207851573347) (leaf 1158778375661147563935220793428)) (.fork (leaf 58186665) (leaf 4292989)))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 54335955)) (.fork (leaf 4276533) (leaf 133605898084451))) (.fork (.fork (leaf 92918464454791) (leaf 1119166712108022117865006071876)) (.fork (leaf 123705863954577) (leaf 106115557138605))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(monoC true 15 8 (by decide))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 4374849)) (leaf 629)) (.fork (leaf 4440475) (leaf 29140078338053))) (.fork (.fork (leaf 4563499) (leaf 742796666782183246296282071052)) (.fork (leaf 68727329169461) (leaf 136904835670185)))) (.fork (.fork (.fork (leaf 4407735) (leaf 34637770743823)) (.fork (leaf 4424133) (leaf 127008962797667))) (.fork (.fork (leaf 70926889525313) (leaf 70926889590897)) (.fork (leaf 129208120270947) (leaf 457335431929))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 85218258296859)) (leaf 1049843277800734667185996464168)) (.fork (leaf 4325729) (leaf 467671458581))) (.fork (.fork (leaf 53926305) (leaf 4276579)) (.fork (leaf 44533509398537) (leaf 447939044063)))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 435857973953)) (.fork (leaf 140204713140347) (leaf 762606125262424593148619816980))) (.fork (.fork (leaf 4292909) (leaf 62129856700463)) (.fork (leaf 127008023060679) (leaf 112707257475149))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 24, 40] (by decide)) (by decide +kernel)),(incC true 11 22 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 141303419248833)) (leaf 58383297)) (.fork (leaf 140204578660475) (leaf 226))) (.fork (.fork (leaf 435992208065) (leaf 681)) (.fork (leaf 72019286728707) (leaf 66528037642341)))) (.fork (.fork (.fork (leaf 95119231787051) (leaf 46440415236)) (.fork (leaf 16079734143533146123) (leaf 2698708711537573147103288501221146424141955106))) (.fork (.fork (leaf 67626206978075) (leaf 4243813)) (.fork (leaf 35736342749201) (leaf 55040553))))) (.fork (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 4407779)) (leaf 70926889394241)) (.fork (leaf 22541129293829) (leaf 66527500738633))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 66528306044981)) (.fork (leaf 53778831) (leaf 141304224686305)))) (.fork (.fork (.fork (leaf 455724622579) (leaf 55827081)) (.fork (leaf 665) (leaf 124807791796355))) (.fork (.fork (leaf 4473321) (leaf 57252663)) (.fork (leaf 136904835801289) (leaf 66528037642313))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (leavePort h 48 (sub (by decide)) [50, 51, 53, 57, 33, 17, 114, 115, 117, 121, 97, 81] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 53762445)) (leaf 4407743)) (.fork (leaf 4489679) (leaf 56335047))) (.fork (.fork (leaf 35737953542185) (leaf 440690401997)) (.fork (leaf 473846227747) (leaf 85222151577731)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 95115071037483)) (leaf 56138415)) (.fork (leaf 4432411) (leaf 43433863553039))) (.fork (.fork (leaf 49796268086) (leaf 757673105447744466510940487698)) (.fork (leaf 138005018599603) (leaf 4292891))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 1129071441495734758279226654792)) (leaf 55958169)) (.fork (leaf 117111747322053) (leaf 95115071168557))) (.fork (.fork (leaf 141304224686273) (leaf 4235779)) (.fork (leaf 940910596906454227163330347068) (leaf 55630449)))) (.fork (.fork (.fork (leaf 58384713) (leaf 54680061)) (.fork (leaf 112711552868493) (leaf 127004935774343))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 4424081)) (.fork (leaf 4522397) (leaf 58384737))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(endC h 35 true (by decide)),(monoC true 11 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 737863646672391243276268879882)) (leaf 53330676293649)) (.fork (leaf 141300197695649) (leaf 123708011454621))) (.fork (.fork (leaf 132505178579145) (leaf 69825498701855)) (.fork (leaf 1267728283084202655529647472768) (leaf 45099130993)))) (.fork (.fork (.fork (leaf 4489677) (leaf 25839664226311)) (.fork (leaf 437334549187) (leaf 132506252353741))) (.fork (.fork (leaf 136901614280873) (leaf 55990941)) (.fork (leaf 132505178546321) (leaf 30239724216359))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 657)) (leaf 139105067163771)) (.fork (leaf 443643552467) (leaf 70926084087873))) (.fork (.fork (leaf 99513654485029) (leaf 54729219)) (.fork (leaf 54303183) (leaf 141303956299993)))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 141304224751809)) (.fork (leaf 55530505150469) (leaf 88521223397525))) (.fork (.fork (leaf 47834058006599) (leaf 54548973)) (.fork (leaf 55646835) (leaf 62125695688749))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 96 [92, 80, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel)),(monoC true 11 7 (by decide))⟩,⟨(monoC true 9 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(monoC true 10 7 (by decide))⟩,⟨(monoC true 16 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 120406926254107)) (leaf 4522491)) (.fork (leaf 4587981) (leaf 54628696190))) (.fork (.fork (leaf 4292893) (leaf 55024167)) (.fork (leaf 455456154355) (leaf 112705378295821)))) (.fork (.fork (.fork (leaf 475457037097) (leaf 53331750412365)) (.fork (leaf 123709085556881) (leaf 4342045))) (.fork (.fork (leaf 112706183635021) (leaf 114912858316945)) (.fork (leaf 4587977) (leaf 58219437))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 54499815)) (leaf 4596271)) (.fork (leaf 141304358969569) (leaf 4407687))) (.fork (.fork (leaf 476933612333) (leaf 40133315338245)) (.fork (leaf 4309361) (leaf 107212249784323)))) (.fork (.fork (.fork (leaf 4309257) (leaf 4268551)) (.fork (leaf 4497955) (leaf 55974555))) (.fork (.fork (leaf 4489697) (leaf 470624609051)) (.fork (leaf 136905775440087) (leaf 4440501))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 633)) (leaf 445254361817)) (.fork (leaf 1049843277800734667185862017064) (leaf 133606166782051))) (.fork (.fork (leaf 51809779796) (leaf 26941189365777)) (.fork (leaf 1104319288879598739917588643902) (leaf 4489645)))) (.fork (.fork (.fork (leaf 4538825) (leaf 1129071441495734758279361364040)) (.fork (leaf 931005867408065628105368862776) (leaf 53332555735117))) (.fork (.fork (leaf 55614063) (leaf 1030033819615609698666218192928)) (.fork (leaf 98416693764227) (leaf 4522395))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 56924943)) (leaf 599)) (.fork (leaf 641) (leaf 4571553))) (.fork (.fork (leaf 58384741) (leaf 128108608643239)) (.fork (leaf 54494462076) (leaf 625)))) (.fork (.fork (.fork (leaf 4538837) (leaf 141304358985919)) (.fork (leaf 4432411) (leaf 1049828770395719859609753681960))) (.fork (.fork (leaf 469013799703) (leaf 55417431)) (.fork (leaf 53332555767885) (leaf 69823216607263))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(monoC true 15 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 53332555702301)) (leaf 4276521)) (.fork (leaf 457201197817) (leaf 62127843418185))) (.fork (.fork (leaf 106113677910161) (leaf 38655893521)) (.fork (leaf 52883652708) (leaf 4374837)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 4473257)) (leaf 69823350956087)) (.fork (leaf 464449839883) (leaf 4555249))) (.fork (.fork (leaf 55220799) (leaf 56498907)) (.fork (leaf 68725718556749) (leaf 2163392811492445440261135065858036871672676356))))) (.fork (.fork (.fork (.fork (.fork (leaf 1267728283010415679234809266304) (leaf 4260113)) (leaf 53942691)) (.fork (leaf 53008689) (leaf 452637237995))) (.fork (.fork (leaf 56367819) (leaf 66524279119913)) (.fork (leaf 615) (leaf 438945358537)))) (.fork (.fork (.fork (leaf 4407763) (leaf 72018749874179)) (.fork (leaf 56908557) (leaf 85214097530899))) (.fork (.fork (leaf 4374801) (leaf 4522489)) (.fork (leaf 45501833335) (leaf 125908377215173))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 14 4 (by decide)),(monoC true 21 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(monoC true 2 1 (by decide)),(incC true 14 28 6 (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 34637770743847)) (leaf 752720740753933180650568089616)) (.fork (leaf 990414902064898750246514917392) (leaf 99513654517813))) (.fork (.fork (leaf 4374829) (leaf 88521357615255)) (.fork (leaf 132507057627309) (leaf 62127843434573)))) (.fork (.fork (.fork (leaf 38118957065) (leaf 470758843163)) (.fork (leaf 76425118900227) (leaf 4391293))) (.fork (.fork (leaf 69827243728991) (leaf 35738221977645)) (.fork (leaf 4489643) (leaf 99509359386645))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 103916265447477)) (leaf 4555235)) (.fork (leaf 127007083520135) (leaf 679))) (.fork (.fork (leaf 55530505183301) (leaf 141304224768245)) (.fork (leaf 99517413531813) (leaf 4358445)))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 56351433)) (.fork (leaf 593) (leaf 55531042054213))) (.fork (.fork (leaf 623) (leaf 4227453)) (.fork (leaf 4530727) (leaf 26940249612297))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 24 [23, 20, 32, 8, 56, 88] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 24] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1223161534459014884902751813742) (leaf 47380054034)) (leaf 454248047345)) (.fork (leaf 4530727) (leaf 440556167885))) (.fork (.fork (leaf 4227393) (leaf 4571563)) (.fork (leaf 437603017411) (leaf 70926621089889)))) (.fork (.fork (.fork (leaf 55794309) (leaf 4440493)) (.fork (leaf 70927023825015) (leaf 4292929))) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 66526963769431)) (.fork (leaf 4391267) (leaf 136904835915945))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 70926889590881)) (leaf 55056939)) (.fork (leaf 56187573) (leaf 112706183602245))) (.fork (.fork (leaf 94018647187587) (leaf 56711925)) (.fork (leaf 68726792233005) (leaf 46574649350)))) (.fork (.fork (.fork (leaf 52828443) (leaf 110510650499207)) (.fork (leaf 4555177) (leaf 57809787))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 1129071441200555326253214793800)) (.fork (leaf 4587989) (leaf 4260209))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 87, 55] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 17 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 57432909)) (leaf 127005875314855)) (.fork (leaf 4276565) (leaf 1247918824308831417896466317432))) (.fork (.fork (leaf 42145980485) (leaf 460288582399)) (.fork (leaf 54532587) (leaf 127007486189767)))) (.fork (.fork (.fork (leaf 54860307) (leaf 125909315919971)) (.fork (leaf 85214097530891) (leaf 138004750229731))) (.fork (.fork (leaf 22541129293831) (leaf 466194883345)) (.fork (leaf 52822711) (leaf 990414902064898750246649167888))))) (.fork (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 55531042086981)) (leaf 4210991)) (.fork (leaf 57613155) (leaf 118210990497927))) (.fork (.fork (leaf 95111044505613) (leaf 130305886822477)) (.fork (leaf 645) (leaf 469148033815)))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 136904835915977)) (.fork (leaf 136905372803273) (leaf 139105067032699))) (.fork (.fork (leaf 4210971) (leaf 4334095)) (.fork (leaf 4325661) (leaf 61027123585063))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(monoC true 26 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 12 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩,⟨(incC true 1 2 1 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 69827109511223)) (leaf 4260161)) (.fork (leaf 4334095) (leaf 113810124955783))) (.fork (.fork (leaf 53598585) (leaf 472369652513)) (.fork (leaf 4424149) (leaf 53332690001999)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 841863304062557166928214392852)) (leaf 871577492225609516479488393296)) (.fork (leaf 4456905) (leaf 66524816023605))) (.fork (.fork (leaf 4506083) (leaf 18143888236557)) (.fork (leaf 57645927) (leaf 461630923525))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 87421711769627)) (leaf 653)) (.fork (leaf 14844279480323) (leaf 50467438656))) (.fork (.fork (leaf 4325659) (leaf 55777923)) (.fork (leaf 24740152582149) (leaf 66524279136309)))) (.fork (.fork (.fork (leaf 4440491) (leaf 141303956300009)) (.fork (leaf 473577759523) (leaf 7147429601283))) (.fork (.fork (leaf 120407060602907) (leaf 95110776053773)) (.fork (leaf 56171187) (leaf 138005018534011))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 4 (by decide)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(incC true 20 41 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 836910939368709853920291733522)) (leaf 469282267927)) (.fork (leaf 48051224604) (leaf 51132995575837))) (.fork (.fork (leaf 97318390046765) (leaf 53002939)) (.fork (leaf 80823433846787) (leaf 443375084243)))) (.fork (.fork (.fork (leaf 106113677893777) (leaf 53582199)) (.fork (leaf 4227417) (leaf 72019286777859))) (.fork (.fork (leaf 44964896879) (leaf 871577492225609515379708264480)) (.fork (leaf 58384717) (leaf 139104664461493))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 53975463)) (leaf 4325755)) (.fork (leaf 58022805) (leaf 62129722662957))) (.fork (.fork (leaf 4538779) (leaf 132505178579089)) (.fork (leaf 53331750395977) (leaf 103915728511021)))) (.fork (.fork (.fork (leaf 673) (leaf 4243739)) (.fork (leaf 4506001) (leaf 1109252612881106658073752371264))) (.fork (.fork (leaf 4473237) (leaf 58384657)) (.fork (leaf 639) (leaf 68726792429613))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(monoC true 5 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨(endC h 37 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 29139004465157)) (leaf 4358525)) (.fork (leaf 57662313) (leaf 55810695))) (.fork (.fork (leaf 28039358603267) (leaf 4276563)) (.fork (leaf 35737953558581) (leaf 57072417)))) (.fork (.fork (.fork (leaf 54225993848) (leaf 473980461859)) (.fork (leaf 4588027) (leaf 56695539))) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 478410187567)) (.fork (leaf 464718308107) (leaf 70927023808609))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 931005867666333557036501762104)) (leaf 42336097181701)) (.fork (leaf 4407767) (leaf 53328528793617))) (.fork (.fork (leaf 128108608430249) (leaf 4440451)) (.fork (leaf 141304358772929) (leaf 4211019)))) (.fork (.fork (.fork (leaf 601) (leaf 24740957888517)) (.fork (leaf 58384761) (leaf 95118293082253))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 4276531)) (.fork (leaf 4555181) (leaf 121510330736797))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 112713163448397)) (leaf 931005867666333555936184696888)) (.fork (leaf 44) (leaf 4243755))) (.fork (.fork (leaf 55450203) (leaf 62129722466349)) (.fork (leaf 792339658304644129070137081888) (leaf 4522453)))) (.fork (.fork (.fork (leaf 56728311) (leaf 87421577486363)) (.fork (leaf 11545476112387) (leaf 4260145))) (.fork (.fork (leaf 53565813) (leaf 91818415939715)) (.fork (leaf 139103322218701) (leaf 46734412161093))))) (.fork (.fork (.fork (.fork (.fork (leaf 141303419363561) (leaf 4276581)) (leaf 911196409186092209084383756336)) (.fork (leaf 439213826761) (leaf 4571565))) (.fork (.fork (leaf 4571561) (leaf 110512261177481)) (.fork (leaf 457066963705) (leaf 130306155323469)))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 70927023808625)) (.fork (leaf 70926889525345) (leaf 26))) (.fork (.fork (leaf 141304224751841) (leaf 53188935)) (.fork (leaf 136904298930377) (leaf 58039191))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 23 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 4465183)) (leaf 58384685)) (.fork (leaf 53795217) (leaf 476665144109))) (.fork (.fork (leaf 132503030833321) (leaf 57731139264581)) (.fork (leaf 131407143526567) (leaf 52642485)))) (.fork (.fork (.fork (leaf 689) (leaf 1143928535577245169356555534414)) (.fork (leaf 129207986053219) (leaf 132504104607917))) (.fork (.fork (leaf 138003407790235) (leaf 133)) (.fork (leaf 99509627953173) (leaf 445120127705))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 1188490447982663666200514658400)) (leaf 134705544077493)) (.fork (leaf 911196409186092210184164016208) (leaf 69825498701903))) (.fork (.fork (leaf 62127843418129) (leaf 69827109511255)) (.fork (leaf 35736342732817) (leaf 97318390276241)))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 4407803)) (.fork (leaf 55073325) (leaf 16084238292916330507))) (.fork (.fork (leaf 7194383321030331514884) (leaf 58384765)) (.fork (leaf 87420906365063) (leaf 452905706219))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(monoC true 6 5 (by decide)),(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel)),(incC true 14 28 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 70927023824991)) (leaf 138004616012003)) (.fork (leaf 4292907) (leaf 4407707))) (.fork (.fork (leaf 4325757) (leaf 66526963769417)) (.fork (leaf 56531679) (leaf 57990033)))) (.fork (.fork (.fork (leaf 4473219) (leaf 136903762026697)) (.fork (leaf 4260169) (leaf 42280214599))) (.fork (.fork (leaf 807196751205662003570263212038) (leaf 442032743119)) (.fork (leaf 70926889607285) (leaf 4563499))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 109410601984131)) (leaf 452368769771)) (.fork (leaf 53823291506) (leaf 1143923699357457876775989264462))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 70927023825007)) (.fork (leaf 4301323) (leaf 454113813233)))) (.fork (.fork (.fork (leaf 4522401) (leaf 62128917192781)) (.fork (leaf 138003407855771) (leaf 990405230067978467210733617168))) (.fork (.fork (leaf 53205321) (leaf 4440549)) (.fork (leaf 40134925950983) (leaf 4366867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(monoC true 29 8 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 125909316690019)) (leaf 110512261111943)) (.fork (leaf 464852542219) (leaf 4538829))) (.fork (.fork (leaf 54696447) (leaf 125907840344261)) (.fork (leaf 4342093) (leaf 56154801)))) (.fork (.fork (.fork (leaf 43219853397) (leaf 4473301)) (.fork (leaf 52212482138) (leaf 54712833))) (.fork (.fork (leaf 136905372803241) (leaf 4227433)) (.fork (leaf 54876693) (leaf 649))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 136904835899561)) (leaf 250)) (.fork (leaf 45636067449) (leaf 141304358969585))) (.fork (.fork (leaf 139104664330421) (leaf 47245819920)) (.fork (leaf 139100905971885) (leaf 4227369)))) (.fork (.fork (.fork (leaf 467537224469) (leaf 4391281)) (.fork (leaf 4243835) (leaf 78624276406403))) (.fork (.fork (leaf 4243837) (leaf 817101480593356630685620125706)) (.fork (leaf 62129454227497) (leaf 88521357615247))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 99517815234611)) (leaf 70927023743073)) (.fork (leaf 95115071037453) (leaf 4506027))) (.fork (.fork (leaf 114912723574861) (leaf 475322802985)) (.fork (leaf 138004481663099) (leaf 53286355050)))) (.fork (.fork (.fork (leaf 123709085524113) (leaf 792339655980340863884071403552)) (.fork (leaf 132506789388457) (leaf 123709085573325))) (.fork (.fork (leaf 107211712913411) (leaf 55530236715013)) (.fork (leaf 911196408632676376074215096368) (leaf 4358443))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 4456849)) (leaf 85218258313243)) (.fork (leaf 132503030833297) (leaf 53689057392))) (.fork (.fork (leaf 4292987) (leaf 4243789)) (.fork (leaf 29140078370853) (leaf 62126769446957)))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 43488321625)) (.fork (leaf 35738356211759) (leaf 50064736314))) (.fork (.fork (leaf 70927023349823) (leaf 141304224751857)) (.fork (leaf 120407194820635) (leaf 4260167))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x30251fc68104892816502849704dd28ee1628945128624fc51d861b1036129c44b8a2b0af228fc2024a51945e28a422586d9100602842538835141d293e4df873f0ab6115452489c109560e1c5278a05138226ec523829f072e09bc1658497078a085c0868a4c949f099c181826e949b109c0d64a498e2e26ec5244a4b8e2e29263bd81ac948f280442c8921123e08140a98597141129164018a43894e20d2520c9ff0e1e213446488c700ae0cd43ad84051036195418d8a3f8eea0d3251ec8a303ad28ee51482c50142186c2d784a70a2220d44b981ef146928e627084ab070e00cc181821704de04344dc8427035928de3d4850b045528d63ec8a35111a223c3ad840500e20eea51ac9ff0e1e036c32a80710eb6224c2024a159402216410281530b2e2832519ca2f145228cc2258803094e1b640508a0f106a07bc0388a15080a22e44b68226942b15342258803094e028436c8a14946728a451786d90896028445e88c31463089c4b48510945f1534514c1b7145b1ac40f787d9145628b44478893145128b6516824b0bee1ac415181ef103601c44a08404945b036c1dd870f13fe22343ad893b127a101440d8527054617da515c891112a28a642689ff0eb6289e32a870e944b23744114a2384ce0c0c1c34a21940221645028a21072e099c165820502a628642cb810d141a085c24b826e943f0df44ba896f143d28862ad8455142e00cc10b810d095628641c382cb06060e5c13789f1053d285e38b84e10ef6197450b4a1f90ce00bc2818a1d8a2222e41134a1b869a101250cc141078a14b42138a17861626bc0d64a158a22283c4b98835080a07bc0384a118faa2842509c525142318141b04a0f941e22e4460822712d6206a507c51112d225c411388bb103528364f289eb14170dcc48e861294130dcc4f18612940f09bc4de873e940b1fdc501c7931403216415a49ff8b1e12f24fec4f308bd27ee308845e93f300d422f49f78ad6117a4fac1db08bd27ce22f833f02e927c622f87c702e927be22f823d02e927b622f864102e927ae22f83ad02e927a622f86fb02e9279e22f846302e9279622f817902e9278e22f82dd02e9278622f83830c79277e22f80a50c79277622f85510c79276e25a851893b3071428c49d7865614624eac8450a31274e31e858908bd274631e86bb08bd273e31e842f08bd27363a0863c93970c3c31e49c9807218f24e3c8310c7927162b9863c9387170431e49c18c7a1bb41d449bf8c7a05b41d449bd8c7a1ee41d449bb8c7a08a41d449b98c7a18cc1d449b78c7a0e741d449b58c7a207c1d449b38c7a15841d449b18c7a0a3c1d449af8c7a1a741d449ad88be063c06249ab88be0bbc06249a988be006406249a788be21b406249a58c7a191416c49a38c7a0ec416c49a18c7a033c16c499f8c7a1bf416c499d8fda14624cdc27f0a3126663478518932f0fc428c4995821e14624c9c74f0a3126462568518931f0c1428c498d8a32104411b498b8a32049c11b49898a321d9c11b49878a32133411b49858ef203124c1c079018926063ef80c492ff14ac062497d8dc603124bdc395018925e606288130ded25de06282890ded25d606283ff0ded25ce06287590ded25c606284b70ded25be06281c70ded25b6062832d0ded25ae06280550ded25a606288470ded259e062864905b1259606283b305b1258e062870305b125862d6851892bf0b0c28c495d8dae14624adc2d9089203124acc2d902b603124abc2d90f4203124aac2d90a0203124a9c0d905b1254638682d8929f064416c494d85e20b624a5c86f05b125262db82d8928f1b7c16c494585b21d4c000494385b206fc000494185b20c9c000493f85b2013c000493d85b21614000493b85b20aac000493981ea05d249bc73902e924d60d5817492670c240ba4931905e05d2497c56f02e924b614d8174925709040ba4929875e05d2493c175110a117a492c1750b92117a491c2d102e924860ba823108bd247e0ba882508bd24760ba86a508bd246e1ad82369233021411b49178fce08da48ac537046d244e12c82369223199c11b490f8a1e0ea2486c2250751242e1d484bb0c7924260e683a8920f05d408886f6920b05d40de86f69207219411b4901828a08da47fc77f046d23f6272823691f707e411b48f986b208da47bc7e3046d23d6299823691e7095411b48f18cc208da477c2370f921462476c51d046d23ae11b823f0a3123a611b86430a31239e11b80c90a31239611b84650a31238e11b817b0a31238611b88830a31237e11b85c70a31237611b80bd0a31236e1bf823691b302c437b48d790821bda46ac5870ded234e15686f691a31bdc30080c4919f1bdc04180c4919b1bdc3f280c4919714d437b48c98dee199406248c78dee039406248c58dee11fc06248c38dee0be406248c18dee008406248bf8dee217406248bd8dee0aec06248bb8dee1b2c06248b98dee110406248b78dee100400048b58dee045c00048b3827208da458c771046d22be26b8236915b07a411b48ab868e08da454c0010fa21bda453c001048e1bda452c3550001228e03e800091431664000489f856e000244ec6c70001226e000873105b12266000849905b1225e00086a705b12256000876505b1224e00084cb05b12246000833d05b1223e000806305b1223600087c505b1) (ReplayFast.packedGroup 6 0x70a5ddc28703852ee604d86d30e3e180c4248815059616ec1cb8037065e13ac1e385a30416019c3b080510d2a0a1c141880f019606a45bf8b9981361b4c5cc871e976f0cbc26a8bb589d62ece07e83c71763168c30b4baf86fa0b141318b8f971e13b25d6ca3907892e9604d86d30e3e180c4248815059616ec1cb8037065e13ac3c383c70266168c5d24bab8b460cbc5d4c4eb078d2e9e36984550e3e156c301832f109213ac3c38697078e04cc37285a3006e2e96105832500cd2e8e5258ba18dca00da5cfc20b00cd2e761818a03012d2e6e3d7868a973313ac3c383c70266168c509820b0486019a509c82d142615b25cbc975148a1bfc131852108660b3c19d8b958c6a1a7a5c9c2cd1723200c22583d10f1e2e3e02d86ff171b047c5c5c64b1713116c1cf4b87917225d428886ff15e6192c1e8845b0f1e2e161cf811f00b52e0e4f489f306e6288e39f8a01144612aa5c0c9b913e2285414f8267102a00cc22a850716e2292a5bfc967134a26ac4ef817c96fb037c3da4b7b917225d428886ff15e603441e88b798f7a2dde30480bb0986214a5bac65d08a9281e0dc810d140e0e1a5b9c06910862d5c2f74b71864212ac503862496df18241e84b6d95d20efa5b5c903119a1d542f48b6983821f744764b678a2620840ea8b658b220d8c5174b63909a1d6a5b0c26f16bf26f439f4b5d95e60f443048853098602ec3de80d10be606cc25084d5076a192c167845b0c6a0e7c34f811f0676016c0a684ed0fea098c01785af06fa200c08384a7141e1dd4515881b106a07bc592824496b7265448a867e96b3114c0bb4b578cf20a1a5aac3370c8d2cbe33f899904fa154c166806716a2048c5978b2d16812d4e1f58108964f257c5934b5195ca296c0ab82090f36019c33f80970b7e244454186e8969f2a4c0b84b4d937606b25a5c3730c262bd42784b498dfe060c32586f0967b2cf4446875b077628cc1e8860910a6130c05d87bd01a21bfa5a3c92506852d0e2ad84550e2e17f42e9880910d20f545a1861315ea2bec27884e106e60f144f482cb072e0a7a5a2c71111ca093a5a1c9e313de0dcc14f8a01072e099c1658303078a0e1c25584e09683011c33f494988ba25241194b3f9206295440581c0967b27fc38780db14660f443048853098602ec3de80d10dfd2cee57e881a9673200c22583d1166f182437f885301a2130c3de80ba966b24ec2024b33894e186c1134b3181a21bfa585cb0b11152cbe1668a93154e055c1194b2385b62c8c0b74b2d963e1d32595c7af0c3d286e54a8abb04fa154c166806713222a9c011851f046601a42e686790bdd28ae44b8a1b14552ca653e824d0cc60cda507c2c50af20c6c25388030c3616bc5074b278ace05ba592c93f128628d2591c7af03112c864af89db076e0a4c3444b1f85a6222a58ec67910092c6e1a785f90c8e10a401b4b1985e60d9258bc7af05c12c56229846c9627159c3444b11850e2c3e33c81a8961b1564585c2d3002128ee4a289431036225c4608a2b080a28ec1a68a0f0eea16bc5848578948b22e445d8511103616bc5224b099006129a582ca2908960f440b44afd906a07ba517c1690e4e05745174b07960e281c1c381b915fa2c1457a873f136e26fc4f9829f123e2bec52584550ab60cbc27583c70b46185c07e8244960f1cfc4de826e960b1cfc4f689f30c26248414f4a078e7e26f44f389ed140e2bd4309891d1605281e10282670606281a581c37304de2804580c26706052bfe57a861295fb1cfc526c9b7137e091407e86170b460f1c275832f072e0b2c52683c495f708141338303070e0c8425588090e7e21a44f38af987aa13c41b94af78366026c369871f0c06212440a845509c229241e282cb072e0cbc27583c70b46185c07e824495eb21642cb4a019402054a501ca0301252bce36c8a2e945302845144a2d8e9628b2578c58f0f152bbe04787f095db14f412f4aeb8cd60f2a574c0e70e452b9e24481a695cb0bf40154ae390c616a2570c44702b12b7e3cf84fe95bb083430c4adb86f6027a56cc8010a912b5e139868495ab0f9c0804ad3862a00f2568c8330ae92b3e15086ae959b107409d4acb8ee61362564c1eb0be92b1e1a5806e958b035c3844ac388e60632560c2eb00292afe3d4850a957b08643144abb871a02aa508c44f14212ae60af8a10956f1e9c5084ab58a0a2842559c21514212ac62c785ec955f28441af8518955b28440458518933b26745084aab83462842554c02714212a9e2d28a10954b0b045084aa3888a2842550c2491421284e508864d14252a7e50880d514252a76508847114252a6e50882e914252a66508801314252a5e508886b14252a56508860d0a312a4e508836b0a312a462c7806a951f1f345084a8d8b1e0fe416c4a8b8ba2284a544c31d14252a1e0218a12950b20e45094a838afa284a540c2a5142529fe509802d046d240e4818a1294fb284c2d5823694f7152c5094a798d0e284a53bc103142529d63a38a1294e706d45094a71862e284a537ca110592284a536c6dd142529ae5098163142129a650987ab1421299e509862b14212996508838f1425298e50980ad14212986509880d1421297e509883f142129765098211046d296e509861d046d236e46d8a1294b3284c1108a1094af0e645094a55902e284a529c8010a92)) (q (ReplayFast.packedGroup 6 0x70260dc73b00a130be275809b0da619a40f086bf0e7e2c1c26a8169185e26fc27583c70b46082c60d8066985f0b345c88a2d0c6130b633f8aef01b930ae1378c298e7e309e1818bda984b2ba457780dc97d3276404d86d30e3e13ac3c383c70cd204cc2d181e100ca082c35f806717d22dcc33f8ae516d9305646688bf114222744478b3f10162ede25883fb04d2081c3ab804517fa109260bc32901b930764d588bf01361b4c38f84e1078a2ef416580b7039229245258169048a2ffc01b85bb0ab60cbc275878717320f1c33481330352168c0f0880f04160a1c0338243086a1cec0e14bff8dfe22e44ba85111796168c30b80fd09aa192c22d839f023e016c27682630b5e200c5168630979726b44d589a90296096c01283c70a7610c40f081330d7e2f2c26a80fd0f3a019c121873b14262ffc3374bcb8dfe22e44ba85110c96116c1cf811f00b613b413185af100628b43184bbd8596180c42489a7053e20541cb85bb065e00dc3c3847502652e862d181e104161cec0334a5393e626b44d589a901361b4c38f860310921a5c22a86e50ab600dc19784eb0f0e2e641e3866902660c1c0d485a303c20a0c407820b0d7e0d940ca828700ce03ac121884300ee006a602c1a1090a227c44e8a5b180a238448c8bf904d21a644844c0590f20684242889f113a296c60288791206233445c81a10e42121413e8553157a227c44e8abb111e223446e8823074218dc117851504d21fe41b78207096214a436a87ff0b62145c2ae846703822cfc1bc8ae10a121ec445f889114a6248c5d08b7117060a7c5de88bf17060a7c484816916e22f2c60e8bc1003a0e5c19784eb078e168c30b80fd09aa305a60ec037140e242c60e83c5084e06b44db873f1472099c500877d06e530761658c1d072e2eda60eca2f05960e5c19784eb078e168c10580670ec230241b98a0104ce3074517809b0da61c7c3c3813309d60f1c2d1820b00ce090c4ef8b990dfe06a4325880f08b60a1c1cf8843081212044298201059930761378303070e12ac39f89b718392f2e502888d17952ef612289a1134a293c1978bbc97432e840b484e1078a0b2c05b81c90296096c01288bf182a0a7c57b84d5182d30166028b69087a2f8c44f81a1119a22744818a5b090a23b4268820707f607045708b3f0aa62aec5d0889f0342227452d8485117e301404d86d30e3e180c4248b69087a3094611829f15ee135460b8168984b17f438b816908aa2f82611c9e913e227cc1b9826f0e7e13c42e98c2187aa307e4348808976b0cbc5da4c0981361b4c604871e983b26fc37f864b08b60e7c204885304020b3460dc99509022f5a5d0c24514922e825e5cbcb0cfd30662e9873e97c322fc45c855b102a0cbc14f84eb12ea0f1c28886ff0b462bcc30b83d101fa182426a88530c962e265c484089797014c5b68bcb15ca2b3c5f081ae982f1bfc325845b073e1024429860907a2112c4018a2d0c61305627e8681026e22e44ba85110dfe148416786350522016c27682630b5e200c5168630971710245c586fe98271b4c1bb4b69920623345b44bcb95d22f2a608c4310cd12e9e5d3809a96d313242078b68981f184c362860e981b02cc605c11d05b530263018849102a16ec3be803696ff2b645bf4c0785a615625b0c4ab16c12eee4d289a1133e026c369871f0c06212434b84550dca156c01b832f09d61e1c1e386690266168c0f08a13041606a4033880f10aa2eea602c903119a246c2848c0391da070426885fb07f530061ea8a0986da13c43628a0897ff2c641834b73952a2dca5fecad30bbd2fee5e08bbf01361b4c38f86031092205400e85bb072e14b4197830b09d61e1c1e381330b46082c033805d17d31f2c5f44bf992062334258834116d12f8e57d826f13ca2f8c5af4bf795f609bc5b089e517c712ac5f1837297eb189433f4bf381ba19fa5f8c43102652f1e2d7805b178d2fbe0a5825b004a1e7407e84d50c96116c1cf8631023e28b402d880309da2fb613185ae97d704cc033843104160f1c2d14b8393e22e0c1374bb988620f1a5dec8e1111a2ef433f8053179606bc56e8bb897d32a5450886d116e52f9e33c85e0973f168c5cf4b8d89aa13b45c6805a97cb086c4084be389e20e1c1ea85b4977328144708b6d15ca2ee25f0cadd17712f4604d86d30e3e180c4248815059616ec1cb8037065e13ac3c383c70266168c1058bd097bf026c369871f0c06212434b84550dca156c01b832f09d61e1c5cc83c7026606a42d1880f04160a1c5e8c06704862f425eec5d30bf92f6e1c384aa97b31ba4541809696632cc43de4bcb95aa014c5e580dc96e328142838b7097af275c574809b0da61c7c3c3813309d60f1c2d1820b00ce090c4218695050e1564141880f072221f40d4874d1732011c4ef89d113852f56131811f17a7016c2764bd18ec2070a5e7c11f179b016c3c74bcb92621e925e4c81510912e8622a855b065e13ac1e385a3134a26844cf809b1732082c36981a900ce1c7c4078603050e21240e186970ec22e825e3c4ed04c52f16524832f08aa156a5e1c873178309445dfc141140f281c10b8a058066281450a82669773085c50388e117720f142708427035a26dc39f84ab0a0e19fc57780dc977b13ac1e385a301362e6410586d30352019c38f880f02461e1c14381330486) (q (ReplayFast.packedGroup 6 0x28ba5e1cbc3043d2efe5df852c940f281c2134a4d940e29325b7c55905a6074a5e3c1b309aa2ebc4488a2d07d22ce42f984a1048a251459d8b24941310f45044c0f981e1cba470c80910d209ba44ec89d11c205a25b4c24517f312842f948e18366135444888e1048a12842f98b39145a18c2470cbaf128a2c9440d81ef106a0fa43184bb785a6127a602c3eb0005227648188cd0342227c450889d180a2b7c5db8adb0c4e0704258811304d20dbc34c823b110e2a2c4844bb7980a2b7c45f81a10e4212142a9889f113a296c5db88e112361f745b58bf916d21fe4134843d0792001c491893117d22fdc14f84e1078a2e925dbca071782154c6028bb71016142404d86d30e3e240c45f81a10e42121444f88a1113a2aec52d8bc71786281c5e08553117e1424602880b0d0621e45b78ba701361b4c38f8603109222e44ba8b830a221bfc2708a4915e60f140b4824507a20b2c5f08609016e16ec42981c9006e10245f7839f00ce116c192864b026613542188bb296df0a7c10f8ba503920f1421381ad137609140b486ff186200dc00e8397065e13ac1e385a30c2e03f426a864b0c62116c516839f10061024225885316dd2f1e5f4829f174a0f14270842716e22fdc21e8af5105205cc5b48bc7093a0f6450d890b035a26dc4dd873f048a05a451c8267140628041b989e313b6184c6128bc3140e276c2a98ba5078a109c0d681691376091448584e116e2087c0e4809b0da6240c4508abb14b62fc407e84d5165e05a448185d90c62025c5168b390ede10a455c4b2f826610c41e386690b460784105806707ee2cba612c037003a0e5c19784eb0f0e0f1c33481330b46078430b820b01fa019c26a84af165d286e5df8bc10aa622fc5f4829f174a0f142708bf7087a1bd44148af516e214b404d86d30e3e240c18589b1136626d44ec873f04de09140b484ab070e0c0c1338a0314020dcc4f18ab70c26286c612877d0cfd286e01b801d072e0cbc2758787078e04cc2d18617041603f403384d5095e286a498cae30b4e24c40d24b2f8c62025c5168a8316722e44374876f0e7a2ae433f80b5165d286e3188097145a2ce45c8876f14362ae25e3c8dd11722af4447888d06f2208c36a84d30c6d2fa65d388b912ea2e0c28886ff09c229241e28169048a0b2c05b81c917d200dc2dd855b065e13ac1e385a30c2e03f426a8bc69573191c0aa833697d32fc407e84d5178f192c318845b145a0e7c401811f178d30c65f880fd09aa192c22d839f0812214c30483d10896200c516863097e3052c12d80250c2e1e742d18067078e0c945f84c05834230143138bb71232227c466889d1206070425882690d3224225dbc89f0342233444e890303820fec103804509a212c41348757074222fc39084851142296c44788ed084a23744118ad30d06177a602cc050d0606843908bb70342121444f889d14b630c4470891917f209a434c890898632f045038c050d06026c369871f0c06212448188cd117e0684390848504fa154c44f889d1576296c60a8c3116e22e0c14f881517ee10f426481730dea2da40e083d915c22fa44858ab917ee10f437a8b71185a26dc4dc873f04de12ac1c3830304ce28041b9877d0cfe2bbc06e4c2d97ee10f437a8b71185a281c04d86d3117e2e0c14f81ad084e0f141658397065e154c275866903c21afc4858bf7087a05cc13e88a11576296c61784ab070e2e645008c0906e52e662da809b0da61c7c3c3813309d60f1c2d1820b00ce090c4858267060614fc13789df173206a4407828710862b9417d8bd8957300dc00e85bb072e0f14197842709d61e1c0d683c70cd204cc4db89bb0b46078439f824502d2185c1058a3901fa019c1338a0309aa090c21a873b1402070c1b9828701662ae440787af03520b6c096863115362a7c5778a2d17220b345a88233132a2fca5f4ca07117e2e0c14f8b7107b22fa45e08bbf01361b4c38f8603109220545b8801d0b760e5c296832f061613ac3c389b313b20f1c334813304de168c0f0806514222bec1058bfb087a019c33f86f5086a2db45728b7297d300dc5f489b71372242450c873f04de1a642558269070e14a4181826714020dcc6048c2c97d3281c04d86d30e3e180c42488bf17060a7c40a845516e2242450c81ad0d320b2c2138269072e1974294832f06161e1c5f48a11026530c627083c5180a1a0c04d86d30e3e180c42488bf03421c842428553157e2af444f889d1576296c61888bf01361b4c38f84e1078a2ef416586031092233455e83d917a222fc04d86d30e3e13841e28bbd059602dc0e4860310921a5c4d589ef183a11545dd86e514a62f7c2ad8245006e0cbc0b484eb179619a45d04bd1853e20541cb84550b760cbc5248a4b006e13ac4dc83c70cd2168c0f0820b0d7e019c39d8bd10d2a0a1c2ac8283101e0e4434883650196095c0d4872d03a62e644b38ad902fa2b7418c866f0e52213c4ad89c706022a3417a81b1006130c65b58bf916d21fe4134843d0fb6001c102892304ce30c445f809b0da61c7c27083c5177a0b2c05b81c90c06212434b87b5033230746118bbb0dca07cc1228037035a2ffc0b44c31853e205422a8717149617f44db89b90e7e09bc2e983031012189443483d509e20dcc604867f15de305a5dbc903119a22fc44f88a1113a223c48d8509176e) (ReplayFast.packedGroup 6 0xd745c5891d0a1207042648b5f09c20f141658c21065e13ac1e385a30c2e2e345af8af709aa2e225c6c29f12ea25dc288881b0dfe16bc5aa8b8d04c52e2e516880302d2026c369871f0c06212434b8abb115e295448188cd117e22e44488b8b12ea25dc4d389a913d22e0c288881b0dfe0dcc27085af14020f141318267059613b405b805b0392047c0a5839f04b6116c012864b09fa13545b58c2d16aa0b3430b879d1526168c03383c709d60cbc2ad8c2308aa10f460c8a49186613245c082450466070459f867f0d02222c31380370d46106c1c88be90c8e074c50d4b8b82d228b4401844b07a21824429809b0da61c7c3018849157622bc52a8903119a22fc14f8bc3102a07240a5825b004a2e2c45788cd167e202c60a84b10eaa09a43fc80070792256a5c5cb8b17ee1bfc26481c115c2189c50488bf053e28b45c884d5160e2ed42558a3f006e0e1c20d8c430852191a504c2cd14120a7c5b8809b0da61c7c3018849102a2f0c0e48bd7174a2d341228879081230c46224a0980ce082c3ce85a3078e13ac1978a4f048a03f426a864b08b628225d5c631145a200c0b4889d115e295445f88b911222eac48e8c0312ea25dc5c1851110361bfc27085af078a098c16584ed00b6047c1cf845b0c9613545aa86170b460f1c275832f17e63082601c89d115e295445f829f18062fcc5fb4c038aa62f1c27083c505960e5c19784eb078e168c105806701361b4c334827d0c6228b40b48af709aa2e44166871f0c06212440a8455175616ec60c889d11422aec55f88af14aa240c4668c03006e1d845f98509141a0704312875502261fe41b7884b04761e2460d8adf064a2f445d24a09873e102443c4b8b945a200c22583d10c12214c57b84d5171621e2601c89d18052eae3188a2d100605a444e88af14aa22fc45c8891175625d44bb851110361bfc2d7826309da016c08f839f08b6192c26a8b550c2e168c1e384eb065e308c5f9843c96ab1d0c07e8137048a148459282cf03de18d441a869f07d20cec50f8b51829a1fd25b5c3e30d5a1f3c440822d0ac6178c15884330fea0cec50f869f07d218d441a82cf03de148459281370d0209125d5c89d115e29545d58bf317ed2eae5d58bc701361b4c38f8603109222fc14f881508aa22745b581690c6228b459c88af14aa240c60f8af707aa1dbc5f98b5116aa28225d5c89d115e29545d58bf317ed2eae5e3809b0da61c7c3018849117e0a7c40a8455113a22bc52a84e1183e0f141ea85bb175622746014bab806e10a41b984f117e610f2525c9b714952eb6565899d06021b9a5ebc67f13ae048c549848104660b5444582db05060e443d7887d0e9a02cc5a08c3900a22f844e889c913861cfc5eb8a15065e099c1cb8bad059528fe14f8bc30392052c12d802509fa1d0c51f8617149e2eaa624c77d0cfd2d5632380e915de2d52511c9e313d627b41b98a2304dd306e6198a93029e03b433f81e1132a08cc16d87af0166306a623c5fb0519306e60d8a4a988b00dc1cf8bb508b613543254c43960e0dcc50082670606310412280fd0c2e168c1e384eb065e0e5c1658a39078931064e0826e976b2f042dd8397176a2d361e28a07169930fe4dc8a4a970318941818b8104dd2e2637f864b171221e261ec39f081130ee1e88af30a212fde21e8b5f123a2fda61cc023186f147c4214c1b82ae306a61ac5cd101e17bc16a8283099e2a4c18589b11366008c4ec851f13ea2adc0344c3382ae292a5ffcb5f123a2f8a4adcae312b52ece0ab8bb2970727cc39f89f109562e0c1c34b978e8604dc4bb8b87172e13540f780fd164a09124adc8bf1246193c5778028979f0e7c5e782cc92cf0bcc04e4b8393de2e0a5d0c59d012d2e0e5c1891d0c2609bc57a8bcb860608141334bdf93fa27d260fc7170ef617f40d689b713721cfc1378c1f0ba5294e1e28a070359305e33f8915182d2eee5b0873f09560e1c5dd823514192eee4438c29183b2a1404b4bc782d22f1c3184bd19512221a601cabf115e23343c88b3f0f121d54269884a96a32afc48188cd080e0a343fc82070eaa0cc45a84b5796ae2012512c3d506da13c43628a0a943326fc39f89c1137628640cc4b6b957e22bc52a8903119a296c4478b6b144a0e84134858d09622d425b5cabf120623345b587f910961e240c98479180528661378869035a20245fdc5d303e5285e50b845495f709a4003892294231c5c22a4bf3957e240c46685e709922d463c4819303812f864cf89a10bb52d7e5068387064212ac4048b5f0e7e2f841374c218ab60e5c22a829f0e2e30842fe4bd995b6221a60cc717149617f44db8c1898132424491855d098a05fa5ccc41b0c8d30be5248454985b13841e285bb0dca156c5248bb5976a091255cc4eb0cd20782614ca030a7e280450a837304de279c6144bdb97b61cfa597c6ff0c96116a612c09706e6280429f4b61864220242da8869070e2d8250dc301109d2dce55985a116e52ece135805097df127c16980a2984327bc4f889f30c2609bc39f86c50ba60db46104be190d227b45d3c3d50c261b141b64a0d887a081413385b506060f54137836d09e21b145064c2b878a2efc270830b136226cc6154c2397c613841e282cb0ab60e5c22a829f0e2e308c2fe4b6788de2d9a5b2c75d16c92f065e0801c940b28142834a2f8402)))) (q (q (ReplayFast.packedGroup 6 0x18c45168b39064a2b7c04d86d30e3e180c42488bf053e205422a8a550ede30fc5fb823517a22e941e28c1f140e2e2261fcc3f149630cc5ef4bb581361b4c38f8603109222fc14f8815178216ec5da839709aa0cbc27583c70b46082c0338c19130e0b345c88a2d0c61306626a892518320f145038a93183a307c1e28a0710ea04a45dd8be9169530661668b91145a18c25cbc9b9035927365a38a81012d261e4c886470ede2ce45168630970f055c36187c09697191c3b78b4a971313544928631145a2ce45c8876f059a191c4c88a93183a04a443a8bbb17d2191c3b78b39145a18c260ec391111608cc0ab81ac983f0f1450389b703592fa64ce81190dcd2eee4fa89b903592e2e5d580890bf2235c3f5834f158205a45e3809b04fa154c4508abb11722e2c4ba8b830a221bfc27083c5059602dc0e4814b04b60094616803717762e0c4f4837314021bfc4488977103622e44ba851114aa22fc56f8be915be2e0c27083c5059602dc0e489e906e628041fb83250c6228b440185af04c613b402d811f073e116c32584d516aa185c5f885a3078e13ac197855b1846115460f843d0a7e08d460e4be980ce082c2d183c709d60cbc2ad8c2308aa307c5f4843d0a7e2b6c11a8887150a1eb404b4bbb97762e0c27083c5059602dc0e4814b04b6009427e89e906e6280413388b912ea144457983d113e61cfc37f89f11352269c369871f0c06212445f8b89170e261c3b089cd109d2e1e1668b87172e1e3c30b805b0b460f1c275832f0ab6308c22a826f087a30645248b430dea2e041228681026e106c2908647059e18d41488c1710f12e265c184e1078a0b2c05b81c90296096c01284fd0dfe22e44ba85111352269c5c483c709d60cbc2ad84551492091434081370a420b3c31a869f06761d8442781d30722222c5c68a93186608ca5c6c2cd0866098c2d78803145a18c25c4c9f30dfe2dec4f889a9134e25dc4ba85a30c2e1d0c5cb82cd171203f41228b2503de291413184ed00b6047c1cf845b0c96106c5c686469777019c105879d0b460f1c275832f0ab61154524824501fa1354325845b073e047c02d84ed04c616bc4018a2d0c612e2e5d580890bf2235c3f5834f178e026c369871f0c06212413e855311422aec52a88bf053e2f0c40a81c90296096c0128b8b15ee2ed451f8bf7006e0e9c37a8b1b00ce2eec5af86470836312457b88bf160e12ac1c38c4316c205a44578b6b0ec226344c5898713ca2bdc5b88a4d16b626542128ad318520e44445855905ca2f82614caf716e219fc1db8b0701461a244cf8aef03ee091423b80fd0c2e168c1e384eb065e2884614873d012d2dae1668b91145a18c2624c8bf178e026c369871f0c06212414f881517162c1c51f8bab069e2d7c323841b14aa22842a988d70bf22f0c0e4814b04b6009458d806717762bdc255838718862fdc37a840f176a00dc52680890fd605a413e8abb115e240c52d8631145a2e441668b7118912e263b78647171b2a4c3b08a1b139b0ce40e98283072221f4445855917c130b65c186ff117225d4288809b0da61c7c30188490d2e30b426a864b08b60e7c08f805b09da098c2d78803145a18c260ecc1d110d2f8661c8a5394a61f045f08051139a270a624c76113b62abc4f28a931892245447688dd171a0e44445855905ca08cc61c8a5382ae294a5c6c91515d22a4c3b08733131e20dc577847715ca08cc606884296bf2f1c5d585f9117e0a7c5c5809b0da61c7c3018849102a2bdc58384ab070e310c5da8429006d294e4e189fd933e26840e14bbb81361b4c38f8603109220545da803715ee29345e181c915be0fdc1928bbb11cb2e945f88b4d01fa091258dc20b0f3a168c07e83c7048a13ac527832e97172eac1a78169171609f40b484d5163626441668b91145a18c258dcbab117e0a7c5e385531636019c10585a3078e13ac197839717820b2c26a8abb04fa05a43f5808911ca1bfc325845b073e2fdc37a8b6107aa2dc43188a2d10062ce45c8844b0ede0b341e88a930c12214c204887913fa21d41c8888b14a608ca5c5c6470ede2ce4516863096972ce4516863094a71bcc4e28a52986b0a0c43e89c29637135413e8169163622fc5e3809b0da61c7c3018849053e205455d855304fa05a45d587eb011223945fb86f516c217e41a78c3502d22eac1a78b4b02d213545e38abb0aa609f45d587eb0112239437f864b08b60e7c5fb86f516c20f545b88631145a200c22583d10c12214c204887908520dcc1ab84f1182e2bfa5a5c6470ede2ce45168630986b00dc2dd83c5177e30a45118c351322191c3b78b39145a18c261aca0716e230d40d689b70e7e28e41338a0106e62d2c2718aef0286025c33f873d122211da5a5c6470ede2ce4516863096370b345c88a2d0c6127f61a786471582267437389fd0bf200dc58d8c17169530d65498c350616008c1194c1795de20f460b48e589aa026c369871f0c06212445f829f102a115427083c5059616ec1cb832f09d60f1c2d1820b00ce23945258c3f18662f7c3b78b39145a18c2472c2cd172228b43184bad972228b43184bdf952617e401b834f0c8e264411982d511160a0c1c884cf10ea2c6c5ef8bac975705a43188a2d1006112c1e8860910a62f1c13e8553115e295448188cd117e22e44488bab11ca23bc47a890111fa) (ReplayFast.packedGroup 6 0x200c5168630960b05a44ba896f07a22c145798a1c97270ca41df4c4791e629f436483290cb20744623835297372e6c0c44c33919a07025aac907120a245422b842497e320d426e4c19898a102a5e2c69710912396301871e9843236c0eb4b9d973a09ba589c9d716252cae4c7868916560f5a524c4e1078a0b2c05b81c90296096c01284fd0e861a0430b82450b4629241e3845509d6156c1974b7b81b60eec387875b111a27fa5f1cbe31637288c57f4c2d8bf60cc2521c8530c11309e22d8b85970a13b24a5cad11086252c2594a31858a200c30d85af146131066208c2714912c064ce8acb0dcd291e5238b0104dd291649f8b3d02d1283e4bc897712ea25bc1628a0f148a1dd41138a2b0c36290c40d4bb580be299c3604a0b93de27a4500c20514022bd45054b7981a22de25c5c3eb05cd2f9e58586f2961b2a4c3798b0b146d27f64fe8b0d146d269656d89a5133e284c4278be703512eae5d585f911ae0d3c5608169178e09f42a988a1157629544488b8b176a25dc5c1881b09c20f141658c2d016e00dc0e48b1b13e209bc04d86d30e3e180c42486970f6a066403d89f30e7e012413d82c7170613841e282cb123a27bc3098b7b120622fc11d823506de3084362876d065e0db427583d50cea0f1c50c88690b460914054861701fa1dbc472864696372c6c0a5825b004a1bfc4ba8bc504c613b402d811f073e116c32584d518322b7c192863117a22fc45aa4c1980ce1e745aa8630978b22e428885af100628b43184b1b970613841e282cb016e07240a5825b004a2c6c5e28b8309c20f1416580b70392052c12d802509fa1bfc45c89750a2226a44d3897912ee1d84427833903a60a0c1c886910ab227f41228a8d0d0203f409b86170a42168c16783c70c6a13ac34f832f0676156c22a87170ef6306461982cd0866098c2d78803145a18c25e2c06704161e742d180fd078e09145e284ea96371bfc45c89750a221354325845b073e047c02d84ed04c616bc4018a2d0c612ed65c58bab0bf2235c1a78ac102d22f1c13e8553157622fc14f8bc30392052c12d8025176a00dc58d8bab0bf22aec2a9827d178e05a4560834f11ae2e2c5da8037117e0a7c5e181c901361b4c38f891d12062e4c5c48b93175617e455d88a10aa609f45e3816915820d3c3f588d701122e2c5da8037117e0a7c04d86d30e3e22bc52a88cd152630fc5268af716e22d845fb83a7046a1bd42e78761174226244c5898d16b610945698b070722079c445806d0ab20b9461c8a5313ba278450a8aa10a7e258c5d2884304862a42583c8bf053e2c1c5de8b4d048a03f430b85a3078e13ac1978aef14412e8657b8b0709560e1c5b08b71149a2a4c5e181c9124a2e841c8812917762a4c4cf89a11882070c18180b314061ebc5d282db04652eee12280fd0c2e168c1e384eb08620cbc25c839705960f145df8a07177627ac137830314062e9411982d505b60a0c3d7887d0166210c0288c3904860c2c4e1813317a22a1c1ee8005074a106261fcb93175617e455d855304fa2f1c0b48ac1069e1fac46b808917162ed401b809b187e2dc45b08bf70dea173c4e689910c8e1dbc59c8a2d0c61273654988bf053e249448e86d30e3e240c4e689cf13a227b460f861305962bd41cb8205065e14fc3c38761174a08cc44582db07221ebc3a680b31682210c489824302662a245778342939b05a4481876117420e444e686470ede2ce45168630987f1b4c38f8603109222fc14f881508aa30fc3b78b39145a18c25c4c2cd17122dc45fb85cf17be262c4c68b91160e12ac3b0838716962d345cb824504de03f4181861704ce168c10283c715ea10c43098c2b16e52d2e45f829f05960e5c19784eb078e168c30b80fd048a268c4fe85590722246c5de4b9189aa2e44516863097bf22fc14f8b8917ee173c5b08b7117860724492890317be1d845a583910ab227f412280fd0c2e168c1e384eb08620cbc1cb82cb177e30dc6158aef06852d2e45f8bdf147e0a7c5268903139a191c20d8b91145a18c258dc06704162c6c2d183c709d60cbc1cb82cb078a307c270873f16c22fdc2e78b4b09aa30743b7864713222eb41664c1d967228b43184b4b917e0a7c1cb82cb172e09bc1e284e109560e1c1818a0316e2307c527816917be0b345498b4b0722222c17282330de627144e182bf10be19fc04b89130b3a28825a5c3c509c22dc460f8903139a2d2a4c3c76f0c8d2dce57787e1168e244c33f4b97878a281c5cb4c2b977e2a245438a81026630ac1858243140627645b980969833014413581ac986f244c48b867f06161b4461b4bdf89aa2e4451686309497081429f4b89917e0a7c57b84d51759288648188bf168e2a1c5104bbd814622fc14f892512060b2c1cb832f09d60f1c2d1861701fa09144cf8689177a2a245778342974b2b94240871d0cfe025c489859d08ed23964928aef0b0220f404b867f1502244c1a14ba19526222c2ac82e5046630e457284810e3a294c33f8a15122611dc29f8ba0939b249443a812917d22bbc2c0883d13ea19fc50a89130a7e27325c9cbab0bf22aec450855304fa2f1c0b48ac1069e235c5c58bb5006e22fc14f8a55064a18c45168b9315be2f0c0e48af717ee08d45e888e4972713545c98169175617e455d88a10aa609f45e38ac1069e235c5c58bb5006e)) (q (ReplayFast.packedGroup 6 0x112a668c2270c62140c1f44a2d844e18c430d8a2c999f089c281810697972f2c1374bbf84de0b1c13d489b86160a7c5df889a999b0c2c01b8bbf0b752dd65ba830a96fb2df41854bc1853e00dc5e0839699970a7c1e2889a97932f2414f4a3f947e0a2c14f4c118266078460f8c10977304cc60f8bb89417282c29d81e096cf09140338b670f3a03f25d8c245176203f24ffc02f0a21303e60783729497292c04b4bc3978612e420c4c1380ce304c4ff4bfb8e7e2fec0d64a058e7e19fc50284aa97bb2f7439f4cc98ef606b2503ca070359294601b83c50b752e665288b98921317ec40c890891db17ec26888ec998f17ec0694cc58bf60d4a661c5fb0d4129b626282ed14d9330626281d8997f13140484cbd898a1c124fac11d0d5227d24e1c11d08d6270a4c7c11d07ae263a65dc11d111132e61f58187138532de1f580f1131d2a361f5862d151932d61f5838099670b4c17289c299630b4c0578a8c995f0b4c0fe4cad81721c2c5364cab817204ac47648cb81721ae44654c3381720a146194ca981722072653c0b90ac9329605c81ca99471fbc3b588ec968f1fbc20b8b46994311a433b898e993f11a40b28a8c993b11a43394c9b85e6133c4fa4c9985e60f8407d489985e6194c44c4c9785e6032a64ac2f30805324e17988509923150c34c8908991f150c0fd88ca991b150c3ab4c8b8a8618e2644c54308f5248e26982df1245321e269801714d9321626984e71195320e26981df168d32062698755186531fe269857e98fb134c08a4c7b8c62083c13b4c798c620df41f44c778c62200c5164b359036157c18d813c97e3206c2af8bf1166931d633c876913e931ce33c800f13852a8633c87d3154131c633c849b131d25ee33c821d12f531be33c8557151931b633c857098d71aac5a34c698eda2d1a633c12f168d31962f58b4698c7173c5a34c61819a248a62fc17f12453176233892298b70e6c4844c59852a29b25a5c6b71695315e0ee88ec98ab103c4764c53822630ca628c6931865313e2588c32989b13246194c4b8f06232a60dc14711952fce21688ca980704a44fa4c31852e27d2622c41313e92f5e04c80fa94131c044e1495b86922a8260ac733131d2cfe0b3897a97c31ecc4bd4c298a1a2a325b5c6db1011310e41d85fc989306643da4b5f8da6026a5c6c37d020d305e31a8290945f214c5174bd188422f425c0c77517a30d345134af5957e1a542ac8283072218bc008845907da0e144bd49fd95a227f2571cae315e9269657189a498732b4461c4a1b95c6286a56dcadb17a12d0e56d800495ab2b541324bad95aa19ba60ecac10b6530de55f845896e72afc3dd4c2b957e1bba5cbcae50a712d2e477842a97232b7c0fa4ac7958e1d125efcac709492d06576843696732b6c20a49cd955a065a501caed0c752eee56d829894432b8c4274add95ba03825a6cad103852ef65688050913322641dc4ba595da215a50acae50d99294e5718860960f2b8c2434ad395da0aca5adcae901b92636574847693172bbc191498995de012a5d0caef0ba92fde571802896c32b442744b7195d2196257bc90b0dd1293655f8788987f2b543104a19952a01a2613cad10bb52cae574804696432aec2284a7f957e05ba507ca7d141d28765658a1c9867240c6194c21958a30825f4cacb17d1284e56d8a129523258c5484b4794fe2d1a5dacaed17692d165748b449883310419a4943955e26fc4a189a3133e276c590829312be0edc1098b2b08d2237428d846097ab04cc3c3871e941f2b2c02c81ff097d28c651584a71462098c0b44a1f9336159c4af8a3697f32de42f986ff0366128426a8bf9143e192c0f7810708b6283c1cf8bd502d1287e37f8a1f0c96309c3364b7b951a0bcc3484b638b8621fc17986790df2126c4c7895911ba1182449c95908c12cd6293824b07762cd4449888f16c52cd659a8b7a96a318d434f833b16a12d9e012825b1417052c60fc1c917872f0c05b82cb183e099c50583c516ce138244dc2cb072d2de637f8b79160928fe2c580870906110c2a389fe949304dc528ca5114922e2451f4b6797120a7a528cb83149127fe0b489ff068a062c3de80bb0986214c30483d114a207bc5fc86ff16ce0c4c1a249ff807617cc18989fe967b2cf42f984a1128a091259ec169127a2cf24ffca4504892fe6592824495fb2bf45fc89fe95fb250c12249ff82d224ec59e4a27944e27fa51dca3b15fa226c4478bae9477225c620881a975f213451a4c4198822ebc062878505b12ebe5d786f70d9e03125d7c0010f320b62620cc41175e000427c82d8975f1bdc15e80c4988303140a482d894572c940f78945128615e441a87751456206a519c93f16f628cc1e8816894032b943f44b5d92de2d7414f89bf0e7e28041338c4108aa205442486030e3e1b4c04d8bae9627268c4cf8b12975f06cc26a8b2503de1bfc325845b073e047c0b4805b175e13b41318a3b106a0fa43184af58cae1e440144b5d92d2247c1b98a450be600ec2a384430906021c2c589210dfe184c5ae8af50f6a13c41ea8a1896bb25bc4b6896b0d2e0a2c424829f0c0623140b4871f0a221b4c04d8b5c94732b542474c1f878a307c51c873e97cf2b145498abf17ce1bba457c521059d2e26490891f17c528a65148226943b29f407488f303a12bce0b483d10896) (q (ReplayFast.packedGroup 6 0x36f612981f71af936e66dc8bca9b7728ac56c8b8519aa31e26dcc77d0fc235f26d0caef137e30bc5ed8a0d105227045e588f31b42337c5ce80e904a62bfa5f1c915137e30bc5ed8a0d0dea26ec4da88f7140e2dd439e8a8319d626345b886e10652318c5f14db38c1636ca6dbc59d18c52b6e3db8ada9acb266c4ae8aad0ca2275c6b28b13153e32841094db597960d5c2148d7c963713dc2ce8b1a9b6726fc6178bdb141a1bd44dd89b5131a03e46b04ce591fe368265ac3df1ac135964b086511aca32d46724db1887e0bdc58d4daf887e0bdc6b94dad80fe050c1548d7e9b57361c6ce4da999aa31e26c1c3f317b136964b78da4928329145158b99130e25040d98b5f11ca2f244b78d829b37364c6cd8b2e9b4f36444338b8d199e33544b78969170a27fc6d2c8c51b3930366068c269b472b645c24da194f2283c6708aff003e288a6cfc9751b3b2f245978d9b91ca13545af81b29ad32e345978d689b3331e45154d97833a35ca6caccd518f228aa6c9cb8917062f226c8c8af16a1363e21f82f70e36345a6c6c5dd16b52db648a8b6c95130e2c5448c629b17246c6314d8999c223e45978bce9b0f27bc4f48d85979635f66be8b029a4328ac6c08b089b07360c4ba8d211791360e5158b09165e2e146c0cbed11722cca6bfcc25149635f648e8afe9af7219c6688c791af322e44ff4d779166202c6264d7591e61c9466f4d7395fe2be26b8c9151319268e4d1899f13ae1a226b7c125183235b434d8ce096232c445a64d6d887a11f415c8c009ad730bc23e82b917c535a65c28cd49acf25a45158b0917da2cbc5c24d659346267c4eb86a30d112f464a28b25127e2cd659a8891112a225c5e84d6399aa2cbc5c24d61940e2dd26afc9bb1a5d357647a8d5b81fe29325fdc8fb06e22632607ca45178a28fc4728c0e9943328446e89d308d2146c4494c49989226ec4df8bfa9ab32ea437a8b5f173e2ae407c816b168a33ac0298a8717c5355e4b9897118dd35564d78b749aa7344443388c7118a22fc68189ff12e625c44b48baf19a22cea6a8cb8909c1353e47d88ff15b22f3a681cc791a0628b26a6c9b9140d352e45f88c517da28a26a4c2ff19b92b665cc8b2e991725d464d4b918d92067458d4c13982623942ad8bc9065e2fe45d48b9e96872f645a18b91074a0a9c6458ad897232f645a183a51721351e5f68a2897d7264c0f68aab10be28dc5858cd696ff11d43b08243169a284c33d8b7e983f307c0c285bf17d534a666a8d289a8b23845ee4b3399aa2cca6a1c91518a935061de834f13fe2cca69eccd51a7934fe5558948987730ec66988b9145134f65168d3918ed34ee4488895109a2a4269cc8b917d928fe5e28a3f11ca2d7c5fc4d378e7a33aa69ac509168d34ce5458cea9a630bdc6314a25887a28925beccc916f934be5038a5096d72cc45bb4c0f96be348a5dfc829087a32a457c8a4b003e2a046354c439a0e248448f8c4317ba2efc4f389ed181d341e6838921123e2dac47089e513d6303a696ccd5118a22fc6944d2b98f233444b489fe9a5331dc516896917d9349e4838905122a1092692c8c5187622fc4b48cd31451348e0d98b6909aa34865c78a309a2b34545814d1f917e28a468888c513fe2ccc5158bb117da13545c74d1d9a2223144ff8c7718f22fb45158d0f970a2ec46874d1b963e00444af8a369a33248448f8d179496309468ac9e315fd25065cc8b2f170a231445f8b091a1334245f64bf197e225042af85790279250649e89411469344e4ff8a2c9a2322bc5a84d0f89aa2cba686c9b113b22d8a685caa719b128c646288bf1461342666a896916652bc646488c71882073c5784d079242247c21e8c009a0b341446388c5117e33545f6897312e225a45d78b331675341646388bf161228a4681c96d12d62cec5d74af1909a015c5784b0d93262b145864b8180ae10143ad881b06362e025e8c057080a1d6c2af803f17a1340653e8acb05fe12fa5d9c41f15a22eca57bca5d0bf6002c57b4cff91ba17ec28a882299fb2974262887715ed297e52f84c50bae160a67dc9d307d618fc4494cf994be02e43a8858299ef23743f787bf104533d652f8543009a160a679c8dd0a860e844114cf194ba134c2de8af699df274c33c80c71125273646686790e2a2732676ca5d03022bda675ca5d02e62bda674c8dd045e208a673c9d30756224a672c8cd078627325aac60b11622d52591c993158a2aac4af8a93157e15dc206871d164608ca5c3ca93158a107c5c34a3d91b62b1451e4b2991fe2b2c5944bfd920e2ff2575caeb0899338e567830c99c329f4565805899bf29f4565833699bb29f456581d099b729f456584be95872b0c2464ac995920cca4abcabd12ae1e3266cca93158a1bca5a7cac5169d25265628a931291335e5628a93046522de5628a9308b92c9e4cd8abf164d2b6656c88b7104d2a4602b84050eb615e45c04a5994b219e42f88a9095632b344cf8ab0944f21343ad87d9144d286648582d303ca2862521c90b0cf217bc50c4c17921604d450c4a498dfe060c52485210b8922be37f8a49115d2f3643c82cd182e2f325e9c879182e2f4a61ec879187a290a5b2c87901762d925cac2cd172a0cec2194a2f859a28bc05d84c297db05a45f68510987730ec0b44b5196a205a266ac16904c60b12669c16907a2) (ReplayFast.packedGroup 6 0x277c6648a1097bb2f1462489df17ba284251fc86716a322bc5a84bc5978a23945af8a3f1a46349244ac8951122213444b8a9095fb2bf459e8d88943328640514c0d84d6107c6f88157181932de54a89d9196d343e45e88c31a1e3422719cb311762261a718cccd14a235264d78a069513246c5444ddd887a37a452589e31bb9294e24987c315de294c6d64dc592be0fb41498b72930310344af8de7130229fa529cda114a6371457c4d9791fe283c6cb8ce09b7725744c98dba94e329c46a44a59915a1e442fc8a4c940320dc6384dfb8cbe28925b5ca79141e338400f8afa965b2cb45954a2f966228ba59bcb3718ed277e4ef8b6b16be37ec4724b6b96d625c44b989df175e34ec5b48de493bf2dac4ba855b065e2ea45d88bc716be23945e484d5165e2e1445f88cf1a5138be4ed8aaf12be2a4c4c98b6314fd2dbe23a8325020a2d345b78a209487050c5fa4ab7956e290a6f7c1ed13262a4c4af83cf12d226740858aa71bde38bc61586c3139e01044ec857b13ae21fc0088b8b19662c3c58f8caf13be27744a48a010ad2284c52c4e2f92be26740858b6318552a5e54b8948966f2cdc6694e2d92323152715c777027e31c2680c8f31a0138266bf8a7919c2283c7044e29938e2caa713cb4916ed38960ab8c269b1b245447b8d8c9c270e4c26d83a30902384c0988c269b7f23d40768dbe9b1334ec5d74ac5958a29dc6c44e239a7628d2710c5551825387e48a84ef16b52d8e5b1887e9c3b264c5ac8b1f1c2600444a78a7e96c7378c5b14e1b92be28da70cc151154637ca70ac151129a38546154e1799ce305270ac5c30312325458b8ac9160128e607b8a3896d72dac462855b065e2ea45d884d5165e2e145f68c7696d72dac2ad832f17522ec45af88e5179225bc26a8b2f170a34f2709c393177a2ecc0118a089c231e445264e0f980a2e1c4a48023197123b608d828d19e623b25b2cb3116c9336e47a8725077a336a5b5cb6916d5300e2e68b1f180a378c4ee8c0299cf23746734e0d81da0f945264e0b97fe20a457f8b911439382600f8d729c0f0ef46ae4a73954e2522604c8f7144a1bd46d78439131a2d14489891106523022702ca731c093656490891f1b2938163d18c209c0707c41268d469c03195c2fc8c849bff13545c78d3c9bf7156c1978ba91bfa2f244bb8979175e34ec6fd8bb109a934ee69d8897167537f66828b85165e2ec426a4dfb961237ec45f88b9165e2f245c2897517d933b666e8ca919d937ee6fd8bc9118a2cbc5c28d089bf725bc5c78b329bef37e46a5897312e237da6fcc96d12d637de69d8a349a1334245844df592be10342bb8b0b961629fa6f8caa71be137be0858dee982f217c4a48b59182d2ffe21e8bfe9b7719441c28dba9be337c46854df399b237c613a88b69b7728dc5868dbb10fd2dfe1928b7e9bdf2a9c5f34ded92c22a3c3eb89cc9bd700245804de995f2007c5254de7881a28da4adcb6916d72dac63b49dd93ba27844ad4d2b966e34aa6f2cb0916d72dac6694de393a6273c6384de1909a2e026eec155174d34065388d009bbf055457f4d2b99a628a269dcd3b16752fc669d8bf09a4b2cdc6924d119a22219c46288bf1a5536466c88a2b1bbe37746c88a2b1af628ac6d28b8519aa31e26efc9ff18f137766728d91145637746ef8d91145637846ee8c2f137e2f6c67283bd1bc62b644e08db49bc728ac5c28cd518f137864ff8c789bbf357c32b89ff18f137766c8886718f62f426edc67d1bb324646754dd7996e33ee46e8cfa96fb24646994c0f981e26ec4da854516f935e65da89331689369e5c68da71af2335445f8d9f1709375621f832916b5374e1ab84291449374645f8d9e9b9f23246cf4d799b222e346bc8da69b9b298c5308c549a3b22cc4798ce119be299c53280e91866313c57d8c13923631aa6ccc8c71b3d33966728d99170a304c45f8d9f1a3a36446bd8a2a9b3333546cc4c139a3a36444338cd1145534d628488b314ce299469a8c509b3b25d46ce4a318fc21df45124d9d946236726cac7e10efa35ca6d5ca471b552c2e5858cd8980310f40ce86c91801359e6d28bec9a3b33944b4896f0ab60cbc5d48d1d179223945af81b309aa359c6d28b851b2929162ad832f175229145cf8d2318252efe48d8bbe9a2b2f2c15c847d1a29372e47c8a77141d37265e5814300fe35f26ddca9b139933964df8c2f17b627046728dc7173a2bbc6dd8a0d0dea1f0c5e58c0f189223844dd89b51b9228340a18d6b1b593726502891509de36845118aff140e2dd439e8a831a6e2d1432d893717ed371e5e5853109c635f26b5cda116052d760a1807f16b933965158ce51ad62b645c28cd518f137163278afe99cb22bc5e98cd518f228aa6b5cdbb138226fc6178bdb179628344798d6b19ca37140748a6715fe288c2aa8d8a9b8b36ec4df8c2f17b6283441488f31ad633826e1c9bf185e2f6c50686f513822f2c4dd89b509de36c447b891516b626341948a0715fe2dd4511890d1b8315546314dbf8d062932672cdbb137e30bc5ed8a0d105235ac66f4da18aaa246c42d8da09b7726fc6178bdb141a20a44e08bcb1466357c6da8db9140a36ec6de8b9d19ca2b6461e4dbd9b7a2f2a6d0ca8118c536ee4e089bf185e2f6c6af8db51b4236ea6dbca811b6d2c6e4e089bf185e2f6c5e58b1b17c5))))) (q (q (q (ReplayFast.packedGroup 6 0x38fc4bc897716f638fc4858e4313ae2e2c5fc884d183e257c4cd887f146e12544ba896f055230725bdccb116f6028c14e8d3298db2e0c4ef8a171c8631b44ef8b8314223324721899b1776275c5954c6d93ae242c721899b1c7e2cac2548c6d163a2ac471d4d83950633ac720887b1b05307e60f8b78971731b458e8d33956238ea5ddc97912ee2eea5d0cb8313be28446648e43133625e44bb8ba10c2a34cc4eb8e429a6734cc5ee89a91706277c5088cc91742390c30a8e3515de02044cd8b8b02c22b0450b89ef13d227c447086b51afe2a0c48c8e3f112e0b5c5fc8b5f135627244e589c715ba2c141368a7b19d62e945a0887b0a822f0c5ea4b0597ba22bc4af8e43133627c44708b0513e625e44bb8a1315b238f45e98e1d1799284e721899b160a27cc4f8897912ee2e1470e8bce9a672cac5ddc2790e9a327c6038bba9c3b2cf42bb8b4f112a2cec70e8a3497432e0c4ef8a171c861ad471f8bf912f225dc5d08bdd123227c4470889713de27a45d88b6717721edc699867d0d6a35fa5d0c4d5165e2e1459e8895167628d45d78c1f16f1360e5dc8b9e950b295c0068a850e32360a721cb8313be285c5ee89f11706277c6c38bf51c7e23842708bf91c862e8456b82930b2629445098bdd13d227bc4f888e11b5e225c37a8bf916be03e45a28e4115162a1c6088af900a62bfa509cb9f16ce282c26a8b2f14252e864ba896f17422f744f88d8717ea244471f88971772391c5ee8e4312be39344f88d8717ea225c37a8b0512f225dc1ef80f916ce13545978b85179e2cf44c98aab112a2cec51a8e4b03da2c7c0088aef14fe098461e8d8d1415391e43d8d3297432ec426a8b2f170a34f2509c9e913de36bc44b86f5160a363461e4e4397ba22bc5c189df142233244f88d8717ea24447268e3f112e25e44bb84fb1c862f745c189df142233242068e4d09f638d426089f11b0e2fd44888e3f11c2225c5828b771352269c42684db04d62ef41c98b5914262e847238a1b15822c4471b83df1c662ee40c28d3297432f747268b8313be284466484fb09b610341358bbd07262d64509869501662e8408e83c097432c5442689f11b0e2fd471a8aef0502257c71f84e113de27a45288ba11706277c5088cc91222225c37a8b0507a62d4c11a8ba917722f0c545818514ae1e541f98bd896a72ec426a8b2f179e23ec1ef84ef13192e865d0899714fe09844a68c9915ce27442dc4e4398de28d42e68d3b167a2e1459784d517622ee4545887b19d60f7c5f7cb9513262aac2bb8cd694272aac5c34e3592f225dc5f28a8d1777136c1358bbc971702fc4d489a712f225dc51084c117162a3426d8e1a9c9b2f744f789e913e22e0c4ef88e11afe361c5fa8e3f112e25e44bb8e4d17ba27bc4f489f11706277c4708d7f1b0e2fd450b884d112e0b8c69b4e4d946a34ec59e8b85165e13545d88bb9142e21ec69b4e2989ee0ca45b84e3f97ba27c44708d87112e27bc4f48e3f1c5221347268d7f17763934714895f1c7e38d44d689ab134e159c4eb8b79159a284c5f7868897772fd41718d3696f32f744f789e913e223846bf8a83112e2de45728dd896f32f744eb8567133627bc4f489f11706277c4708d7f1506257c5088cc9112e2de45828bbb13362a0c5c189df1422332444b8b0504f22d647218dd916ce09b426a8b2f179e1b0c0f68b4e97772cac4e58dd90cfa09b45b384d5165e2f3c61e8a9303da2d3c2e68b1f0022339c51b8c711582267471e89869c9b2f74714895f1706277c5088cc913e223844d589a712ea25bc5768ab51c9a266c2b389d71776159c4cd895f12ea25bc39b83db01e62e2c5a98c9d197628dc50182230d6a30725ddcbbb15362a7c54e8dad0d6a375c07785cb183a2e6c5014e4d9c52213471a8e4d15563912726ce4d161e26ac55a89a717762a7454f8a131c5221345c189df1422332471a8e4512be264c361879b116e2c7c2bd8e169c9b2f744f88d8717ea27bc4f485e107ea39344cb89931742391c5608e389c9b2e0c4ef8e29109a28446648e351c9a1e6c6ff8b2f09aa2d9c1c48b109c9b1734714884d1c6a25247224b9b973628da725cb0515ca0f7c07c8b6709aa2cbc724cbcf132625224a3cbdd115e27c447088d113de27a44ba896f1a7a2e1459784d516ce03e46048bd2946f2dcc4a38a369c8f26a44d38293144137fe5828dff179d2fee45788970dea25d44b7843917f62e5469e4e459c8a13545b38389115e25d44b78b951a7939165828b2f1bfe2f3a714cb5112f225dc4ba896f146a35ec69d4a0386ea266c2b389d71c52280a721c897150619f46ec4e4182d6376271fcb83142e277a6ffc97512de0e245b38dfe9c7b225c41489ef13d223cc7044e3b935a269c4af86889c732f744f888e112ea25bc5888e3715b22e1469e4e37912e20a44f789e914ee365a588c8af12ea25bc5ca8d3c9c6b10344d589a712f225dc71a84db04862c4271aca8d0e6e090c5094b3d961225d44b78d80912f2f744f889ef13d228944704d3792222a0c69b4a9197ba27c46c389ef13d22b9427d86151afe2fd4541891119d52c464ef8a1117062c441358cc89b1b1cac6c64b119356269c5888a129c0b23c41368e0497e328ec5f84d25961238cc5bb8cd29ad335a45e84d2399962f6c2704c4994a226e45034bdd86422f744db8bc51892) (ReplayFast.packedGroup 6 0x13844f789e9152235045288d971b0e36bc6b88acd16ce2f7445789df17061384528859513d227bc4f888e11b5e2e1459d88970dea20a42f388ad1c3e2fe44c88bd315b2108c66f84f514992fe65ee8b8313be28442708a5113d227bc4f888e11b5e35c444b86f51c3e332457388ad17f235fc5728b3b167a16545d487c30bce23444d689a912f225dc55d8cd70b9a0b546378b19109a09ac361888f11222eac64c83d317862af45a889df17061384528897512de195c4ff8a2c957b293455e8a3914163834383805311962fdc2aa8c609b0f2d444ef8b8309c23504528897512de361c2fc865713fe28b26c3cbdd13e22e0c4ef8d8717ea2cec5488b8509c235045288d9715de2cf470482031b9a390c4ca8bb1112e179c4d689a912f225dc45687911b7e2f945268a0b16ce2af455d805d175a335c07b8c6f0b992cf644b882914de2a9c56c842319c137364578bd31521365e4578a9111ea2f4a5f2cb8313be2cec721899512f225dc2a9884d157631bc5f24e099706277c59d8e43132a25e44bb8b1f129232c25f2c5cd19ad35065ee8d4115222e144f888e1112e20a44f789e917ca20f435a8e0915b12f964578a9117a62f744f88b8313be361c5fa890115de35045488b8511c2225c37a882913de27a45f28bf91afe160456c8d9719be03a457f8af9122622b40a78dcd0e6a2d6a5f2cbdd13e2361c5fa890115de053c5f24d4196a22f745488b8513e22e0c4ef88e11b0e27bc4f4897912ee25d44b78d4116a22b045488b8512ea25bc59e883d1a252cf65ee8b3d170627c44ef88e11b0e225c4f789e91352269c5fa8abb0aa622845b38a8d14420fdc50b8d7e9a832ebc69d8d4115b216046bf8aef107a2fd44808bf9029e2f9644b86f5122a2632689cad9077a0d3c6894a8d97ba27c45c189df11c2225c4f789e9151a0fdc6bf8a179a6e285a546c97712f213045468be50bc22cec4f989f118722ecc6394b3d8ec2154c5b34a9192ea25bc69e4b3b915e2cec5ca897512de34f26dbc9131b6d382647e8e0893572a0c13682e319d52cee71f8b5112ea25bc6bd8b3a9ae3225c37a85951ae12cee4bc8977112a2cec5f8827d175d2b7e59a8bae9c8728441048cc89c7f38fc5c2897512de34f25fcc73d142d2b3607c8a169c7f2e0c4ef8a1717ba2e0c59784d5176238fc5668bb913e2277c6c38bf917ea390c56f88e11422225c11a84e113de27a44888a8b199226ac5b3887b1a6e33ac5488d7f07be0fdc5288b3d17b2213259ec8af12f225dc6378a350b9a34ec5f78b3c93572a2c48886eb128f03e46754e3f97ba27c45c189df1b0e2fe45fa8b2f09aa2ec447088970dea13844f789e915ae164c149840d141629445b38daf142e03e45a280531c822bfc5438af8959b2f744f88b8313be361c5fc8bf5165e135472188e1112e13844f789e912f225dc5668e3f17ba2b344f88b8313be361c5fc8bf51c862b7c470889705ae1bd427089ef13d225e44bb8daf128e2f744f88b8313be361c5fc8bf513d227bc4708daf159a2cbc26a8bb11752390c56f89ab134e12bc3c08ab516ce2f0c21c8e3b176e2ce454d8a1717ba25dc4bc8cb1163e27a44f789f111c236bc4f9890b122232cc5fd89930f36252271dc8970dea030c5c184e1135a26a405182031c7627645ba816b01f22d145b08ae7159e078c56a8a0a928f35fc4a38cb1014638ec4ec84ef1b422dd457c873d1af22bfa71fca510bb20c946bf8b671c7e084c64f884d16f2285a71fc8971706138471d89d916ea05ac69b4b798b7e34da4a3cbdd13e2361c5fc8bf5112e21344a382e31a6d251e5c18a1713bd2b365ee89f11706277c6c38bf917ea390c470889709c227bc4f48acd00ca04c45ba8d371afe17644a38a5097f32d444bb897917f228d469d897512de35ea5fcc567115e277c5c184e117f22944426899b165e13545d88e4315be284444b823512ea25bc4af89d716f238fc50c8b7519922f645dc84af16ce0e2469e8b95152607b455589490d862c346028b1f01de339c60e899d18292f661718a5707e62a2c5ec4a1997ba22bc4ef8a1117062cbc26a8bb109c22fe45288b791c7e275c4af884d1336390c56f89f111c2225c3e1823513de27a44ba896f152a2acc50c851f00ca2d9c5dc836714ae0fcc1c48abb15b62be457f89311582287c5f58d0d172a26747018ad89433286471d4b7997ba21344f88b8313be23845088897046a27bc4f48d7f150a2ee45bc89af19912de65ee89ef13d227c45c189df11c235fc4eb884d1422225c2708b7515060b8c6ec8cc916f22b9412184db04d638ec5ab8c269c7f2e0c71f4bf997f21ad45ee89d712be266c5c18b2f09aa2ec472189f113be238444b882913de27a46bf8e3d146e21fc58e8e3b159a2bbc41e8ad914f2287457f8af915122ee450b832516f12fe6457897512de2f4c69e4e3f86ea332271ecac102c238f456c4e439c86159c5ee8e431c7e27c45c189df11c2284444b8bf913de27a450b8cc912322e84572861506ea360c6bf4ba197ba277c5c184e1174229445088cc9142e390c4cd8e3f13e223844d589a912ea25bc63689c9138e02d44af8b7b1c6a03bc0408add1716213426d8bbd07262c5451b8ac1183a225c11a8bf916be27bc4f48dad150a2f546088bc30b36294a5c5c97912ee31bc1438abb17792dee72189d71216)) (q (ReplayFast.packedGroup 6 0x10f45ff8af909c223844d98b74949f10f46838c22972328444efca2b13bd291653c81551439334663c88bb118233444b489fe945728ac5228aaf155a2e44527894519ca2b044e089bf1b4626ec55d8a1f0b861f846454a459722293c4eb894512be29144c98a93138226fc51589691b4626ec4a18ca10fc230c24ddc9bb130928ae527894519ca2b045158b511b522c745c28d65137609344ff8c789b532e4456c8b851b512d465a88a2a97232e445ae8a4e97232e445228aa7133a293c4eb8ad7128a257c4c98a9319ca2b045b9899d149e275c4a2895f148a264c5498b6296e737ac5b94a4f949e2e1466a8c7914552b5e4a28567149e2e146d44945928a2e1456b4945928a36c44ddc9bb178925165278945107a2b624a2cce5128a2c9449f8d91069e28fc59a4d919b2225a46688a2a978b2f146af8d9a949f293c4e089bf140a2fd46178daa949f293c1978ba9171230bc6d28dd11a42347c5c28bc911ca2d7c0d984d5165d37465c48c2f1b4a28ac56b8b851ba233424c2cb85163937ae6eb89851bd536965c48c2f12d228ac6d48b851b4a27fc63c4b9196a228aa6d4cda91455368e5158ce518f2334466a81f11b45370e53c8cdc971326fc5ed89c117122b5c5c28bd31b362b646da8dc31abd2e265c489c1137e2f6c5e58b9111fe24545ff86f51c1627044df8bdb17962e4447f8a7d122a2ffc37a882906522bfc5118a6b1b4e27044df8bdb17962e445ff832915fe288c54489bb140e1bd46c688ff122a293c1978ba919ca2b044da8d9b165e36cc5f18dc316ea13545ce8d5f121a06cc6318b5f173e2b8455c8bd510aa0fdc3a489a49b4f2e1458e4a6b931a1c4c0c98c6314ce29ac66e873518a9382e5ad8e1f0326382c5ff89bf17b627045118c6315022e7458e8b851b3636f46af4e0b9c1629e458e8b9d170a366c6de8d5e97132f4c58e4e2d94ba38b2522ca45171230bc6d38bd11b3a36444a2893f037609f45c18b851b9e36645c04b89948a36445c48d93148a35646d88d5e9b27369c6ce8d931b3e2f444728b8516be2f1c0dd8b829ab335645ff86f5137e2f6c5228a3313822bbc6da8db9199628146b489151a9e29060a7898c9ab335645228a3314822d7c0d984d51ad22cbc5c28bcf04fa2e0a520cb89148a27044728bc914822cbc6658d5f13fa333c4578b99156632d44ba4ccb937e2f6c52289c11b6a36e45cc8a051996359c4574a41937e2f6c5228a3313822e145e789fd196a357c6dc8a04999f36444b48ce5128a2c9449f842303e2333a6accd59115e2b5a6acca45128a2c9449f81bb147e2cd2667cccf16692b5e5158cd518f1332e6c8896919ca28ac66a8b33171a0d3c5e84db3938226fc6178bdb17962e446d949fd9b2225a46728a2b19aa2ccc5c689fc9b6336444b48ce51456334451f89fd8bf22f42522c9c1148a26fc6178bdb179627f42b38a050526357c6d8840d1996164c5ff86f515ae293c1978a33137626d448a898d11f62f3c59784d5036635645038b74948b27f45228d9d15a22902522c40d148927f651589fd1a222f244728b5f036613544b74b1d9456335463c49fd945627f44df8c2f163a28146b388af19aa31e26b3cc2f138226fc5ed8bcb172223fc5ff86f5137626d453b8cb51ace288c489898d140e064c5ba8a8718c532d64dd89b51969359e47f8bff10522e4466e86f515fe24e46b34b1d937e30bc5ed8bff1576339456089c11b7235f46af8b9d12be287c43f8b1d162627e46b548a79152229c62a49fd93fa2aec4a08abb153125064a089bf185e2f6c5ff8ce5158227046dc8d5f1afa2e746d08b0312be287c4fc887f163a268a6becbcb0cbe17fc6be49ab923226aa54cc99d1336339456089c1137e257c4eb8a1f16c6062454c8b1717d2050c4fa49fd945627044df89fd14662c6c527832f175228ac4cf89a11482301c47d8aef1b65301e5cf81b309aa2cbc5c28cd518f12c6e5e78ad9137e36746178bdb146627045e68b1b1b862e742c08d5e93fb2fd45028c2f1b562e1466a8c789483369c522838907de29045c18bc9170a23945af81b309aa2cba4cfca2b132e2e645978b8519aa31e24d0cabb19ca2b044d089bb133e26d44af8de713fa00446038caf184e0ff45cb4ccb949e0cbc5d48a33137626d466589bb136a303c07c8d611b39332e5228b9f036613545978cb5179d2ace4dd89b504da35825c1cb831566073a71fce3f1996353450389b71b0a348a5d1ce3f1a45300e71f8c02978b2e8c5e24b5196a235ea5e0ce3f0ab62f046a88a50913738fc44d4bf597ea2f72683cd0717b928fe51f8c7a97c338fc5f049ff96a227fa457c8af172927d671f89f4988b38fc6224c319c7e30c264dce3f193531d671f8c74967f38fc59f4ccf947e333a4bdce3f12f527c671f8cca99a328fc6684bcd915e2f325e9c8af17a523864708bdc979338fc5e44af59c7e2bd2527ce3f149d2ace51588bb118234225c1ca2b117a230c6844c0f937e303c1b88a049b6724546d94a4397ba28345218a2492eb2f744708dad17ea371c5ce496f9456358c63c4d67922a2dc26cec8af14562c245198bcf172a36746b38d2096fb21ec5be4e3f96a238fc515896f12ea35ea71fce3f09aa2cbc5c2897512de34f271fcb5112ea25bc71f8b831af62fc260bcaab1566305a5c1cbdd17062ec44f889df11c2) (q (ReplayFast.packedGroup 6 0x28346e988c8915313ec5ed4bb387261d8452f8a0d07ee2ecc5ed4cf58d36330453c8b411506316a713ce2718ed2ade4ed851f156d321e6438ba5100e33d26fdca0d1bf623225f9c67d18b531466288b4095432834464853109c628924b2ca5f141a1e6c5ed496392c625945504bd796b22f5a584c73d18b533b61ef8c5a922f245c5438a77141a232460083df19d9327e5158c9e9877334c61d8b091bf1315e1a78a2891d708245ed4a3592e62cd451a4c19849a35d2628ca8318b532ae4c6891118b533ce07c8c5a993f25b44b58c9e9bf717fc6fd4a4395d22834464807f148534e652f8d389aef29540f88d76919726e44de8a049a9335546a44945928a277a6aac9df1362247c6aa4c5b93be26c45068c5b1a062dd269cca0d1a0e2e8a6c4ccd318ed334666a8c7918ee33446c48d3894d328b463c8df89ae722ec4608a289a5f34bc4ef4a479b022fc248fc5b5123e248452389e513d635ca476c5b5140e27c452389e513d638fa527cbf51ac2291c4f84afd92e225ac5c7cb8f1b0137965158b691bca2bf2493c927141f283451288c8923b337c5158939079a247453e8a0f10520a342038a0d1382293c6628bf5065e24545ad8ba903261c4c5d888ed09aa296c5348b2f19022e146a34a0f92720f3453e8a0f14c6232c67988bd1956314426a8b2f183133ce37a892119e623ac458871316b62fd46a38b85165e315c26a4cf399e6245462a88a719ee2fcc4488bd31a8d33ce4ef892117ea313c6b08cf3140a13544d78b2f16ea2e147168d47115233dc4488bf2919728ac531891d124228344e08a4f17ea0cbc48a8ba9176213545978b85195622544658c1b17e6137c67f8b5b0e26328a447c891111e248412681f117e5323e5fa8c4f1ac128a66848df914522fb4711c97312e2388a628cbf518af33cc627c91d13ce26f45814cf3945624846b089f1065e2ea45d84d47909a34246c48df91a8d32ae48a8a65116632ac679852918ae313a655c8b3122a29945318ca31956314426f8c5783262d6a674cce918ad329e5158125141a341c52f8ba3065e2ea45d884d5165e329c60ccc77187a334a653caef024a10f450688c9194e306434d8a45149603a44798cdf191e277c4798ca701d2306434d8cdf024a28344648927144a10f45228a4b14be340c12681f714a1323e4ef8125141a23246538927144a297c6818c8f03e207dc5284e49970a335463c8c77145a2fc46698e491bf1329e0928a0d11922e9c6538d6f024a341c3af8afb198624a451589df19ca306434d8125141a341c3af8afb198624ac5388bff14be2e8c1978ba9176213545978b8519aa340c45c87251aea2ca41de8a5118f231dc5168bf119a637e45bb8bcf169207b40a88dba925314246474d6f8cbe2fd2661cce511e604945068d070ebe2bec4648c190d36330c6b78c8f0e4a24a46298125141a329c464865f174d314e5fa8c011226319a6b7c9df194e33944798125141a341c3af8afb11922e9c52f8d031832330c6b789df024a283452f8ca711922e9c68181f104a629426b7c25314a235b46b78a6714ca319c4758c5296d731e45f84e279c4e334a494ca6712523372653cce511e604945068d070ebe2bec4648c190d3610f4653812114fa37745258a7114f22a045b58cf519ba236464788d311ae321c4738c6a991f28ac0928a0d1a0e297c5d1832f17522ec426a8b2f170a27043af8895191d33965158125141a341c52f8ba3065e2ea45d884d5165e31dc61e8cd2912b230444a4bff9456049452f8a0d1a0e2e8c1978ba917fe21345d884d5165e2e146728df91b1234f2672ca2b024a28346838a5f17460cbc5d48bb109aa2cbc5c28cd518f1316e52f8a0d135e2f6a4e0ca2b141a341c52f8ba3065e2ea46878a3a9b1325cc4b88d8894bf283446489e713da289244acd0911292ffe5ff89df14be049450688c9174e27b468189c114a2316c6728bf497ff277c448888f14ee23e446d8125141a306434d8d0719861d7c53e8ce91162315c48d8919122a2ffc57d8bf513ce27945078d0311c226fc53b88f918321a6c1e68aef19b926fe60d81f1146229424a2c9b11aab340c6aa8bda98b7049452f8cc9087a28344648af9194e30044a28c5a938322444478a7711f204946838cc31ade09340f88c1a99cb04945068a311191251654389171122223c53b88f918321a6c0928d071986337463487250a12306a464c8c911c133264f189e5174e238252fca7718321a6c5778a1c919326f44dc8bda920f247c6d08a0d174524164828907084938fe71f8d45923e24846b94b91972226dc4dc8d45173a34645d14a27979a2f3c5228ad89137277c4dc89b7135e2dd444d8a471a0534ee5f88d3b04fa06ec5134b6f848610d45b74c4795962ba46234c0d8d8626446064d0d952a34325c9c8f715d22e4a6edca8302d6376a6f0cc411bc137de4648df699df237467748b5916a297a67ac8b519e928165c88a0519912f6e5c88bdb1991358650284e09a072f6c2704be793262f9a6ddc2931b7537d64c98df49bcf257c6f34dd591ee375269ac91b1a6934c64898d3094e323cc5384df1932237c2668ccd11a05342e4c88d0a99a3334444a4df9947637e26c0cd81161135264f88d49113526ce4ef89b3137235824d8c9df136226dc6b04d4d93e213846a68a07160626dc5ed4bff93be) (ReplayFast.packedGroup 6 0x21c467e4d07941a297c6818d0714a2374c6ee8d39065e2ea45d88987166d320e47b891503262632683cd07190610fc17b8922990723dc48a8a0d119210f4641855515f222546798c4714ce2a8462d489591ee13bc4e088951a0e320c4058c85122a15544918dd509be3294194852919122b8444a89c11a0e38046ad4ae187e62b846ee8d39065e2ea45d884d5165e2e1466a88df16be2e7c5ea88a314d1237e5b48b3116ee334c63b48a39a720cbc5d48bb109aa2cbc5c28cd5114631e45f848a39a720cbc5d48bb1114634e41978ba9176213545978b8519aa237c51648a3930e2cda46fc99709b62a3c4ae80a7139a21fc6f34c8999121fcc44a8d39065e2ea45d884d5165e2e1466a8b8d1382237c4588de104e2228c0cd4c83922a28346418c5b087a232457c88f71a720cbc5d48bb109aa2cbc5c28cc5188e299c67882e319a1331644a8d071382331470084ef122a320c4918dd500e632f46768cf3180222345904cc598b613bc48a8d07141a320c4918dd5198a097426f843d11922be463f8c7d11ee22544e08bf70a46193c6428bfd11661094619890f14ca311a641c91519062a1c62d4c019a720cbc5d48bb109aa2cbc5c28cd09bbb28344648d0711e637746008d6d1a3a0a346548e211bf634d2710ccc517ea24542778dd5131a248c62d890d1c41347650688c9180235b46ee88951382341c60c8d1d190934d650688c9180235b46ee88951382341c21e8a4b1a6a046c146869b185a331c6608c81190a28c444688b1177e1554359892316ca381c6538b20977f300450688c91ada10f452588951a6a2234654808d0d3633041468cc7023637745df8927194e148c5718b20946334e41978ba9176213545978b8519a12efe50688c91a0e33245df8922990330046ee8d39065e2ea45d884d5165e2e14459880b03e2320452a8cd098032bbc60048959a720cbc5d48bb109aa2cbc5c288bb112930065068a5f1a0629445068c0114622fd2653ca791bba23cc6538a7d1a720cbc5d48bb109aa2cbc5c28cd5171a270446d8c5b04da2a0c51e8c87113e3782518ca0d1462232269ac43d141a23245258a791bba23cc4e08d071a6a291467087251246321448d8a8111ae320a600cddd11e6283469c832f17522ec426a8b2f170a23244e08d07087a245460084df198a32a47138a4b1a6a291439289231502319c28488951909300650688c9087a300448a8ddd11e6341c5848cab1c52316c4918a8719061b846254c019c4e292a625c9151bba316c5438cf09bbb23cc6538d39065e2ea450688c9087a1f6c6ee8c4b17ea24546008bf319be2b94454896516e22e7c1948b691bca316c6648a2f05c62be453b8c210ff6245a66fc407141a23246258bf5180229c43ed8bf31bba337c4798a5f1a062e9c3928c191aea0ef45528cdd14a229dc69c832f17522ec426a8b2f170a33545348c7712b639246698b9f16b22ecc5e74ba79a720cbc5d48bb109aa2cbc5c28cdf1a51389e50688c904a607dc5124c4b9bf637765068d39065e2ea45d884d5165e2e1466f8895080e23cc53e88c91382341c21e8a4b1bba34d453c8a4514e21c946648d4718962be452d88b51502227c5364aa59a720cbc5d48bb109aa2a947134d35941a232421e8a4b1bba370a66fcaef080e283452f8d03119210f45388d1d14a2337c69a8a1d19922e9c57c8d3511a6235c45d8a7d141a232421e825314962a046098cf9195a297462d4af7982633e46564d35941a232421e8a79149634d421e8a0d119229e40fb8a4a9a6b094c5124cdf91e62834464843d19c2337c69a80e919922be268ecd07101607c468e4bf391e62834464860b19e630046554b65941a115c21e88c916ca332457c8a8112362fcc57b8c5a96cb2fcc5b285e513be316a5b2ca0d16ca2fd452f8d03119233d46518c5116ca249c5f989c10a5e0d9c3cb892d176a298c5308a7b126a24cc2a78c5b123205ac6788cfd055e0f243ff85b116c22c1c4528ce300ea1ec46748c3f090a2d2a67aca3114a1328e6288a0d16ca2fd45f98a5f1a06232453c892d0a5e28c45284c519506316a5b2cbf316ca31445f985e513be316a628cc5114ce2d9430584f7122a2fcc5da8c5b126605ac67887db16892d9630584f7122a249c5f98a5f141a340c2978a5118b62a0c0b58cf10fb6263447f8dd31a720cbc5d48bb1130e2d92493cbf3141a249c5fa89151c521f6c4ef8c5a924f249c6518cf49c5323dc7144cf599922fcc67a8d39065e2ea45d88a43130e2cda4efc91913bd33d65768a0d119229146ee8cf4987734e41978ba91c66349461d492d968224b45694ca3941a232452f8d030a5e28c452849df95062a860b58cf098a313dc6284c47922a28346648329087a23246238a4b09ee2dc43ed8d39065e2ea45d884d5165e2e1462d8a8319e20b8c6684c47999224546238d39065e2ea45d88aa1130e2cda454ca5f141a22a2623c0e9188d312662489de9a1f28ac6874e319c62277a692ca2b1a4938ce5158e329c2728ac7094def945637ba707ca2b1c1d37f65158dfc92b728ac4ad4d579456355a666cccd13bd32c65158cb094a329444ef4bb194562ec2504ca2b141130d65158c3498e728ac6394cb9945632e24e1ca2b138530a65158c2896eb2dd44ef4b6794562d9a637ca2b18dd2da65158b6898772ddc7118c3a9ba7)))) (q (q (ReplayFast.packedGroup 6 0x2ec426a8b2f149627844f28aed1b5a232c5778a43125e3122525cbcf19a631da620c9bd065e2ea45d884d5165e2e1466a8c40961b278408580a71619290e4f0858113cb27ac4f28d7f13c2267455d8cc9137a0cbc5d48bb109aa2cbc5c28cd518ee334463c8cd317e2265c5218c3d1496257c50788cb179e275c50f8a9316c5283e4f289eb1482283a521ccc9137a0cbc5d48bb109aa2cbc5c28cd518f22fc452189e1937a0cbc5d48bb109aa2cbc4f08c77187a334a586c9bd065e2ea45d884d5165e2e1469e4c57937a0cbc5d48bb109aa2cbc5c28d3c93c3278466489bd065e2ea45d884d5165e2e1466a89e513d6283c4148c7718f22cdc6698bf1130e23cc62b8cc9137a0cbc5d48bb109aa2cbc5c28cd518f22fc44af8c7719a62ddc59b898713c22aec45c8b0d17da31241f68e2305260f3c61b8011163e377c55d8cc9137a0cbc5d48bb109aa2cbc5c28cd518f22fc44af8c49052631dc45c8bed07da388c1e78c3710fe2c3c2e18c9712e625c457a8cd1113e22845af89e513d6283c11a88c907122e7c5bf8bd50c4e2cd45768b43151626ca59ac9eb13ca2cd46bf4ddf979e264c6ef8993137a0cbc5d48bb109aa2c8c70c8a5e9bbf2e7c6ef8b6d1a7d377e4f289eb141e20a46bf8ddf148a2a0457c4c579a5229a4516872518ae23cc4de832f17522ec426a8b2f13ca27ac507882918062f3c53b8aef11b1315e62b8d7e980726f41978ba91526264c5558c031a7e1c745b68b9e98072ab44af8abb13d627942e68b1f180633bc638801112fa1ddc70d4b6d95ca067c465860b16d927865b48b36961b26f41978ba9176213545978b8513ca27ac5078cd1161a2cda52fca5f1691332663b8cd3137a0cbc5d48bb109aa2cbc61e89bd065e2ea45d884d5165e2e1466a8cc9145a2ab44f08a8f166e2da463b8cd319a22afc55d855304fa2e7c5e78a9313ba26f41978ba9176213545978b85199234a44f289eb141e20a41de8aef1ae927764c38aa7132227746028baf19ad332663b8cd316ee26f41978ba9176213545978b8519a209f45d58bcf154633224f0c9e116be2da459b49e1937a0cbc5d48bb109aa2cbc5c28cd1137a0cbc5ea8ba9176213545978c7719a630f44f0827d137a0cbc5d48bb109aa2cbc63b8cd3179e2ddc4508a5719922eaa52bc553166e295c45589bd065e2ea45d884d5165e2e1469488cf19aa28b45348c7719a62ddc5a48de915262da45cf8abf13d625847038987154e2ebc4a482d5160232545644cc9954e33225d7c9eb13ca1c742408bae96032ab44f589e5180a300c004897d1601278613e89bd065e2ea45d884d5165e31dc6698bcf11422aec59b855314ae22ac5c28cd515462eac5348d29145a30f44b08b69137a0cbc5d48b9f155a05445518a93157e2ec44f089eb13ca381c4c389911be2173416a8b5919de259c1c98c7113ae15ec3bb8baf1296131c2b489531699252e4a58c270ec6254a5d7c8cb175e35fa703c0ff11ea27944f58a0f046a20a42f388c919b60ef47038a6714f238440c98b42948326ac4d9490192022454520492f91f624544f289eb141e1bd4277892f13192cd659a826d13652cd64f289eb141e2df44d94baf975e23dc4de832f17522ec426a8b2f170a33545c689e513d6283c37a891513661cf45418dd9131a0b8c0a78b3494972ebc4f289eb141e1bd447b891513661cf45418dd910e2263252fc9e513d6283c4148ddf14e137a64de832f175227944f58a0f105226444ca8e33119637a4538492f87be26ca69dcd3b17e1315e6ef8dc29bd327ac4f286c91bd12ebe4f589e509ee167457c4b35909a2fc456f8afd148e2cd44b68bae91fb29e447e8d8b11b2315a5b6c9e513d6283c37a891511fe2db44c6892f1bd3067457c4ddf93ca27ac6bf8ddf1bd133265a48e33158f0d3c680495193ce27b457ccaff15f1308e506882917962e745228afe98872ec426a4d4593c627ac58148c99a8a232271fce3f119128465088d4d074e2412508c9eb0ab6284421e8c43184537a66f488c89b2b36544644c09981223226bfcd7f1191363e6c788c89b5b36b44644c25984a232257ccaf91191345e68b88c89b1729e447e8ce0950314245408d8a972325846384d19919234645c88a0713e1305654989911829379e26d89971bcd254e4a98951158d23262da88c89ba7312469789b718e9290e053810b1a7938464568e1091b3338446c8cdc961b35dc4c34c4198f237e47118d3c9a7734ec0dd827d1881342e5498997133a342c58685cd163e1ddc6778c149bbb2ab44af89d716c62c9a4dcca0713e125564e78bda92b325644aa8c7097c324ec49e8be0937b26f44dc88ed91da2f6a547ca8f1459341e69c8d491bb62e444768a07119234644f84adf909a25cc4b88ade9a0328344148d00941b28346838bf51bba34e41978ba918ee334c5bb8a431c65341e50688c9087a245468387db1ba6332452f8a4b161238a252fcdd3141a332452f8d03144a10fc7138a50944b374c5068cc90652341c3ed88f714be340c70f8e2714a1374e577843d141a232457c8dd31a0e1f6c6c6843d141a232457c8a25122a377452f8d0313822c245258c5b087a28344648b091c4e292a62dca5109de155462d8a87121e31945a38c8d063e2ff421288b1109a14c461d4dd39a0e1f6c47b8915131a316c5438c8318d2) (ReplayFast.packedGroup 6 0x2ddc6c48b37174635f468c89f11b8236545e08907164636e45988ad9130e30f45c68bcf11da33545e08c7718f2244445ecbb917e12e3666a8b8d14f623c46a489ab04da213445e8a3d1ae536e65c28bd3148a2b626cacd951b722e8a45cc8b91b8235246ea891915b224144cc8d06920b293c482860b11fe2bbc4c64cd1922a23fc071898c917322e45c28cd0917336246e088b9149e241448a8b550c1627c45f6889b1c822c8c5c98c3c97db370447648b9933234646ed8d4898ef33545348c7918ee22e47118bec917b22f44618d46922706744898b709ae735cc6f049c599ae271466c4b3f927624f459f4c4399aa310c5c24dd3971e2fc25bbcb771b11310e6218b2e953f20f46da8bf497d32aa45f449cd90fe257c4cb899d0ca2273454f8de318e92fa65288ccd1a6e3092554caa90b02138c5f48dd298eb10a41ab8c74929f2464543855518c537665418dd89beb10344c981ed152637d44a7894d19b2173416a8b5919de378c1c98c7113b215ec7128c349beb10344c981ed152629fc6fa887f031234343618de31385363e2778d8f122a263254aca9513b2263a611cb75136226bc5024ba39b822e8a68acd1514a2308c6b04b039ac22fd45288b9d1b422c0a4c5c98b13c62622578caf11a0a28f44574dd59baa2574698c53109c623224aecd191bb635226eacdc11746371c6834e41950e390270acdc11746372470a8a4e920b03e46a448ab8aa62daa4ccc5ff0cbe38fa488cdc11222293c4cc8bc1109a22ac3c88d4912320b8c4828d7d174524465e0884d11561654488843f05ee2c8c4f88915120a0b8c6a449119a922f042ca8ae9109a370447a89111baa2634486895d13e22c8c2aa8d3099372fa42718c9a933321346e08d1913322f043c88aef109a22ac5e08d5d11ea227468c8d8b149a2b645c28d289333293c6a488a11a6d2b1e6e08ac6949b21346c58a4d1156357447a889d04fa26644578d28966f37046e4814300fe23245d14dd985c637624ccc9991b8223b436188b7166e173266dc999057e29cc59b85cc949b23d444e88ab1aba29345538d2904fa22ba526cad9170a34a244ec8ab113a17e45264ac7841223b259bc14300fe31d26aec6571ab9334e63b8cd316ee2cdc5378aa7158e261c66d8d2898d337040ab88ec920729f44c389029aeb2cdc6ba8986990721c44c648b7841222da611c19d0d922c8a6bacd7512d22fc26baccd518f125a647989691a520ef46ba4969869e2eac5378ce0961b2b645388a4892032c3448048fd92d223f24dec9bd184523664b488d899fb2c34543891505c633f46418c689a732c346414dc392d2370a714cb0d1c5129c64b48a70949f26f45274db79b6e34e2513c969144d29164b48a44923b25a448e4c1992d230626bbcd771a7138b67168d38914f229c69c4d7d937a35f2620cc41150937666ec8d38935726ac69c4b7d96fa34e26edcddb1a7134de69b8d389c3f2c3470f4e0595e638124bac9bd12e939067208d389b9326f46e44ac592d22b126c6cb0d1b19383e4de8e0e99b725a466d4dd5961a37526dec9bd1b79371e4de8dc69b6b26f46da4dcb92d2372a6bac9691ae935765068d5c9b43368469c4db9937a36e246ec8dd13a6047411c8892960726f45814ceb99d634e2698cd311a7131366268d3897ab2f545af4a1d92d22872622c9bd1889326e4de8c9a98eb26f463a4a09937a282261ac9bd186931ce4de8c72997326f465c49c3937a270a55ccab916bd2da65cf8b68979726f45e54d2793d6349a62ccc591a71318e6318d3898ab315469c4b9d937a2e725c9cb0d172530865798c2096ab27ac5aa4a3d95e628f2594c969165133864b48ce093c327845a04cdd92d233725d2c9e11749292e5258b0696b72c345ad498d961a26325a2cb0d16892dc65868b70949b28345264a2b937a28ac35e4df79a1237da540c9bd1a722bb46118d45003e2a024eac9bd139e27546394a0199de28025afcb5f16d134564de8d150cc62fd2475c011163e2a4c5fa89d711d62a5c5b14d0b937a265c4af8a9303da2a9c68586c3129a30ac2e1887f1a1a378c61a4b6996d22cda6a1cd3914fa23fc6a14b23937a25445918d029ac335844f68c8e942b32442cf8a14981330244a24c8f937a2fd46478aff179530964de8b9d184a26f45ce892518ae35fa612cc2513ce340a684c8bf118a34225dccc41137a34645d882090d8626544268dc103da2d3c5ac8a851a0e2ee45b3826b1c2537064f389ed1c7d28464de8d3912322bbc71f89ed04a6293c5e084ef14222a1c6e04e159a7226e469b889a9b1725a42118d8a92bb26f44f588b1149e349c1718d549bdf1cf46a44c5793da340a5c8caad19de275c5c84b23979634ae6a28afe958f2cc426a8aa71546261c5638b489207240c6954d4b93e22cbc5c28d4a93cb25b44b58c6e920b27ac4824c09919203e460449479a7224442df894693c30b5c69c4b0d8dea34e2525c7c31a71310611a8d3893d70e9c69c4969905234e2579c1251a7128362f38d399a720cbc5d48bb109aa2cbc5068c3d15e529b645a8a6c999331e469d49bd937a0cbc5d48bb109aa2cbc5c28cd5199225a44f58c4114962c344f089e515522aec4af8d0b129a2c8c6f78c5692d331e45f849eb9882292c58689e1132e27945548abb13d625a44ae8e151a15292e4de832f1752)) (q (ReplayFast.packedGroup 6 0x226407b8b690c162d545ad898d06521cd407c89091922337462e8c1b14ce14246324d75976235d251acbb109aa2cbc5e7498b964e262a5c7ca3f176213545f88b8f15fa28d2456ca3f1762135445888ad15be374a4b3c93d12762ec426a85cd05aa2c7c4bd8c7312ce00441e78c2b158225fc4c18d0117be2d2253fc84d03da264c4af893d1276173458f897b00220f3c6e28a7f0eee0d445168c171aee3332674cc43176213545978b8519d22fc46698bab14592ea63648ba89c67363455c4ce9976213545978b8519aa31e25d4c19d12a1255e5d884d5165e30f2613cc4f17e924064808c769927257c5498577081a27142e682d516b22c7c5008c9307260044613895714fd310e5d48c42947728ec6744d25975234925bbcba91c662dda6c4cac51b1133e64608cf899ff28ec67f4bd59a922f525d8cba917612f3e5e78d889573352455c4b6997522da26f0ca3b118237825a4cb4916ed30f661e8d88983728ec4608c1a92af1cec4ab4d7f975236245d884d5165e2f3a4f6cbf5189e2812697cd2f14a226dc68149e793ce27b46bf4c7797522ec426a8c77165e2e12480c901181634f2627cbcb13da313c57f4c0b92ea0f7c4cc8dc7128934f65d48d891762135469e8d4917522404572899d18162a4c4c88aa7129217345ac839315de25d46c68ab914022df45b480f91362266463a85311b8e138c6048e309a7b2cbc61e4b7d883e03dc21a8c26940315ec5004901975236245d884d512022df469e8b2f18792df64808ba9176213545be8b2f170934f65d48bb109aa34f45d48d49109a23c41c48b6909b6265c085898110fe062458b8aef12ea2cbc6be8d8d170a2aa46128ab89a7b2cbc5c28d3c96fb33546644c259a9203dc61289991b1e2df45288abb17aa34ec5b74bdf8ce201845ef4999973a2512480c99d1202257c4cb899915262a9c68581ed02162f846028cfb1bae271465b8cb8920336245d48d49109a22c45d884d515de25d45978901122a2e1461e8bf1148e363447b8b33157226346be8b7114aa064c3058329157631345b48ac101ee36d45be8cfd17aa2c8c5b78a509973273c65c49999b122ea45d884d5165e2f3a6dac9451b6a38c26e0ca9313b2217c60b894913b728042e64c0b975236245d884d5165e2f3a460cba9118128ee51d8ba9975235266a4832e9a1b2ab44cb80a71a1a28da6c0c95f052628da69dc68d02c2188c6c08d3a967f302c59f4d499a9236244ed8dc11332293c71f8bc11a9e36246e08999149e2bbc48a84ef121e263447f88f711de23b468c879b15562f4c6e08999149e2bbc48a84ef121e263447f88ef129e34642e68aaf1b1237044cc8a4f15de2454277890f131a23dc47f8d191a4e2e8c6e38ad918792abe4268d5713ca2abc6a68d511a622e646a54bd3929230f45e98ad91bee371c5d14d4f9a9e37044cc8a4f15de243c6be4e3f9a3207dc1298e3e93b734646e38d3117452abe68c8aab15262abc4ed89f712b2258c637490f9b1237044cc8a4f1a32243c52e88e311ee23fc50884e315b230f252ecd891b8226645278aef129e13bc48a8d1916b629746a98d8914ba2bbc6e08999149e13bc48a8b5b121e253c68c88b11a4e28444f884e316462b641948c3c9aa7354c5d189f11b8e2c8c56c8329187929765778dc11332293c277891516b6253c52e8a7d114e24e44588d271a8627c45918329123a33dc447493995de37044cc8a4f09de24545ad8d5313e22c8c1948939123a2ca40f88bd31a8d23064608bb109a923064608b2f1709230646088911176351a51dcd0f1475349e4588d191b82266452782e31a4e284427781f7178134666e08999149e34646f789211a7237f46ec8d489a7336244f88921176213545978d191a7230f2490cd891b8226645278d191bde2bbc49089f11b8624844f88d391a31370e6e188c71b1222e46688b671b822664527891513e22e8c5d48def15de38546da89b90cb621c45e0889b1b6e2d144c68a8316462b9c029893711de23ec4998a0b14962e9439d859b14de29d45e18d9514920da45e6843b18d22f5c6f94d95987a3622463cad9187933466c484d5165e30f26e1c91511fe370c6688b71032624e46db8b229a7337044cc8a4f1bde2bbc48a8e29164634e46db49219a3237044cc8a4f1bde35246ec8d529afb2454277898c9333266468c8d7d1242231c6ca8bc1166e2bbc45c891f165e2b6426a8a791b162d9c6828b0d11e633845608d2d115e048c46288bf132a29a470c8abb1a3634445f848af915e22846a4826d15e129a66888a691c4627fa682cbd31b12247c59784d51b2a2f045778b3715b2362c5768d7d1b8234146fb8d0917e2352447689ab17722f3248fcd89187a36246be8b851a1237dc682891f1242231c6ca8bc115de24445f888a1179e2aec4648ac71526266c6be8df7155e276c2b3895f1c5e375c4a683cf169e2f845c885cc919323244fd8ac713362ba46e089d70ace257c59588eb04f22c9c5ac894d169d228652d8a7b1a922a0c450826d1c0a27845d28ceb0b36227c4748aeb18b233e42484d7d9b1227c46e08ba31afa34646ca8bc1120e2c8c59b8aef1b722cc453c8a271b122e8c6e08d7d1a3236545e089071a8a2cc44de8c3d165e13545778d8b166e27c45918db911da335463b8c791179289e51388f91b9623640f88d289663) (q (ReplayFast.packedGroup 6 0x23e44b54a7798ee29dc4b54c7798ee2ec426a8bcf12ae25ac4668d6303da2ec426a8b2f170a30f454989611ac229c44b58957155a2a4c4b08bf5189e358c0f6899319c234545ce83851b7636045558dc1135d29c65388b4902a236ec5288c191a512f3e5978bce92c3255c4b58a93176213545978c3d1ac607b44c989611b1a25ac4ab81ed132625840718ba91a2a06743648293070a36ec6c08d1717d626ba6c6ca711b1a2d2455c8aa302a209842c98b0a935f1b0c4d74a9392ae25ac5d884d5165e30f46b181ed13262a4c4b08ddd1722159c4a6887f0b9a28dc66c8ac1154634045a44d6392d621345d884d5165e2e1461e8d6318f22fc457789689a2b34544b5cc7712d62ddc4268b6912ae25844268bb109aa2bb466480a7132e10346f38d0d10fe06244e68ded162e2f544ba800d11e226ac6208be892eb2cbc61e4b6987122da2576caed11f625d24d5c9751356383c6114c419882302c6c748fb95da23ec5778dc70b02302c6be8d2e99932ec426a8d63199125ae4ab896b12da27945d884d5193e30a45bb8991154e27645b48a070d8626c442689150c162dac4db89991bb6251c07c8a871726345a4ccc91513321ff44c68e290b3a31724d8c9b112ae21345d884d51ac626dc05388aa936326c44ab8a931722173445b49b198462fd46ed8b9c940f2ab44ab89d916d22a9c4c88a93109a281c4d88dc116ea27b448c860b128e03e45438b9312a234ac5ed49ed93da2e440cf8cda98532cbc61e4c9f976213545978bce93cb279464f8c29196217346bf8d25154e264446e8a9515762712692c9571a4a37e24dbc9b7154e26443cd8a7305aa30140048c9a96d7255c5d884d51ac6029c2a98b6a93b3255c5568aa713222a4c4b089d9170e17346778a0118e21ddc60649d992ae27644b0884d140e2dd41718de31a6e376454f4de39322378c4f38c730e3a336e2e68a729363281c4f38ddb13622dd466d8a0513d9279e4f38b9d17b52a564ab8aad12c2264454a8c15139e28224ecc957155a2584549899113b2008c53985cd19de31c26f1caad1526279c6f1871d0b9a34fa466c8cd12ad25ae4b58956955b2ab44ab496d92da255e4ab890117ce2e3c47c8a7b147e25146f08a3d04da29146aa88d9003e31726aacd55171d25164ab8be7171e23e44808a7b135625146aa8ce111b12e3e63b8b8f109a2f9c48089ab1c1e2dda5c7cbb109aa2e3c4268be7120226ac57688f116ee308c04a8d8f1b692e3e5978c3c984735846114be798ee2bbc5f38b8f1a062ec426a895f11e62cbc61e4b8f95de340c5c78a79109a340c5658bb109aa2cbc5c28d74971f23f45c74be7976213545978bce99c3007c0aa8d2a94f32ec426a8b2f187923ce0f6899311e6240453c8bb109aa29c46708b4915822a8c0a88be719b20f3c59f48fd92022ec426a88fd165e2e126aac9011aaa24244a28a811835340e4ab8d031afe2ddc480899d13222a9c6ed8b6915de22b42bb895f190637d46e489c51926355c2e64dc98aee2a9c4c889ed1b9212041d1895517b6335c4e88b2c915b2bbc5538901147e2ec426a88ad19062a7c6ec8b8f11ea1e446ae8b2f170a28a45d58a0d09463782506ca0d14b137666ed8b6913222674549884d1bb231045728bd514e6090c2e68b5919de09e44858e2b1819242e48589ed18e6275409189d11655320e48c873d1a6e23dc6414a9f953e29446978dc91ac134ae6958bca9a07340c4ab4e0f9b922512681cc7716ee24045d884d5165e2f3c68189b115de2a9c4c88a93133a24045768e0f188a2bbc4c88cdb0046147c53985cd16b231d455b839316062df47194c4596ea31146b08d8d157210d45158c0d170e15ec4ed4d0396d226c46814a05931a167427b8c5c9927055c64949af98e621fa681caef131a340c577898d135e336c502498d922a23dc30587fd131931160a1807f1889340e5ba8d611b92340a480cbb109aa2404481893b15de31546c48b2f170a318c4588a7711f2337446c88db145237dc46a88d311ae28ec53b88f919ba236c5388a1d1c5a20ac610890d18b2317c4608af698bf22d462f4a3b923238b451d8cff197e22fc536848b121a28f45618c2091632ec426a8b2f116230f2536c8bf11a6122c53648b1909a2bbc62a8a7117622404481893b14ee236c47c8cdd18c622c4716882b113e30844868c5919f222d450e891909aa2cbc5c28cd51b1228b469688d718d6317a631cbb109aa2cbc61e89991762135462a8aef127629dc47c8b2f170a23646c48c631276213449e893b18aa23e45d88901120621344588a7715de287466e8ad1123628545778a7711f2337446d8d43128a1cd46de8e1f1c61246e47c8a771842317448d87fb122524f61c48b6898c728a40f88e311b7a251262ac90116ed246e46d88b1142a3174610891b1056315262ec9091aaa317245fc8bf11ae31745438c62927731dc57789011762135449d893d146a310c5978b7719d2264c0f68c3d14e22d24551815119b217346028b1f12f60a0400883cf1b8a262a674cbb109aa2cbc4268ce91879310e49e893b15de2ec426a8aab16ee2cbc62188cf132607b461e895f14e22d240a88cd90b9a0b5458f8a7f12f6004448583cf06222c9c4b38a5b184d233e4268aef176213545978b851aea30f252dcd8d157221344588a5b1a86245447988cf0c0e) (ReplayFast.packedGroup 0 0x15de31dc53b896b119a2ec426a8b2f170a23646944c7798ee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x20000000000002000040040040100000000040440000020040400000401000200 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x20000000000002000040040040100000000040440000020040400000401000200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have b128 : plus l z d 128 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 128 = true ↔ _s 63 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 63 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j14.mpr trivial)
  exact peel_all [9,24,34,58,66,77,102,106,114,152,162,174,186,205,257] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b12,b17,b29,b33,b38,b51,b53,b57,b76,b81,b87,b93,b102,b128]) rfl
